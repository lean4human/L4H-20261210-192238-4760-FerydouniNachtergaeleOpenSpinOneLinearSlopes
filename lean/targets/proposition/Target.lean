import Mathlib

open scoped BigOperators InnerProductSpace
open Filter Matrix

abbrev OpenSpinOneSlopes.PairIndex := Fin 3 × Fin 3
abbrev OpenSpinOneSlopes.ChainIndex (L : ℕ) := Fin (3 ^ L)

/-- Magnetic word coordinates in the order -1, 0, 1, most significant first. -/
def OpenSpinOneSlopes.digit {L : ℕ} (x : OpenSpinOneSlopes.ChainIndex L)
    (k : Fin L) : Fin 3 :=
  ⟨x.val / 3 ^ (L - 1 - k.val) % 3, Nat.mod_lt _ (by decide)⟩

noncomputable def OpenSpinOneSlopes.singlet (p : OpenSpinOneSlopes.PairIndex) : ℂ :=
  if p.1.val + p.2.val = 2 then (-1 : ℂ) ^ p.1.val else 0

noncomputable def OpenSpinOneSlopes.pairP0 :
    Matrix OpenSpinOneSlopes.PairIndex OpenSpinOneSlopes.PairIndex ℂ :=
  (1 / 3 : ℂ) • vecMulVec OpenSpinOneSlopes.singlet (star OpenSpinOneSlopes.singlet)

noncomputable def OpenSpinOneSlopes.magneticWeight (i : Fin 3) : ℂ :=
  (i.val : ℂ) - 1

/-- Matrix of the total spin Casimir on two spin-1 sites. -/
noncomputable def OpenSpinOneSlopes.pairCasimir :
    Matrix OpenSpinOneSlopes.PairIndex OpenSpinOneSlopes.PairIndex ℂ := fun a b =>
  (if a = b then
    4 + 2 * OpenSpinOneSlopes.magneticWeight a.1 * OpenSpinOneSlopes.magneticWeight a.2
   else 0) +
  (if a.1.val = b.1.val + 1 ∧ a.2.val + 1 = b.2.val then 2 else 0) +
  (if a.1.val + 1 = b.1.val ∧ a.2.val = b.2.val + 1 then 2 else 0)

/-- Orthogonal projection onto the total spin-1 subspace. -/
noncomputable def OpenSpinOneSlopes.pairP1 :
    Matrix OpenSpinOneSlopes.PairIndex OpenSpinOneSlopes.PairIndex ℂ :=
  let E := LinearMap.ker
    (Matrix.toEuclideanLin OpenSpinOneSlopes.pairCasimir - (2 : ℂ) • LinearMap.id)
  Matrix.toEuclideanLin.symm E.starProjection.toLinearMap

private theorem OpenSpinOneSlopes.pairP0_hermitian : OpenSpinOneSlopes.pairP0.IsHermitian := by
  unfold OpenSpinOneSlopes.pairP0
  apply Matrix.IsHermitian.smul
  · simp [Matrix.IsHermitian]
  · simp [IsSelfAdjoint]

private theorem OpenSpinOneSlopes.pairP1_hermitian : OpenSpinOneSlopes.pairP1.IsHermitian := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  unfold OpenSpinOneSlopes.pairP1
  rw [LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_isSymmetric _

noncomputable def OpenSpinOneSlopes.bondOperator (L : ℕ) (i : Fin (L - 1))
    (P : Matrix OpenSpinOneSlopes.PairIndex OpenSpinOneSlopes.PairIndex ℂ) :
    Matrix (OpenSpinOneSlopes.ChainIndex L) (OpenSpinOneSlopes.ChainIndex L) ℂ :=
  fun x y =>
    if (∀ k : Fin L, k ≠ ⟨i.val, by omega⟩ → k ≠ ⟨i.val + 1, by omega⟩ →
        OpenSpinOneSlopes.digit x k = OpenSpinOneSlopes.digit y k) then
      P (OpenSpinOneSlopes.digit x ⟨i.val, by omega⟩,
         OpenSpinOneSlopes.digit x ⟨i.val + 1, by omega⟩)
        (OpenSpinOneSlopes.digit y ⟨i.val, by omega⟩,
         OpenSpinOneSlopes.digit y ⟨i.val + 1, by omega⟩)
    else 0

/-- Open-chain Hamiltonian from Eq. (6.9). -/
noncomputable def OpenSpinOneSlopes.hamiltonian (L : ℕ) (ε : ℝ) :
    Matrix (OpenSpinOneSlopes.ChainIndex L) (OpenSpinOneSlopes.ChainIndex L) ℂ :=
  ∑ i : Fin (L - 1),
    (OpenSpinOneSlopes.bondOperator L i OpenSpinOneSlopes.pairP0 -
      (ε : ℂ) • OpenSpinOneSlopes.bondOperator L i OpenSpinOneSlopes.pairP1)

private theorem OpenSpinOneSlopes.bond_hermitian (L : ℕ) (i : Fin (L - 1))
    (P : Matrix OpenSpinOneSlopes.PairIndex OpenSpinOneSlopes.PairIndex ℂ)
    (hP : P.IsHermitian) : (OpenSpinOneSlopes.bondOperator L i P).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  unfold OpenSpinOneSlopes.bondOperator
  have hc :
      (∀ k : Fin L, k ≠ ⟨i.val, by omega⟩ → k ≠ ⟨i.val + 1, by omega⟩ →
        OpenSpinOneSlopes.digit y k = OpenSpinOneSlopes.digit x k) ↔
      (∀ k : Fin L, k ≠ ⟨i.val, by omega⟩ → k ≠ ⟨i.val + 1, by omega⟩ →
        OpenSpinOneSlopes.digit x k = OpenSpinOneSlopes.digit y k) := by
    constructor <;> intro h k h₁ h₂ <;> exact (h k h₁ h₂).symm
  simp only [hc]
  split_ifs
  · exact hP.apply _ _
  · simp

private theorem OpenSpinOneSlopes.hamiltonian_hermitian (L : ℕ) (ε : ℝ) :
    (OpenSpinOneSlopes.hamiltonian L ε).IsHermitian := by
  unfold OpenSpinOneSlopes.hamiltonian
  apply isSelfAdjoint_sum
  intro i hi
  exact (OpenSpinOneSlopes.bond_hermitian L i _ OpenSpinOneSlopes.pairP0_hermitian).sub
    ((OpenSpinOneSlopes.bond_hermitian L i _ OpenSpinOneSlopes.pairP1_hermitian).smul
      (by simp [IsSelfAdjoint]))

/-- Eigenvalues in increasing order, counted with multiplicity. -/
noncomputable def OpenSpinOneSlopes.eigenvaluesIncreasing (L : ℕ) (ε : ℝ)
    (k : Fin (3 ^ L)) : ℝ :=
  (OpenSpinOneSlopes.hamiltonian_hermitian L ε).eigenvalues₀
    (Fin.cast (by simp [OpenSpinOneSlopes.ChainIndex]) (Fin.rev k))

noncomputable def OpenSpinOneSlopes.orderedEigenvalue (L : ℕ) (ε : ℝ) (k : ℕ) : ℝ :=
  if hk : k < 3 ^ L then OpenSpinOneSlopes.eigenvaluesIncreasing L ε ⟨k, hk⟩ else 0

noncomputable def OpenSpinOneSlopes.groundDimension (L : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (OpenSpinOneSlopes.hamiltonian L 0)))

/-- The two one-based ranks D_L and D_L + 1 become D_L - 1 and D_L. -/
noncomputable def OpenSpinOneSlopes.zeta (ε : ℝ) (L : ℕ) : ℝ :=
  OpenSpinOneSlopes.orderedEigenvalue L ε (OpenSpinOneSlopes.groundDimension L) -
    OpenSpinOneSlopes.orderedEigenvalue L ε (OpenSpinOneSlopes.groundDimension L - 1)

noncomputable def OpenSpinOneSlopes.slopeQuotient (L : ℕ) (ε : ℝ) : ℝ :=
  (OpenSpinOneSlopes.zeta ε L - OpenSpinOneSlopes.zeta 0 L) / ε

noncomputable def OpenSpinOneSlopes.muPlus (L : ℕ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (OpenSpinOneSlopes.slopeQuotient L)

noncomputable def OpenSpinOneSlopes.muMinus (L : ℕ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Iio 0)) (OpenSpinOneSlopes.slopeQuotient L)

def OpenSpinOneSlopes.hasSourceSlopes (L : ℕ) : Prop :=
  Tendsto (OpenSpinOneSlopes.slopeQuotient L) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (OpenSpinOneSlopes.muPlus L)) ∧
    Tendsto (OpenSpinOneSlopes.slopeQuotient L) (nhdsWithin 0 (Set.Iio 0))
      (nhds (OpenSpinOneSlopes.muMinus L))

/-- The absolute slope is eventually bounded above and below by positive multiples of L. -/
def OpenSpinOneSlopes.linearMagnitude (μ : ℕ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ) ≤ |μ L| ∧ |μ L| ≤ C * (L : ℝ)

/-- Linear growth of both absolute open spin-1 gap slopes in Eq. (6.10). -/
def wishpool_target_prop : Prop :=
  (∀ L : ℕ, 2 ≤ L →
    0 < OpenSpinOneSlopes.groundDimension L ∧
      OpenSpinOneSlopes.groundDimension L < 3 ^ L ∧ OpenSpinOneSlopes.hasSourceSlopes L) ∧
  OpenSpinOneSlopes.linearMagnitude OpenSpinOneSlopes.muPlus ∧
  OpenSpinOneSlopes.linearMagnitude OpenSpinOneSlopes.muMinus
