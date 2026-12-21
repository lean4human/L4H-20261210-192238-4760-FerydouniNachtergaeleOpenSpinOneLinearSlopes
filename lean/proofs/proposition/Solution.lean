-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.SpinChains.FerydouniNachtergaeleLinearSlopes

open Filter Matrix Trureturing.Quantum

private theorem OpenSpinOneSlopes.pairP0_eq : pairP0 = FerydouniNachtergaeleLinearSlopes.pairP0 := by
  rfl

private theorem OpenSpinOneSlopes.pairCasimir_eq : pairCasimir = FN27269.pairCasimir := by
  rfl

private theorem OpenSpinOneSlopes.pairP1_eq : pairP1 = FerydouniNachtergaeleLinearSlopes.pairP1 := by
  have hspace :
      LinearMap.ker (Matrix.toEuclideanLin pairCasimir - (2 : ℂ) • LinearMap.id) =
        Module.End.eigenspace (Matrix.toEuclideanLin FN27269.pairCasimir) (2 : ℂ) := by
    simp only [pairCasimir_eq, Module.End.eigenspace_def, Module.End.one_eq_id]
  unfold pairP1 FerydouniNachtergaeleLinearSlopes.pairP1
  exact congrArg (fun E : Submodule ℂ (EuclideanSpace ℂ PairIndex) =>
    Matrix.toEuclideanLin.symm E.starProjection.toLinearMap) hspace

private theorem OpenSpinOneSlopes.bondOperator_eq (L : ℕ) (i : Fin (L - 1))
    (P : Matrix PairIndex PairIndex ℂ) :
    bondOperator L i P = FerydouniNachtergaeleLinearSlopes.bondOperator L i P := by
  rfl

private theorem OpenSpinOneSlopes.hamiltonian_eq (L : ℕ) (ε : ℝ) :
    hamiltonian L ε = FerydouniNachtergaeleLinearSlopes.hamiltonian L ε := by
  simp only [hamiltonian, FerydouniNachtergaeleLinearSlopes.hamiltonian,
    bondOperator_eq, pairP0_eq, pairP1_eq]

private theorem OpenSpinOneSlopes.eigenvaluesIncreasing_eq (L : ℕ) (ε : ℝ) (k : ChainIndex L) :
    eigenvaluesIncreasing L ε k =
      FerydouniNachtergaeleLinearSlopes.eigenvaluesIncreasing L ε k := by
  have eigenvalue_eq {A B : Matrix (ChainIndex L) (ChainIndex L) ℂ}
      (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (j : Fin (Fintype.card (ChainIndex L))) : hA.eigenvalues₀ j = hB.eigenvalues₀ j := by
    subst B
    rfl
  unfold eigenvaluesIncreasing FerydouniNachtergaeleLinearSlopes.eigenvaluesIncreasing
  exact eigenvalue_eq (hamiltonian_eq L ε) _ _ _

private theorem OpenSpinOneSlopes.orderedEigenvalue_eq (L : ℕ) (ε : ℝ) (k : ℕ) :
    orderedEigenvalue L ε k = FerydouniNachtergaeleLinearSlopes.orderedEigenvalue L ε k := by
  by_cases hk : k < 3 ^ L <;>
    simp only [orderedEigenvalue, FerydouniNachtergaeleLinearSlopes.orderedEigenvalue,
      dite_eq_left, hk, eigenvaluesIncreasing_eq]

private theorem OpenSpinOneSlopes.groundDimension_eq (L : ℕ) :
    groundDimension L = FerydouniNachtergaeleLinearSlopes.groundDimension L := by
  unfold groundDimension FerydouniNachtergaeleLinearSlopes.groundDimension
  rw [hamiltonian_eq]

private theorem OpenSpinOneSlopes.slopeQuotient_eq (L : ℕ) :
    slopeQuotient L = FerydouniNachtergaeleLinearSlopes.slopeQuotient L := by
  funext ε
  simp only [slopeQuotient, FerydouniNachtergaeleLinearSlopes.slopeQuotient,
    zeta, FerydouniNachtergaeleLinearSlopes.zeta, groundDimension_eq, orderedEigenvalue_eq]

private theorem OpenSpinOneSlopes.muPlus_eq : muPlus = FerydouniNachtergaeleLinearSlopes.muPlus := by
  funext L
  simp only [muPlus, FerydouniNachtergaeleLinearSlopes.muPlus, slopeQuotient_eq]

private theorem OpenSpinOneSlopes.muMinus_eq : muMinus = FerydouniNachtergaeleLinearSlopes.muMinus := by
  funext L
  simp only [muMinus, FerydouniNachtergaeleLinearSlopes.muMinus, slopeQuotient_eq]

private theorem linearMagnitude_of_tendsto_ratio (μ : ℕ → ℝ) (b : ℝ)
    (hb : 0 < |b|)
    (hlim : Tendsto (fun L : ℕ => μ L / (L : ℝ)) atTop (nhds b)) :
    OpenSpinOneSlopes.linearMagnitude μ := by
  have habs : Tendsto (fun L : ℕ => |μ L / (L : ℝ)|) atTop (nhds |b|) :=
    (continuous_abs.tendsto b).comp hlim
  have hbelow : |b| / 2 < |b| := by linarith
  have habove : |b| < |b| + 1 := by linarith
  refine ⟨|b| / 2, |b| + 1, by linarith, by linarith, ?_⟩
  filter_upwards [(tendsto_order.1 habs).1 _ hbelow, (tendsto_order.1 habs).2 _ habove,
    Filter.eventually_ge_atTop (2 : ℕ)] with L hlo hhi hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    exact_mod_cast (show 0 < L by omega)
  change |b| / 2 < |μ L / (L : ℝ)| at hlo
  change |μ L / (L : ℝ)| < |b| + 1 at hhi
  rw [abs_div, abs_of_pos hLpos] at hlo hhi
  exact ⟨((lt_div_iff₀ hLpos).mp hlo).le, ((div_lt_iff₀ hLpos).mp hhi).le⟩

theorem wishpool_solution : wishpool_target_prop := by
  have hstrong := FerydouniNachtergaeleLinearSlopes.result
  unfold FerydouniNachtergaeleLinearSlopes.claim at hstrong
  obtain ⟨hslopes, a, ha, _, hp, hm⟩ := hstrong
  have ha_pos : 0 < a := by linarith
  have ha_abs : 0 < |a| := by simpa only [abs_of_pos ha_pos] using ha_pos
  have hneg_abs : 0 < |-a| := by simpa only [abs_neg] using ha_abs
  unfold wishpool_target_prop
  refine ⟨?_, ?_, ?_⟩
  · intro L hL
    simpa only [OpenSpinOneSlopes.groundDimension_eq, OpenSpinOneSlopes.hasSourceSlopes,
      FerydouniNachtergaeleLinearSlopes.hasSourceSlopes, OpenSpinOneSlopes.slopeQuotient_eq,
      OpenSpinOneSlopes.muPlus_eq, OpenSpinOneSlopes.muMinus_eq] using hslopes L hL
  · simpa only [OpenSpinOneSlopes.muPlus_eq] using
      linearMagnitude_of_tendsto_ratio FerydouniNachtergaeleLinearSlopes.muPlus (-a) hneg_abs hp
  · simpa only [OpenSpinOneSlopes.muMinus_eq] using
      linearMagnitude_of_tendsto_ratio FerydouniNachtergaeleLinearSlopes.muMinus a ha_abs hm
