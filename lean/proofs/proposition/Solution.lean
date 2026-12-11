-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Quantum.SpinChains.FerydouniNachtergaeleLinearSlopes

open Filter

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
  -- Reuse the previous signed settlement for the same model.
  have hstrong :
      (∀ L : ℕ, 2 ≤ L →
        0 < OpenSpinOneSlopes.groundDimension L ∧
          OpenSpinOneSlopes.groundDimension L < 3 ^ L ∧ OpenSpinOneSlopes.hasSourceSlopes L) ∧
      ∃ a : ℝ, 1 / 2 ≤ a ∧ a ≤ 1 ∧
        Tendsto (fun L : ℕ => OpenSpinOneSlopes.muPlus L / (L : ℝ)) atTop (nhds (-a)) ∧
        Tendsto (fun L : ℕ => OpenSpinOneSlopes.muMinus L / (L : ℝ)) atTop (nhds a) := by
    change Trureturing.Quantum.FerydouniNachtergaeleLinearSlopes.claim
    exact Trureturing.Quantum.FerydouniNachtergaeleLinearSlopes.result
  obtain ⟨hslopes, a, ha, _, hp, hm⟩ := hstrong
  have ha_pos : 0 < a := by linarith
  refine ⟨hslopes, linearMagnitude_of_tendsto_ratio OpenSpinOneSlopes.muPlus (-a) ?_ hp,
    linearMagnitude_of_tendsto_ratio OpenSpinOneSlopes.muMinus a ?_ hm⟩
  · simpa [abs_neg, abs_of_pos ha_pos] using ha_pos
  · simpa [abs_of_pos ha_pos] using ha_pos
