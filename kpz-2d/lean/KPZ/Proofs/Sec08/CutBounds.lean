module

public import KPZ.Statements.Sec08.Cuts
import KPZ.Proofs.Sec08.CutBounds.Chain

/-!
# Lemma 8.7: cuts and joins, bounds

Lemma 8.7 and its proof: "Under (8.1),
Lemma 8.5 gives `E[e^{|log Ξ_j|}] ≤ C`. Summing first moments gives the mean bound, and a
union bound at level `z/k` gives the tail."

`CutBounds.log_xi_chain` writes `log Ξ` almost surely as the sum of the `k` log ratios `ℓ_m` of the
successive removals, with `E[e^{|ℓ_m|}] ≤ C` from `Removal.partRatio`. Then
`E|log Ξ| ≤ ∑ E e^{|ℓ_m|} ≤ C k`, and by Markov's inequality
`P[|ℓ_m| > z/k] ≤ C e^{-z/k}`, so `P[|log Ξ| > z] ≤ ∑_m P[|ℓ_m| > z/k] ≤ C k e^{-z/k}`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ

/-- **Lemma 8.7, bounds**, from Lemma 8.5. -/
public theorem cutsJoins_partBounds_of (h : KPZ.Removal.partRatio.Stmt) :
    KPZ.CutsJoins.partBounds.Stmt := by
  intro η C₀ hC₀
  obtain ⟨C, hC, hchain⟩ := CutBounds.log_xi_chain h η C₀ hC₀
  refine ⟨C, hC, ?_⟩
  intro d v hw l hl8 hdl Ω _ P _ ξ hξ k hk r hr x y
  dsimp only
  obtain ⟨ℓ, hmeas, hexp, hsum⟩ := hchain d v hw l hl8 hdl Ω P ξ hξ k hk r hr x y
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set L : Ω → ℝ := fun ω => twoEndedHeight η d v ξ (r 0) (r (Fin.last (k + 1))) x y ω -
    Real.log (cutMass η d v ξ r x y ω).toReal with hL
  have hmeasE (m : ℕ) (hm : m < k) : Measurable fun ω => ENNReal.ofReal (Real.exp |ℓ m ω|) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp (hmeas m hm)))
  constructor
  · calc ∫⁻ ω, ENNReal.ofReal |L ω| ∂P
        ≤ ∫⁻ ω, ∑ m ∈ Finset.range k, ENNReal.ofReal (Real.exp |ℓ m ω|) ∂P := by
          refine lintegral_mono_ae (hsum.mono fun ω hω => ?_)
          rw [show L ω = ∑ m ∈ Finset.range k, ℓ m ω from hω]
          calc ENNReal.ofReal |∑ m ∈ Finset.range k, ℓ m ω|
              ≤ ENNReal.ofReal (∑ m ∈ Finset.range k, |ℓ m ω|) :=
                ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
            _ = ∑ m ∈ Finset.range k, ENNReal.ofReal |ℓ m ω| :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
            _ ≤ _ := Finset.sum_le_sum fun m _ => ENNReal.ofReal_le_ofReal (by
                have := Real.add_one_le_exp |ℓ m ω|
                linarith)
      _ = ∑ m ∈ Finset.range k, ∫⁻ ω, ENNReal.ofReal (Real.exp |ℓ m ω|) ∂P := by
          refine lintegral_finsetSum _ fun m hm => hmeasE m (Finset.mem_range.1 hm)
      _ ≤ ∑ m ∈ Finset.range k, ENNReal.ofReal C :=
          Finset.sum_le_sum fun m hm => hexp m (Finset.mem_range.1 hm)
      _ = ENNReal.ofReal (C * k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul hC.le,
            ENNReal.ofReal_natCast, mul_comm]
  · intro z hz
    have hzk : 0 ≤ z / k := div_nonneg hz hkpos.le
    have hinc : {ω | z < |L ω|} ≤ᵐ[P]
        ⋃ m ∈ Finset.range k, {ω | ENNReal.ofReal (Real.exp (z / k)) ≤
          ENNReal.ofReal (Real.exp |ℓ m ω|)} := by
      filter_upwards [hsum] with ω hω hz'
      have hz'' : z < |L ω| := hz'
      rw [show L ω = ∑ m ∈ Finset.range k, ℓ m ω from hω] at hz''
      simp only [Set.mem_iUnion, exists_prop]
      by_contra hn
      have hle : ∀ m ∈ Finset.range k, |ℓ m ω| ≤ z / k := fun m hm => by
        by_contra hc
        refine hn ⟨m, hm, ?_⟩
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (not_le.1 hc).le)
      have := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hle)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hkpos.ne'] at this
      linarith
    have hε : ENNReal.ofReal (Real.exp (z / k)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    have hmarkov (m : ℕ) (hm : m < k) :
        P {ω | ENNReal.ofReal (Real.exp (z / k)) ≤ ENNReal.ofReal (Real.exp |ℓ m ω|)} ≤
          ENNReal.ofReal (C * Real.exp (-z / k)) := by
      have h1 := mul_meas_ge_le_lintegral₀ (μ := P) (hmeasE m hm).aemeasurable
        (ENNReal.ofReal (Real.exp (z / k)))
      have h2 := h1.trans (hexp m hm)
      rw [mul_comm] at h2
      rw [← ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)] at h2
      refine h2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_div]
    calc P {ω | z < |L ω|}
        ≤ P (⋃ m ∈ Finset.range k, {ω | ENNReal.ofReal (Real.exp (z / k)) ≤
          ENNReal.ofReal (Real.exp |ℓ m ω|)}) := measure_mono_ae hinc
      _ ≤ ∑ m ∈ Finset.range k, P {ω | ENNReal.ofReal (Real.exp (z / k)) ≤
          ENNReal.ofReal (Real.exp |ℓ m ω|)} := measure_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Finset.range k, ENNReal.ofReal (C * Real.exp (-z / k)) :=
          Finset.sum_le_sum fun m hm => hmarkov m (Finset.mem_range.1 hm)
      _ = ENNReal.ofReal (C * k * Real.exp (-z / k)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring

end KPZ
