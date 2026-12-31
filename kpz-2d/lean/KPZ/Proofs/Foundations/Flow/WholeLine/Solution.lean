module

public import KPZ.Defs.Flow
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Restricting and vertically translating solutions

An additive spatial constant may depend on the sample but is fixed along
each trajectory. This permits normalization at time zero before gluing.
-/

open MeasureTheory Set
open scoped ENNReal Laplacian

namespace KPZ.Foundations.WholeLine

private theorem coe_add_const (f : Height) (c : ℝ) :
    (⇑(f + ContinuousMap.const Plane c) : Plane → ℝ) = fun x => f x + c := rfl

private theorem iterated_add (f : Height) (c : ℝ) (hf : ContDiff ℝ 2 f)
    {j : ℕ} (hj : j ≤ 2) (hj₀ : j ≠ 0) :
    iteratedFDeriv ℝ j (f + ContinuousMap.const Plane c : Height) = iteratedFDeriv ℝ j f := by
  rw [coe_add_const]
  change iteratedFDeriv ℝ j ((f : Plane → ℝ) + fun _ => c) = _
  rw [iteratedFDeriv_add (hf.of_le (by exact_mod_cast hj)) contDiff_const,
    iteratedFDeriv_const_of_ne hj₀, add_zero]

private theorem drift_add (η : Mollifier) (d v : ℝ) (f : Height) (c : ℝ)
    (hf : ContDiff ℝ 2 f) (x : Plane) :
    let g : Height := f + ContinuousMap.const Plane c
    (Δ (g : Plane → ℝ) x + ‖fderiv ℝ g x‖ ^ 2 - pairPotential η d v 0) / 2 =
    (Δ (f : Plane → ℝ) x + ‖fderiv ℝ f x‖ ^ 2 - pairPotential η d v 0) / 2 := by
  have hLap : Δ (fun y : Plane => f y + c) x = Δ (f : Plane → ℝ) x := by
    have hc : ContDiffAt ℝ 2 (fun _ : Plane => c) x := contDiffAt_const
    have ha := hf.contDiffAt.laplacian_add hc
    exact ha.trans (by rw [InnerProductSpace.laplacian_const, Pi.zero_apply, add_zero])
  dsimp only
  rw [coe_add_const, fderiv_add_const, hLap]

public theorem solution_restrict_add {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {ξ : NoiseSpace l → Ω → ℝ}
    {s r : ℝ} {h : Ω → Height} {H G : ℝ → Ω → Height} {c : Ω → ℝ}
    (hH : IsKPZSolution η d v ξ P s h H) (hsr : s ≤ r)
    (hG : ∀ t, r ≤ t → Measurable (G t))
    (he : ∀ᵐ ω ∂P, ∀ t, r ≤ t → G t ω = H t ω + ContinuousMap.const Plane (c ω)) :
    IsKPZSolution η d v ξ P r (G r) G := by
  refine ⟨hG, ?_, ae_of_all _ (fun _ => rfl), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hH.periodic, he] with ω hp heω t ht
    rw [heω t ht]
    intro a ha x
    change H t ω (x + a) + c ω = H t ω x + c ω
    rw [hp t (hsr.trans ht) a ha]
  · filter_upwards [hH.continuousOn, he] with ω hc heω
    exact ((hc.mono (Ici_subset_Ici.mpr hsr)).add continuousOn_const).congr
      (fun t ht => heω t ht)
  · filter_upwards [hH.contDiff, he] with ω hc heω t ht
    rw [heω t ht.le, coe_add_const]
    exact (hc t (hsr.trans_lt ht)).add contDiff_const
  · filter_upwards [hH.continuousOn_deriv, hH.contDiff, he] with ω hc hd heω j hj
    have hsub : Ioi r ×ˢ (univ : Set Plane) ⊆ Ioi s ×ˢ univ :=
      prod_mono (Ioi_subset_Ioi hsr) Subset.rfl
    by_cases hj₀ : j = 0
    · subst j
      refine ((hc 0 (by norm_num)).mono hsub |>.add
        (continuousOn_const (c := iteratedFDeriv ℝ 0 (fun _ : Plane => c ω) 0))).congr ?_
      intro p hp
      dsimp only [Pi.add_apply]
      rw [heω p.1 hp.1.le, coe_add_const]
      change iteratedFDeriv ℝ 0 ((H p.1 ω : Plane → ℝ) + fun _ => c ω) p.2 = _
      rw [iteratedFDeriv_add (contDiff_zero.2 (H p.1 ω).continuous) contDiff_const]
      simp only [Pi.add_apply, iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    · refine ((hc j hj).mono hsub).congr ?_
      intro p hp
      dsimp only [Pi.add_apply]
      rw [heω p.1 hp.1.le, iterated_add _ _ (hd _ (hsr.trans_lt hp.1)) hj hj₀]
  · intro a b ha hab
    filter_upwards [hH.equation a b (hsr.trans_lt ha) hab, hH.contDiff, he] with ω hEq hd heω x
    have hInt : (∫ q in a..b, (Δ (G q ω : Plane → ℝ) x + ‖fderiv ℝ (G q ω) x‖ ^ 2
        - pairPotential η d v 0) / 2) =
        ∫ q in a..b, (Δ (H q ω : Plane → ℝ) x + ‖fderiv ℝ (H q ω) x‖ ^ 2
        - pairPotential η d v 0) / 2 := by
      apply intervalIntegral.integral_congr
      intro q hq
      rw [uIcc_of_le hab] at hq
      dsimp only
      rw [heω q (ha.le.trans hq.1)]
      exact drift_add η d v _ _ (hd q (hsr.trans_lt (ha.trans_le hq.1))) x
    rw [hInt, heω a ha.le, heω b (ha.le.trans hab)]
    change H b ω x + c ω = H a ω x + c ω + _ + _
    rw [hEq x]
    ring

end KPZ.Foundations.WholeLine
