module

public import SigmaModel.Proofs.Exp.IntegralBase.SmoothMeas
public import SigmaModel.Proofs.Exp.IntegralBase.MeasFields

/-! The incoming masked smooth family in SelectionIntegralBase, L1467–L1468. -/

public section

namespace SigmaModel.IntegralBase

open Set MeasureTheory
open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G : Type} [AddCommGroup G]

private theorem bond_base_mem (T : Periods G) (E : Finset (EdgeOf G)) {e : EdgeOf G}
    (he : e ∈ E) : e.1 ∈ T.sites E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

private theorem bond_tip_mem (T : Periods G) (E : Finset (EdgeOf G)) {e : EdgeOf G}
    (he : e ∈ E) : T.tip e ∈ T.sites E := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)

theorem measurable_short_extension (T : Periods G) (F : TermFamily 𝕜 n G)
    {r M : ℕ} {u s δ : ℝ} (hF : F.IsRegular T r M u s δ)
    (base : Config G n) (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    Measurable (fun q : Config G n =>
      if ∀ e ∈ E, ‖T.diff q e‖ < 4*u then F o P E q else 0) := by
  classical
  let R := T.sites E
  let f := fun (p : Config R n) => F o P E (extendConfig R base p)
  let Good := {p : Config R n | ∀ e ∈ E, ‖T.diff (extendConfig R base p) e‖ < 4*u}
  have hg : IsOpen Good := by
    rw [show Good = ⋂ e ∈ E, {p : Config R n | ‖T.diff (extendConfig R base p) e‖ < 4*u}
      from by ext p; simp [Good]]
    apply isOpen_biInter_finset
    intro e he
    have h1 : e.1 ∈ R := bond_base_mem T E he
    have h2 : T.tip e ∈ R := bond_tip_mem T E he
    change IsOpen {p : Config R n | ‖T.diff (extendConfig R base p) e‖ < 4*u}
    simp only [Periods.diff,extendConfig,dite_eq_left h1,dite_eq_left h2]
    exact isOpen_lt ((continuous_subtype_val.comp (continuous_apply _)).sub
      (continuous_subtype_val.comp (continuous_apply _))).norm continuous_const
  have hc : ContinuousOn f Good := by
    intro p hp
    apply (config_continuous p f (fun j A => ?_)).continuousWithinAt
    have h := hF.smooth o P E (extendConfig R base p) hp j (extendDirections R A)
    have hzero : ((0 : ℕ) : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.zero_le r
    simpa only [f,extend_rotate] using h.of_le hzero
  have hm : Measurable (Good.piecewise f (fun _ => 0)) :=
    hc.measurable_piecewise continuous_const.continuousOn hg.measurableSet
  let restrict := fun (q : Config G n) (x : R) => q x
  have hr : Measurable restrict := Measurable.of_eval fun x => measurable_pi_apply x.val
  have he : (fun q : Config G n => if ∀ e ∈ E, ‖T.diff q e‖ < 4*u then F o P E q else 0) =
      (Good.piecewise f (fun _ => 0)) ∘ restrict := by
    funext q
    have hh (x : G) (hx : x ∈ R) : extendConfig R base (restrict q) x = q x := by
      simp [extendConfig,hx,restrict]
    have hdiff (e : EdgeOf G) (he : e ∈ E) :
        T.diff (extendConfig R base (restrict q)) e = T.diff q e := by
      simp [Periods.diff,hh _ (bond_base_mem T E he),hh _ (bond_tip_mem T E he)]
    have hgood : restrict q ∈ Good ↔ ∀ e ∈ E, ‖T.diff q e‖ < 4*u :=
      ⟨fun H e he => hdiff e he ▸ H e he,fun H e he => (hdiff e he).symm ▸ H e he⟩
    have hlocal : f (restrict q) = F o P E q := hF.isLocal o P E hh
    simp [Set.piecewise,hgood,hlocal]
  rw [he]
  exact hm.comp hr

variable {G' Ω : Type} [AddCommGroup G'] [MeasurableSpace Ω]
    (X : StepOn 𝕜 n G G') (V : Ω → Config G' n) (q : Ω → Config G n)
    (hq : Measurable q) (B : Finset G') (m : Finset (Mark G G'))

include hq in
theorem graph_mask_measurable (hu : 0 < X.u) (E : Finset (EdgeOf G)) :
    Measurable fun z => X.graphMask ⟨B,m,V z,q z⟩ E := by
  classical
  by_cases hh : ∀ e ∈ E, ¬ X.Near m 14 (X.T.bondPlace e)
  · simp only [StepOn.graphMask,ite_eq_left hh]
    apply Finset.measurable_prod
    intro e he
    exact (MeasFields.measurable_cutoff _ _ (by nlinarith [sq_pos_of_pos hu])).comp
      ((MeasFields.fine_diff X q hq e).norm.pow_const 2)
  · simp only [StepOn.graphMask,ite_eq_right hh]
    apply Measurable.ite _ measurable_const measurable_const
    rw [show {z | X.T.Short X.u E (q z)} =
        ⋂ e ∈ E, {z | ‖X.T.diff (q z) e‖ ≤ X.u} from by ext z; simp [Periods.Short]]
    exact E.measurableSet_biInter fun e he =>
      measurableSet_le (MeasFields.fine_diff X q hq e).norm measurable_const

include hq in
theorem masked_term_measurable (hu : 0 < X.u) {r : ℕ} {δ : ℝ}
    (hF : X.F.IsRegular X.T r X.M X.u 32 δ)
    (base : Config G n) (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    Measurable fun z => (X.graphMask ⟨B,m,V z,q z⟩ E : 𝕜) * X.F o P E (q z) := by
  classical
  have hg := graph_mask_measurable X V q hq B m hu E
  have hf := (measurable_short_extension X.T X.F hF base o P E).comp hq
  convert (RCLike.continuous_ofReal.measurable.comp hg).mul hf using 1
  funext z
  by_cases hz : ∀ e ∈ E, ‖X.T.diff (q z) e‖ < 4 * X.u
  · simp only [Function.comp_apply,ite_eq_left hz,Pi.mul_apply]
  · have hzero : X.graphMask ⟨B,m,V z,q z⟩ E = 0 := by
      push Not at hz
      obtain ⟨e,he,hh⟩ := hz
      have hu' : X.u ≤ ‖X.T.diff (q z) e‖ := (by linarith : X.u ≤ 4*X.u).trans hh
      unfold StepOn.graphMask
      split
      · obtain ⟨_,_,hc⟩ := Bg.RescaledCutoff.proof 0
        obtain ⟨_,_,_,hzero,_⟩ := hc ((X.u/2)^2) (X.u^2) (by nlinarith)
        exact Finset.prod_eq_zero he (hzero _ ((sq_le_sq₀ hu.le (norm_nonneg _)).mpr hu'))
      · have hn : ¬ X.T.Short X.u E (q z) := fun H => by
          have := H e he
          linarith
        simp [hn]
    simp only [Function.comp_apply,hzero,RCLike.ofReal_zero,zero_mul,Pi.mul_apply]

end SigmaModel.IntegralBase



