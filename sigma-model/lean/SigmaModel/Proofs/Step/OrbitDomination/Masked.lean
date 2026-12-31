module

public import SigmaModel.Proofs.Step.OrbitDomination.LocalSmooth
public import SigmaModel.Proofs.Exp.Integrands.CutoffBase
public import SigmaModel.Proofs.Exp.TransferSmooth.Transport

/-! Masked chart smoothness for MovedIntegrandDomination (L1818–L1823).
The graph cutoff is zero on a neighborhood of the boundary of the tested smooth domain. -/

public section

namespace SigmaModel.OrbitDomination

open Filter
open scoped Topology

theorem cutoff_smooth (a b : ℝ) (r : ℕ) : ContDiff ℝ r (Bg.descendingCutoff a b) := by
  unfold Bg.descendingCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem cutoff_one {a b v : ℝ} (hab : a < b) (hv : v ≤ a) :
    Bg.descendingCutoff a b v = 1 := by
  unfold Bg.descendingCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · ring
  · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv) (sub_nonneg.mpr hab.le)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

open Classical in
/-- The sites read by the angle cutoff of a moved term. -/
@[expose] noncomputable def angleSites (x : G) (Q : Finset G) : Finset G :=
  (X.free (X.regionOf x Q) ∅).filter fun y =>
    X.T.blockOf X.g X.T' y ∈ wide X.g X.T' X.M 10 (X.placeOf x Q)

theorem near_empty (t : ℝ) (y : Lattice) : ¬ X.Near ∅ t y := by
  simp [StepOn.Near, IsNear]

theorem graphMask_empty (B : Finset G') (V : Config G' n) (q : Config G n)
    (E : Finset (EdgeOf G)) :
    X.graphMask ⟨B, ∅, V, q⟩ E =
      ∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
        (‖X.T.diff q e‖ ^ 2) := by
  classical
  simp [StepOn.graphMask, near_empty X]

private theorem diff_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} (q : D → Config G n) (a : D) (E : Finset (EdgeOf G))
    (hq : ∀ y ∈ X.T.sites E, ContDiffAt ℝ r (fun z => (q z y : Amb n)) a)
    (e : EdgeOf G) (he : e ∈ E) :
    ContDiffAt ℝ r (fun z => X.T.diff (q z) e) a := by
  classical
  have h₁ : e.1 ∈ X.T.sites E := by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst he)
  have h₂ : X.T.tip e ∈ X.T.sites E := by
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem X.T.tip he)
  exact (hq _ h₂).sub (hq _ h₁)

theorem graph_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} {x : G} {Q : Finset G} {E : Finset (EdgeOf G)}
    {f : Config G n → 𝕜} {N : ℝ} (hf : X.T.IsTermAt r X.u x Q E f N)
    (hu : 0 < X.u) (q : D → Config G n) (a : D)
    (hq : ∀ y ∈ X.T.sites E, ContDiffAt ℝ r (fun z => (q z y : Amb n)) a) :
    ContDiffAt ℝ r (fun z => ((∏ e ∈ E, Bg.descendingCutoff ((X.u / 2) ^ 2)
      (X.u ^ 2) (‖X.T.diff (q z) e‖ ^ 2) : ℝ) : 𝕜) * f (q z)) a := by
  classical
  by_cases h : ∀ e ∈ E, ‖X.T.diff (q a) e‖ < 4 * X.u
  · have hprod : ContDiffAt ℝ r (fun z => ∏ e ∈ E,
        Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
          (‖X.T.diff (q z) e‖ ^ 2)) a := by
      apply contDiffAt_prod
      intro e he
      exact (cutoff_smooth _ _ r).contDiffAt.comp a
        ((diff_smooth X q a E hq e he).norm_sq ℝ)
    have hs := smooth_local_family (X.T.sites E) f q a hf.isLocal (hf.bound.1 _ h) hq
    exact (RCLike.ofRealCLM.contDiff.contDiffAt.comp a hprod).mul hs
  · push Not at h
    obtain ⟨e, he, hlong⟩ := h
    have hc : ContinuousAt (fun z => ‖X.T.diff (q z) e‖) a :=
      (diff_smooth X q a E hq e he).continuousAt.norm
    have ht : X.u < ‖X.T.diff (q a) e‖ := by linarith
    apply (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt hc ht] with z hz
    have hz' : X.u ^ 2 ≤ ‖X.T.diff (q z) e‖ ^ 2 := by
      exact pow_le_pow_left₀ hu.le hz.le 2
    have hcut : Bg.descendingCutoff ((X.u / 2) ^ 2) (X.u ^ 2)
        (‖X.T.diff (q z) e‖ ^ 2) = 0 :=
      IntegrandBounded.cutoff_zero (by nlinarith) hz'
    rw [Finset.prod_eq_zero he hcut]
    simp

/-- Chart smoothness when both the parent and tangent argument vary. -/
theorem chart_vary_smooth {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {r : ℕ} (T : D → Sph n) (w : D → Amb n) (a : D)
    (hT : ContDiffAt ℝ r (fun z => (T z : Amb n)) a)
    (hw : ContDiffAt ℝ r w a) (ha : ‖tang (T a : Amb n) (w a)‖ < 1) :
    ContDiffAt ℝ r (fun z => (chartSpin (T z) (w z) : Amb n)) a := by
  have ht : ContDiffAt ℝ r (fun z => tang (T z : Amb n) (w z)) a := by
    unfold tang
    exact hw.sub ((hT.inner ℝ hw).smul hT)
  have hs : ContDiffAt ℝ r (fun z => 1 - ‖tang (T z : Amb n) (w z)‖ ^ 2) a :=
    contDiffAt_const.sub (ht.norm_sq ℝ)
  have hp : 0 < 1 - ‖tang (T a : Amb n) (w a)‖ ^ 2 := by
    nlinarith [norm_nonneg (tang (T a : Amb n) (w a))]
  apply ((hs.sqrt hp.ne').smul hT |>.add ht).congr_of_eventuallyEq
  filter_upwards [ht.continuousAt.norm.eventually_lt continuousAt_const ha] with z hz
  rw [chartSpin, dite_eq_left hz.le]
  rfl

end SigmaModel.OrbitDomination

