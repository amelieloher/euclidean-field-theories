module

public import SigmaModel.Proofs.Stiff.Interpolation.PolyJets
public import SigmaModel.Defs.Stiff.Potential
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Norm

/-!
# ConditionalInterpolation: the truncated sphere chart
The spins of P2:L2465–2467 as smooth functions of the site variables, with the chain
rule used for the Hessians of P2:L2523–2536.
-/

public section

namespace SigmaModel.ConditionalInterpolation

open Set Filter
open SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

section Chain

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem first_comp {H : F → G} {Q : E → F} {z : E} (hH : DifferentiableAt ℝ H (Q z))
    (hQ : DifferentiableAt ℝ Q z) (h : E) :
    fderiv ℝ (fun y => H (Q y)) z h = fderiv ℝ H (Q z) (fderiv ℝ Q z h) := by
  have h' := (hH.hasFDerivAt.comp z hQ.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h' h

/-- The second derivative of a composition. -/
theorem second_comp {H : F → G} {Q : E → F} {z : E} (hH : ContDiffAt ℝ 2 H (Q z))
    (hQ : ContDiff ℝ 2 Q) (h k : E) :
    fderiv ℝ (fderiv ℝ (fun y => H (Q y))) z h k =
      fderiv ℝ (fderiv ℝ H) (Q z) (fderiv ℝ Q z h) (fderiv ℝ Q z k) +
        fderiv ℝ H (Q z) (fderiv ℝ (fderiv ℝ Q) z h k) := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by simp)
  have hev : fderiv ℝ (fun y => H (Q y)) =ᶠ[𝓝 z]
      fun y => (fderiv ℝ H (Q y)).comp (fderiv ℝ Q y) := by
    have h1 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 2 H (Q y) :=
      (hQ.continuous.tendsto z).eventually (hH.eventually (by simp))
    filter_upwards [h1] with y hy
    exact ((hy.differentiableAt (by simp)).hasFDerivAt.comp y (hQd y).hasFDerivAt).fderiv
  have hH1 : DifferentiableAt ℝ (fderiv ℝ H) (Q z) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hQ1 : Differentiable ℝ (fderiv ℝ Q) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hc : HasFDerivAt (fun y => fderiv ℝ H (Q y))
      ((fderiv ℝ (fderiv ℝ H) (Q z)).comp (fderiv ℝ Q z)) z :=
    hH1.hasFDerivAt.comp z (hQd z).hasFDerivAt
  have hp := hc.clm_comp (hQ1 z).hasFDerivAt
  rw [hev.fderiv_eq, hp.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply]
  rw [add_comm]

theorem second_linear (L : F →L[ℝ] G) (M : E →L[ℝ] F) {κ : F → F} (hκ : ContDiff ℝ 2 κ)
    (z h k : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (κ (M y)))) z h k =
      L (fderiv ℝ (fderiv ℝ κ) (M z) (M h) (M k)) := by
  have hin : ContDiff ℝ 2 (fun y => κ (M y)) := hκ.comp M.contDiff
  have h1 := second_comp (H := fun w => L w) (Q := fun y => κ (M y)) (z := z)
    L.contDiff.contDiffAt hin h k
  have h2 := second_comp (H := κ) (Q := fun y => M y) (z := z) hκ.contDiffAt M.contDiff h k
  have hL : fderiv ℝ (fun w => L w) = fun _ => L := funext fun _ => L.fderiv
  have hM : fderiv ℝ (fun y => M y) = fun _ => M := funext fun _ => M.fderiv
  rw [h1, hL, h2, hM]
  simp

end Chain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- Reading one site variable. -/
@[expose] noncomputable def siteL (x : ι) : EuclidCoords ι d →L[ℝ] Amb d :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (x, a))

/-- Inserting one site variable. -/
@[expose] noncomputable def ins (x : ι) : Amb d →L[ℝ] EuclidCoords ι d :=
  ContinuousLinearMap.pi fun c =>
    if c.1 = x then PiLp.proj 2 (fun _ : Fin d => ℝ) c.2 else 0

omit [Fintype ι] [DecidableEq ι] in
theorem siteL_apply (x : ι) (z : EuclidCoords ι d) : siteL x z = euclidSite z x := rfl

omit [Fintype ι] in
theorem ins_apply (x : ι) (v : Amb d) (c : EuclidCoord ι d) :
    ins x v c = if c.1 = x then v c.2 else 0 := by
  simp only [ins, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

omit [Fintype ι] in
theorem siteL_ins (x y : ι) (v : Amb d) : siteL y (ins x v) = if y = x then v else 0 := by
  rw [siteL_apply]
  ext a
  change ins x v (y, a) = _
  rw [ins_apply]
  split_ifs <;> rfl

theorem sum_ins (z : EuclidCoords ι d) : ∑ x, ins x (euclidSite z x) = z := by
  funext c
  rw [Finset.sum_apply]
  simp only [ins_apply]
  rw [Finset.sum_ite_eq Finset.univ c.1, ite_eq_left (Finset.mem_univ _)]
  rfl

variable (χ : PassProfile (1/32) (1/16)) {τ : ℝ}

/-- The height and the tangent coordinate of the truncated chart. -/
@[expose] noncomputable def heightChart (τ : ℝ) (u : Amb d) : ℝ × Amb d :=
  (Real.sqrt (1 - ‖cutCoord χ τ u‖ ^ 2), cutCoord χ τ u)

theorem cut_norm_le (hτ : 0 < τ) (u : Amb d) : ‖cutCoord χ τ u‖ ≤ τ / 16 := by
  unfold cutCoord
  rw [norm_smul, Real.norm_of_nonneg (χ.bounds _).1]
  rcases lt_or_ge (‖u‖ / τ) (1/16) with h | h
  · rw [div_lt_iff₀ hτ] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.bounds _).2).trans (by linarith)
  · rw [χ.zero _ h, zero_mul]
    positivity

theorem cut_eq_zero (hτ : 0 < τ) {u : Amb d} (hu : τ / 16 ≤ ‖u‖) : cutCoord χ τ u = 0 := by
  have h : 1/16 ≤ ‖u‖ / τ := by
    rw [le_div_iff₀ hτ]
    linarith
  unfold cutCoord
  rw [χ.zero _ h, zero_smul]

theorem cut_smooth (hτ : 0 < τ) : ContDiff ℝ (⊤ : ℕ∞) (cutCoord χ τ : Amb d → Amb d) := by
  refine contDiff_iff_contDiffAt.mpr fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · have h : (cutCoord χ τ : Amb d → Amb d) =ᶠ[𝓝 0] fun w => w := by
      filter_upwards [(continuous_norm.tendsto (0 : Amb d)).eventually
        (gt_mem_nhds (show ‖(0 : Amb d)‖ < τ / 32 by rw [norm_zero]; positivity))] with w hw
      unfold cutCoord
      rw [χ.one _ (by rw [div_le_iff₀ hτ]; linarith), one_smul]
    exact contDiffAt_id.congr_of_eventuallyEq h
  · exact (χ.smooth.contDiffAt.comp u ((contDiffAt_norm ℝ hu).div_const τ)).smul contDiffAt_id

private theorem cut_height_pos (hτ : 0 < τ) (hτ1 : τ < 1) (u : Amb d) :
    0 < 1 - ‖cutCoord χ τ u‖ ^ 2 := by
  have h := cut_norm_le χ hτ u
  nlinarith [norm_nonneg (cutCoord χ τ u)]

theorem height_smooth (hτ : 0 < τ) (hτ1 : τ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (heightChart χ τ : Amb d → ℝ × Amb d) := by
  have h := cut_smooth χ (d := d) hτ
  exact ((contDiff_const.sub (h.norm_sq ℝ)).sqrt
    fun u => (cut_height_pos χ hτ hτ1 u).ne').prodMk h

theorem height_far (hτ : 0 < τ) {u : Amb d} (hu : τ / 16 ≤ ‖u‖) :
    heightChart χ τ u = (1, 0) := by
  simp [heightChart, cut_eq_zero χ hτ hu]

/-- The chart has bounded first and second derivatives. -/
theorem height_bounds (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ u : Amb d, ‖fderiv ℝ (heightChart χ τ) u‖ ≤ K) ∧
      ∀ u : Amb d, ‖fderiv ℝ (fderiv ℝ (heightChart χ τ)) u‖ ≤ K := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (heightChart χ τ : Amb d → ℝ × Amb d) :=
    height_smooth χ hτ hτ1
  let κ0 : Amb d → ℝ × Amb d := fun u => heightChart χ τ u - (1, 0)
  have hs0 : ContDiff ℝ (⊤ : ℕ∞) κ0 := hs.sub contDiff_const
  have hsupp : HasCompactSupport κ0 := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Amb d) τ) fun u hu => ?_
    have hu' : τ / 16 ≤ ‖u‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hu
      linarith
    exact sub_eq_zero.mpr (height_far χ hτ hu')
  have hbound : ∀ n : ℕ, ∃ C : ℝ, ∀ u, ‖iteratedFDeriv ℝ n κ0 u‖ ≤ C := fun n =>
    (hsupp.iteratedFDeriv n).exists_bound_of_continuous
      (hs0.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top))
  obtain ⟨K1, h1⟩ := hbound 1
  obtain ⟨K2, h2⟩ := hbound 2
  have hd : fderiv ℝ κ0 = fderiv ℝ (heightChart χ τ) :=
    funext fun u => fderiv_sub_const _
  have e1 : ∀ u, ‖fderiv ℝ (heightChart χ τ) u‖ = ‖iteratedFDeriv ℝ 1 κ0 u‖ := by
    intro u
    rw [norm_iteratedFDeriv_one, hd]
  have e2 : ∀ u, ‖fderiv ℝ (fderiv ℝ (heightChart χ τ)) u‖ = ‖iteratedFDeriv ℝ 2 κ0 u‖ := by
    intro u
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hd]
  refine ⟨max K1 K2, (norm_nonneg _).trans ((h1 0).trans (le_max_left _ _)),
    fun u => ?_, fun u => ?_⟩
  · rw [e1]
    exact (h1 u).trans (le_max_left _ _)
  · rw [e2]
    exact (h2 u).trans (le_max_right _ _)

/-- The linear map from the height and tangent coordinate to the ambient spin. -/
@[expose] noncomputable def frameMap (T : Amb (d+1)) (e : Amb d →L[ℝ] Amb (d+1)) :
    ℝ × Amb d →L[ℝ] Amb (d+1) :=
  (ContinuousLinearMap.fst ℝ ℝ (Amb d)).smulRight T + e.comp (ContinuousLinearMap.snd ℝ ℝ (Amb d))

theorem frameMap_apply (T : Amb (d+1)) (e : Amb d →L[ℝ] Amb (d+1)) (p : ℝ × Amb d) :
    frameMap T e p = p.1 • T + e p.2 := rfl

theorem frameMap_le {T : Amb (d+1)} {e : Amb d →L[ℝ] Amb (d+1)} (hT : ‖T‖ = 1)
    (he : ∀ w, ‖e w‖ = ‖w‖) (p : ℝ × Amb d) : ‖frameMap T e p‖ ≤ 2 * ‖p‖ := by
  rw [frameMap_apply]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, he, two_mul]
  exact add_le_add (norm_fst_le p) (norm_snd_le p)

variable (T : ι → Amb (d+1)) (e : ι → Amb d →L[ℝ] Amb (d+1))

/-- All ambient spins, as a function of the site variables. -/
@[expose] noncomputable def spins (τ : ℝ) (z : EuclidCoords ι d) (x : ι) : Amb (d+1) :=
  frameMap (T x) (e x) (heightChart χ τ (siteL x z))

omit [DecidableEq ι] in
theorem spins_smooth (hτ : 0 < τ) (hτ1 : τ < 1) :
    ContDiff ℝ (⊤ : ℕ∞) (spins χ T e τ) :=
  contDiff_pi.mpr fun x => (frameMap (T x) (e x)).contDiff.comp
    ((height_smooth χ hτ hτ1).comp (siteL x).contDiff)

omit [DecidableEq ι] in
/-- The derivatives of the spins act site by site. -/
theorem spins_derivs (hτ : 0 < τ) (hτ1 : τ < 1) (z : EuclidCoords ι d) :
    (∀ h x, fderiv ℝ (spins χ T e τ) z h x =
      frameMap (T x) (e x) (fderiv ℝ (heightChart χ τ) (siteL x z) (siteL x h))) ∧
    ∀ h k x, fderiv ℝ (fderiv ℝ (spins χ T e τ)) z h k x =
      frameMap (T x) (e x)
        (fderiv ℝ (fderiv ℝ (heightChart χ τ)) (siteL x z) (siteL x h) (siteL x k)) := by
  have hs : ContDiff ℝ 2 (spins χ T e τ) :=
    (spins_smooth χ T e hτ hτ1).of_le (WithTop.coe_le_coe.mpr le_top)
  have hκ : ContDiff ℝ 2 (heightChart χ τ : Amb d → ℝ × Amb d) :=
    (height_smooth χ hτ hτ1).of_le (WithTop.coe_le_coe.mpr le_top)
  have hκd : Differentiable ℝ (heightChart χ τ : Amb d → ℝ × Amb d) :=
    hκ.differentiable (by simp)
  let π : ι → (ι → Amb (d+1)) →L[ℝ] Amb (d+1) := fun x => ContinuousLinearMap.proj x
  have hπ : ∀ x, fderiv ℝ (fun P => π x P) = fun _ => π x :=
    fun x => funext fun _ => (π x).fderiv
  constructor
  · intro h x
    have h1 := first_comp (H := fun P => π x P) (Q := spins χ T e τ) (z := z)
      (π x).differentiableAt (hs.differentiable (by simp) z) h
    rw [hπ] at h1
    have h2 : HasFDerivAt (fun y => spins χ T e τ y x)
        ((frameMap (T x) (e x)).comp
          ((fderiv ℝ (heightChart χ τ) (siteL x z)).comp (siteL x))) z :=
      (frameMap (T x) (e x)).hasFDerivAt.comp z
        ((hκd _).hasFDerivAt.comp z (siteL x).hasFDerivAt)
    exact h1.symm.trans (DFunLike.congr_fun h2.fderiv h)
  · intro h k x
    have h1 := second_comp (H := fun P => π x P) (Q := spins χ T e τ) (z := z)
      (π x).contDiff.contDiffAt hs h k
    rw [hπ] at h1
    simp only [fderiv_const_apply, zero_apply, zero_add] at h1
    change _ = π x _ at h1
    change fderiv ℝ (fderiv ℝ (spins χ T e τ)) z h k x = _
    rw [show fderiv ℝ (fderiv ℝ (spins χ T e τ)) z h k x =
      π x (fderiv ℝ (fderiv ℝ (spins χ T e τ)) z h k) from rfl, ← h1]
    have h2 := second_comp (H := fun w => frameMap (T x) (e x) w)
      (Q := fun y => heightChart χ τ (siteL x y)) (z := z)
      (frameMap (T x) (e x)).contDiff.contDiffAt (hκ.comp (siteL x).contDiff) h k
    have hf : fderiv ℝ (fun w => frameMap (T x) (e x) w) = fun _ => frameMap (T x) (e x) :=
      funext fun _ => (frameMap (T x) (e x)).fderiv
    have h3 := second_comp (H := heightChart χ τ) (Q := fun y : EuclidCoords ι d => siteL x y)
      (z := z) hκ.contDiffAt (siteL x).contDiff h k
    have hl : fderiv ℝ (fun y : EuclidCoords ι d => siteL x y) = fun _ => siteL x :=
      funext fun _ => (siteL x).fderiv
    rw [hf, h3, hl] at h2
    simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, map_zero, zero_add, add_zero] at h2
    exact h2

/-- The chain rule bounds for a function of the ambient spins. -/
theorem spins_chain (hτ : 0 < τ) (hτ1 : τ < 1) (hT : ∀ x, ‖T x‖ = 1)
    (he : ∀ x w, ‖e x w‖ = ‖w‖) {K : ℝ} (hK0 : 0 ≤ K)
    (hK1 : ∀ u : Amb d, ‖fderiv ℝ (heightChart χ τ) u‖ ≤ K)
    (hK2 : ∀ u : Amb d, ‖fderiv ℝ (fderiv ℝ (heightChart χ τ)) u‖ ≤ K)
    (H : (ι → Amb (d+1)) → ℝ) (z : EuclidCoords ι d)
    (hH : ContDiffAt ℝ 2 H (spins χ T e τ z)) {β : ℝ} (hβ : 0 ≤ β) (w : ι → ι → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hwx : ∀ x, w x x = 1)
    (h1 : ∀ x (a : Amb (d+1)),
      |fderiv ℝ H (spins χ T e τ z) (Pi.single x a)| ≤ β * ‖a‖)
    (h2 : ∀ x y (a a' : Amb (d+1)),
      |fderiv ℝ (fderiv ℝ H) (spins χ T e τ z) (Pi.single x a) (Pi.single y a')| ≤
        β * w x y * ‖a‖ * ‖a'‖) :
    (∀ x (v : Amb d),
      |fderiv ℝ (fun y => H (spins χ T e τ y)) z (ins x v)| ≤ β * (2 * K) * ‖v‖) ∧
    ∀ x y (v v' : Amb d),
      |fderiv ℝ (fderiv ℝ (fun y => H (spins χ T e τ y))) z (ins x v) (ins y v')| ≤
        β * (4 * K ^ 2 + 2 * K) * w x y * ‖v‖ * ‖v'‖ := by
  have hs : ContDiff ℝ 2 (spins χ T e τ) :=
    (spins_smooth χ T e hτ hτ1).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hD1, hD2⟩ := spins_derivs χ T e hτ hτ1 z
  have hfirst : ∀ x (v : Amb d), ∃ a : Amb (d+1), ‖a‖ ≤ 2 * K * ‖v‖ ∧
      fderiv ℝ (spins χ T e τ) z (ins x v) = Pi.single x a := by
    intro x v
    refine ⟨fderiv ℝ (spins χ T e τ) z (ins x v) x, ?_, ?_⟩
    · rw [hD1, siteL_ins, ite_eq_left rfl]
      refine (frameMap_le (hT x) (he x) _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (((fderiv ℝ (heightChart χ τ) (siteL x z)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hK1 _) (norm_nonneg _))) zero_le_two
    · funext y
      rcases eq_or_ne y x with rfl | hy
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hy, hD1, siteL_ins, ite_eq_right hy, map_zero, map_zero]
  refine ⟨fun x v => ?_, fun x y v v' => ?_⟩
  · obtain ⟨a, ha, hda⟩ := hfirst x v
    rw [first_comp (hH.differentiableAt (by simp)) (hs.differentiable (by simp) z), hda]
    exact (h1 x a).trans ((mul_le_mul_of_nonneg_left ha hβ).trans_eq (by ring))
  obtain ⟨a, ha, hda⟩ := hfirst x v
  obtain ⟨a', ha', hda'⟩ := hfirst y v'
  rw [second_comp hH hs, hda, hda']
  refine (abs_add_le _ _).trans ?_
  have hA : |fderiv ℝ (fderiv ℝ H) (spins χ T e τ z) (Pi.single x a) (Pi.single y a')| ≤
      β * (4 * K ^ 2) * w x y * ‖v‖ * ‖v'‖ := by
    refine (h2 x y a a').trans ?_
    have hb := hw x y
    have h := mul_le_mul ha ha' (norm_nonneg _) (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hβ hb)
    refine le_trans (le_of_eq ?_) (h'.trans_eq ?_) <;> ring
  have hB : |fderiv ℝ H (spins χ T e τ z)
      (fderiv ℝ (fderiv ℝ (spins χ T e τ)) z (ins x v) (ins y v'))| ≤
        β * (2 * K) * w x y * ‖v‖ * ‖v'‖ := by
    rcases eq_or_ne x y with rfl | hxy
    swap
    · have h0 : fderiv ℝ (fderiv ℝ (spins χ T e τ)) z (ins x v) (ins y v') = 0 := by
        funext j
        rw [hD2, siteL_ins, siteL_ins]
        rcases eq_or_ne j x with rfl | hj
        · rw [ite_eq_right hxy, map_zero, map_zero, Pi.zero_apply]
        · rw [ite_eq_right hj, map_zero, zero_apply, map_zero, Pi.zero_apply]
      rw [h0, map_zero, abs_zero]
      have := hw x y
      positivity
    have h0 : fderiv ℝ (fderiv ℝ (spins χ T e τ)) z (ins x v) (ins x v') =
        Pi.single x (fderiv ℝ (fderiv ℝ (spins χ T e τ)) z (ins x v) (ins x v') x) := by
      funext j
      rcases eq_or_ne j x with rfl | hj
      · rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hj, hD2, siteL_ins, siteL_ins, ite_eq_right hj, map_zero,
          zero_apply, map_zero]
    have hn : ‖fderiv ℝ (fderiv ℝ (spins χ T e τ)) z (ins x v) (ins x v') x‖ ≤
        2 * K * ‖v‖ * ‖v'‖ := by
      rw [hD2, siteL_ins, siteL_ins, ite_eq_left rfl, ite_eq_left rfl]
      refine (frameMap_le (hT x) (he x) _).trans ?_
      rw [mul_assoc 2, mul_assoc 2, mul_assoc K]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      refine ((fderiv ℝ (fderiv ℝ (heightChart χ τ)) (siteL x z) v).le_opNorm v').trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((fderiv ℝ (fderiv ℝ (heightChart χ τ)) (siteL x z)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hK2 _) (norm_nonneg _))
    rw [h0, hwx]
    refine (h1 x _).trans ((mul_le_mul_of_nonneg_left hn hβ).trans_eq (by ring))
  refine (add_le_add hA hB).trans_eq ?_
  ring

end SigmaModel.ConditionalInterpolation
