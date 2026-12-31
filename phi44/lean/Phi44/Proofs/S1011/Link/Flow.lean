module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Ordinary differential equations for the Hamiltonian construction

A bounded globally Lipschitz field can be solved on an arbitrarily large
fixed time interval by Picard–Lindelöf. Coordinate clipping constructs such
a field from a smooth finite-dimensional field while preserving its values
on a chosen ball.
-/

public section

open Set Metric
open scoped NNReal ContDiff Topology

namespace Phi44.Proofs.Link

/-- Picard–Lindelöf on a fixed symmetric interval for a bounded autonomous field,
with a continuous solution map in time and initial data on the input ball. -/
private theorem exists_flow_of_bounded_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E → E} {K M r : ℝ≥0}
    (hf : LipschitzWith K f) (hM : ∀ x, ‖f x‖ ≤ M)
    (x₀ : E) {T : ℝ} (hT : 0 < T) :
    ∃ α : E × ℝ → E,
      (∀ x ∈ closedBall x₀ r, α (x, 0) = x ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) ∧
      ContinuousOn α (closedBall x₀ r ×ˢ Ioo (-T) T) := by
  let t₀ : Icc (-T) T := ⟨0, neg_nonpos.mpr hT.le, hT.le⟩
  let a : ℝ≥0 := r + M * T.toNNReal
  have hP : IsPicardLindelof (fun _ x => f x) t₀ x₀ a r M K := by
    refine ⟨fun _ _ => hf.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ => hM x, ?_⟩
    change (M : ℝ) * max (T - 0) (0 - -T) ≤ (r : ℝ) + M * (T.toNNReal : ℝ≥0) - r
    rw [sub_zero, zero_sub, neg_neg, max_self, Real.coe_toNNReal _ hT.le]
    linarith
  obtain ⟨α, hα, hc⟩ := hP.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨α, fun x hx => ⟨(hα x hx).1, fun t ht => ?_⟩,
    hc.mono (prod_mono_right Ioo_subset_Icc_self)⟩
  exact ((hα x hx).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Clip each coordinate to a symmetric real interval. -/
def clipCoordinates {I : Type*} (R : ℝ) (x : I → ℝ) : I → ℝ :=
  fun i => max (-R) (min R (x i))

/-- The clipping map is nonexpansive in the product norm. -/
private theorem lipschitz_clipCoordinates {I : Type*} [Fintype I] (R : ℝ) :
    LipschitzWith 1 (clipCoordinates (I := I) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).2
  intro i
  have hproj : LipschitzWith 1 (fun t : ℝ => max (-R) (min R t)) :=
    (LipschitzWith.id.const_min R).const_max (-R)
  have hi := hproj.dist_le_mul (x i) (y i)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hi
  exact hi.trans (norm_le_pi_norm (x - y) i)

/-- The clip maps into the chosen ball and fixes every point in that ball. -/
private theorem clipCoordinates_mem {I : Type*} [Fintype I] {R : ℝ} (hR : 0 ≤ R) (x : I → ℝ) :
    clipCoordinates R x ∈ closedBall 0 R := by
  rw [mem_closedBall_iff_norm, sub_zero, pi_norm_le_iff_of_nonneg hR]
  intro i
  change |max (-R) (min R (x i))| ≤ R
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- No coordinate is changed when its configuration lies in the ball. -/
theorem clipCoordinates_eq_self {I : Type*} [Fintype I] {R : ℝ}
    {x : I → ℝ} (hx : x ∈ closedBall 0 R) : clipCoordinates R x = x := by
  rw [mem_closedBall_iff_norm, sub_zero] at hx
  funext i
  have hi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  exact (congrArg (max (-R)) (min_eq_right (abs_le.mp hi).2)).trans (max_eq_right (abs_le.mp hi).1)

/-- The clipped version of a smooth coordinate field is bounded and globally Lipschitz. -/
theorem exists_bounded_lipschitz_clip {I : Type*} [Fintype I] {f : (I → ℝ) → I → ℝ}
    (hf : ContDiff ℝ 1 f) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K M : ℝ≥0, LipschitzWith K (f ∘ clipCoordinates R) ∧
      ∀ x, ‖f (clipCoordinates R x)‖ ≤ M := by
  obtain ⟨K, hK⟩ :=
    hf.contDiffOn.exists_lipschitzOnWith (s := closedBall 0 R) one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨x₀, hx₀, hxmax⟩ :=
    (isCompact_closedBall (0 : I → ℝ) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR⟩ (hf.continuous.norm.continuousOn)
  refine ⟨K, ‖f x₀‖₊, LipschitzWith.of_dist_le_mul fun x y => ?_,
    fun x => hxmax (clipCoordinates_mem hR x)⟩
  have hm := hK.dist_le_mul _ (clipCoordinates_mem hR x) _ (clipCoordinates_mem hR y)
  have hc := (lipschitz_clipCoordinates (I := I) R).dist_le_mul x y
  rw [NNReal.coe_one, one_mul] at hc
  exact hm.trans (mul_le_mul_of_nonneg_left hc K.coe_nonneg)

private theorem lyapunov_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {Q : E → ℝ} (hQ : Differentiable ℝ Q) {C : ℝ}
    (hctrl : ∀ z, fderiv ℝ Q z (f z) ≤ C * Q z)
    {α : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hα : ∀ s ∈ Icc 0 t, HasDerivAt α (f (α s)) s) :
    Q (α t) ≤ Real.exp (C * t) * Q (α 0) := by
  let g (s : ℝ) := Real.exp (-(C * s)) * Q (α s)
  let g' (s : ℝ) :=
    Real.exp (-(C * s)) * (fderiv ℝ Q (α s) (f (α s)) - C * Q (α s))
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt g (g' s) s := by
    have H := ((((hasDerivAt_id' s).const_mul C).neg).exp).mul
      ((hQ (α s)).hasFDerivAt.comp_hasDerivAt s (hα s hs))
    change HasDerivAt g _ s at H
    convert H using 1
    unfold g'
    simp only [Pi.neg_apply, Function.comp_apply, mul_one]
    ring
  have hm : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hctrl _)))
  have hb := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simp only [g, mul_zero, Real.exp_zero, inv_one, one_mul, Real.exp_neg] at hb
  calc
    Q (α t) = Real.exp (C * t) * ((Real.exp (C * t))⁻¹ * Q (α t)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ Real.exp (C * t) * Q (α 0) := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

/-- A smooth finite-dimensional field admitting a coercive Lyapunov function
has a continuous solution map on every compact forward-time interval and
every closed ball of initial data. -/
private theorem exists_flow_of_lyapunov {I : Type*} [Fintype I] {f : (I → ℝ) → I → ℝ}
    (hf : ContDiff ℝ 1 f) {Q : (I → ℝ) → ℝ} (hQ : Differentiable ℝ Q)
    (hpos : ∀ z, 0 ≤ Q z)
    (hcoercive : ∀ B : ℝ, ∃ R ≥ 0, ∀ z, Q z ≤ B → z ∈ closedBall 0 R)
    {C : ℝ} (hC : 0 ≤ C) (hctrl : ∀ z, fderiv ℝ Q z (f z) ≤ C * Q z)
    (x₀ : I → ℝ) (r : ℝ≥0) {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : (I → ℝ) × ℝ → I → ℝ,
      (∀ x ∈ closedBall x₀ r, α (x, 0) = x ∧
        ∀ t ∈ Icc 0 T, HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) ∧
      ContinuousOn α (closedBall x₀ r ×ˢ Icc 0 T) := by
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
    ⟨x₀, mem_closedBall_self r.coe_nonneg⟩ hQ.continuous.continuousOn
  let B := Real.exp (C * T) * Q z₀ + 1
  obtain ⟨R, hR, hR'⟩ := hcoercive B
  obtain ⟨K, M, hK, hM⟩ := exists_bounded_lipschitz_clip hf hR
  obtain ⟨α, hα, hc⟩ := exists_flow_of_bounded_lipschitz (r := r)
    hK hM x₀ (T := T + 1) (by linarith)
  have hsub : Icc (0 : ℝ) T ⊆ Ioo (-(T + 1)) (T + 1) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨α, ?_, hc.mono (prod_mono_right hsub)⟩
  intro x hx
  obtain ⟨hinit, hd⟩ := hα x hx
  have hxb : Q x < B := by
    have hm : Q x ≤ Q z₀ := hz₀ hx
    have he : 1 ≤ Real.exp (C * T) := Real.one_le_exp (mul_nonneg hC hT)
    have hq : Q z₀ ≤ Real.exp (C * T) * Q z₀ := le_mul_of_one_le_left (hpos _) he
    unfold B
    linarith only [hm, hq]
  have hin (t : ℝ) (ht : t ∈ Icc 0 T) : Q (α (x, t)) < B := by
    by_contra! hbad
    have hc' : ContinuousOn (fun s => Q (α (x, s))) (Icc 0 T) :=
      hQ.continuous.comp_continuousOn (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
    let A := Icc (0 : ℝ) T ∩ (fun s => Q (α (x, s))) ⁻¹' Ici B
    have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
      (hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ h => h.1)
    obtain ⟨t₀, ht₀, hleast⟩ := hAc.exists_isMinOn ⟨t, ht, hbad⟩ continuous_id.continuousOn
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀.1.1 fun he => ?_
      have hb₀ : B ≤ Q (α (x, t₀)) := ht₀.2
      rw [← he, hinit] at hb₀
      exact hxb.not_ge hb₀
    have hbefore (s : ℝ) (hs : s ∈ Ico 0 t₀) : Q (α (x, s)) < B := by
      by_contra! hs'
      exact hs.2.not_ge (hleast (show s ∈ A from ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, hs'⟩))
    have hend : Q (α (x, t₀)) ≤ B := by
      have hclosed : IsClosed (Icc (0 : ℝ) T ∩ (fun s => Q (α (x, s))) ⁻¹' Iic B) :=
        hc'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hm : Ico (0 : ℝ) t₀ ⊆ Icc (0 : ℝ) T ∩ (fun s => Q (α (x, s))) ⁻¹' Iic B :=
        fun s hs => ⟨⟨hs.1, hs.2.le.trans ht₀.1.2⟩, (hbefore s hs).le⟩
      have htcl : t₀ ∈ closure (Ico (0 : ℝ) t₀) := by
        rw [closure_Ico ht₀_pos.ne]
        exact right_mem_Icc.mpr ht₀_pos.le
      exact (closure_minimal hm hclosed htcl).2
    have hder (s : ℝ) (hs : s ∈ Icc 0 t₀) :
        HasDerivAt (fun u => α (x, u)) (f (α (x, s))) s := by
      have H := hd s (hsub ⟨hs.1, hs.2.trans ht₀.1.2⟩)
      have hsB : Q (α (x, s)) ≤ B := by
        rcases hs.2.eq_or_lt with he | hlt
        · exact he ▸ hend
        · exact (hbefore s ⟨hs.1, hlt⟩).le
      simpa only [Function.comp_def, clipCoordinates_eq_self (hR' _ hsB)] using H
    have hbd := lyapunov_bound hQ hctrl ht₀.1.1 hder
    rw [hinit] at hbd
    have hm : Real.exp (C * t₀) * Q x ≤ Real.exp (C * T) * Q z₀ :=
      mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀.1.2 hC))
        (hz₀ hx) (hpos _) (Real.exp_pos _).le
    have hb₀ : B ≤ Q (α (x, t₀)) := ht₀.2
    unfold B at hb₀
    linarith only [hbd, hm, hb₀]
  refine ⟨hinit, fun t ht => ?_⟩
  simpa only [Function.comp_def, clipCoordinates_eq_self (hR' _ (hin t ht).le)] using hd t (hsub ht)

private theorem flow_eq_on {I : Type*} [Fintype I] {f : (I → ℝ) → I → ℝ}
    (hf : ContDiff ℝ 1 f) {α β : ℝ → I → ℝ} {T : ℝ}
    (hα : ∀ t ∈ Icc 0 T, HasDerivAt α (f (α t)) t)
    (hβ : ∀ t ∈ Icc 0 T, HasDerivAt β (f (β t)) t)
    (hinit : α 0 = β 0) : EqOn α β (Icc 0 T) := by
  have hcα : ContinuousOn α (Icc 0 T) := fun t ht => (hα t ht).continuousAt.continuousWithinAt
  have hcβ : ContinuousOn β (Icc 0 T) := fun t ht => (hβ t ht).continuousAt.continuousWithinAt
  have hb : Bornology.IsBounded ((α '' Icc 0 T) ∪ (β '' Icc 0 T)) :=
    ((isCompact_Icc.image_of_continuousOn hcα).union
      (isCompact_Icc.image_of_continuousOn hcβ)).isBounded
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : I → ℝ)
  obtain ⟨K, hK⟩ := hf.contDiffOn.exists_lipschitzOnWith
    (s := closedBall 0 R) one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ODE_solution_unique_of_mem_Icc_right (fun _ _ => hK) hcα
    (fun t ht => (hα t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hcβ
    (fun t ht => (hβ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hinit

/-- Patch the local-in-initial-data solution families by uniqueness on the common time interval. -/
theorem exists_continuous_flow_of_lyapunov {I : Type*} [Fintype I] {f : (I → ℝ) → I → ℝ}
    (hf : ContDiff ℝ 1 f) {Q : (I → ℝ) → ℝ} (hQ : Differentiable ℝ Q)
    (hpos : ∀ z, 0 ≤ Q z)
    (hcoercive : ∀ B : ℝ, ∃ R ≥ 0, ∀ z, Q z ≤ B → z ∈ closedBall 0 R)
    {C : ℝ} (hC : 0 ≤ C) (hctrl : ∀ z, fderiv ℝ Q z (f z) ≤ C * Q z)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ α : (I → ℝ) × ℝ → I → ℝ,
      (∀ x, α (x, 0) = x ∧
        ∀ t ∈ Icc 0 T, HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t) ∧
      ContinuousOn α (univ ×ˢ Icc 0 T) := by
  have hex (x : I → ℝ) := exists_flow_of_lyapunov hf hQ hpos hcoercive hC hctrl x 1 hT
  choose F hF hFc using hex
  let α (p : (I → ℝ) × ℝ) := F p.1 p
  have hα (x : I → ℝ) : α (x, 0) = x ∧
      ∀ t ∈ Icc 0 T, HasDerivAt (fun s => α (x, s)) (f (α (x, t))) t :=
    hF x x (mem_closedBall_self zero_le_one)
  refine ⟨α, hα, fun p hp => ?_⟩
  have hEq : EqOn α (F p.1) (closedBall p.1 1 ×ˢ Icc 0 T) := by
    intro q hq
    have hu := hα q.1
    have hv := hF p.1 q.1 hq.1
    exact flow_eq_on hf hu.2 hv.2 (hu.1.trans hv.1.symm) hq.2
  have hh : ContinuousWithinAt α (closedBall p.1 1 ×ˢ Icc 0 T) p :=
    (hFc p.1 p ⟨mem_closedBall_self zero_le_one, hp.2⟩).congr hEq
      (hEq ⟨mem_closedBall_self zero_le_one, hp.2⟩)
  apply hh.mono_of_mem_nhdsWithin
  have hnb : closedBall p.1 (1 : ℝ) ×ˢ (univ : Set ℝ) ∈ 𝓝 p :=
    prod_mem_nhds (closedBall_mem_nhds _ zero_lt_one) Filter.univ_mem
  refine Filter.mem_of_superset
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hnb) self_mem_nhdsWithin) ?_
  intro q hq
  exact ⟨hq.1.1, hq.2.2⟩

end Phi44.Proofs.Link
