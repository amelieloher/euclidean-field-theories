module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.ForcedGlobal
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.LinearFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Differentiating the additive-noise gradient flow

The variational equation of the Langevin dynamics of the paper,
its extension in an extended version,
and the Langevin dynamics of the paper. For a fixed continuous
driver, the trajectories satisfy a differentiable equation after subtracting
the driver. A uniform Taylor bound along the reference trajectory and
Grönwall's inequality control the error of linearizing in the initial state.
-/

public section

open Set Metric Filter InnerProductSpace
open scoped Gradient NNReal Topology

namespace Phi44.Proofs.TorusRev.Infra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
private theorem semigroupUniformTaylor {b : E → E} (hb : ContDiff ℝ 1 b)
    (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : E, ‖x‖ ≤ M → ∀ y : E, ‖y - x‖ < δ →
      ‖b y - b x - fderiv ℝ b x (y - x)‖ ≤ ε * ‖y - x‖ := by
  let S := closedBall (0 : E) (M + 1)
  have hc : UniformContinuousOn (fderiv ℝ b) S :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous
      (hb.continuous_fderiv (by simp)).continuousOn
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff.mp hc ε hε
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  let S' := closedBall x δ
  have hx' : x ∈ S' := mem_closedBall_self hδ.le
  have hy' : y ∈ S' := by rw [mem_closedBall, dist_eq_norm]; exact hy.le
  have hSub : S' ⊆ S := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    have hz' := norm_add_le (z - x) x
    rw [sub_add_cancel] at hz'
    linarith only [hz', hz, hx, min_le_right (r / 2) 1]
  let g (z : E) := b z - fderiv ℝ b x z
  have hg (z : E) : HasFDerivAt g (fderiv ℝ b z - fderiv ℝ b x) z :=
    ((hb.differentiable (by simp) z).hasFDerivAt).sub (fderiv ℝ b x).hasFDerivAt
  have hg' (z : E) (hz : z ∈ S') : ‖fderiv ℝ g z‖ ≤ ε := by
    rw [(hg z).fderiv, ← dist_eq_norm]
    refine (h z (hSub hz) x (hSub hx') ?_).le
    exact (mem_closedBall.mp hz).trans_lt ((min_le_left (r / 2) 1).trans_lt (by linarith))
  have hs := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hg z).differentiableAt) hg' (convex_closedBall x δ) hx' hy'
  convert hs using 1
  simp only [g, map_sub]
  abel_nf

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem semigroupLinearization_remainder
    (b : E → E) (B : ℝ → E →L[ℝ] E)
    {T M m : ℝ} (hM : 0 < M) {x z : E}
    (X Y : ℝ → E) (A : ℝ → E →L[ℝ] E)
    (hX : X 0 = x) (hY : Y 0 = z)
    (hcont : ContinuousOn X (Icc 0 T)) (hcont' : ContinuousOn Y (Icc 0 T))
    (hXY : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (Y - X) (b (Y s) - b (X s)) (Icc 0 T) s)
    (hA₀ : A 0 = ContinuousLinearMap.id ℝ E)
    (hA : ∀ s ∈ Icc 0 T, HasDerivWithinAt A ((B s).comp (A s)) (Icc 0 T) s)
    (hbound : ∀ s ∈ Icc 0 T, ‖B s‖ ≤ M)
    (hrem : ∀ s ∈ Icc 0 T, ‖b (Y s) - b (X s) - B s (Y s - X s)‖ ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖Y t - X t - A t (z - x)‖ ≤ (m / M) * (Real.exp (M * t) - 1) := by
  let e (s : ℝ) := Y s - X s - A s (z - x)
  let d (s : ℝ) := b (Y s) - b (X s) - B s (A s (z - x))
  have hAc : ContinuousOn A (Icc 0 T) := fun s hs => (hA s hs).continuousWithinAt
  have hec : ContinuousOn e (Icc 0 T) :=
    (hcont'.sub hcont).sub (hAc.clm_apply continuousOn_const)
  have hed (s : ℝ) (hs : s ∈ Ico 0 T) : HasDerivWithinAt e (d s) (Ici s) s := by
    have hh := (hA s (Ico_subset_Icc_self hs)).clm_apply
      (hasDerivWithinAt_const s (Icc 0 T) (z - x))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at hh
    exact semigroupRightDerivative_of_Icc hs ((hXY s (Ico_subset_Icc_self hs)).sub hh)
  have he₀ : ‖e 0‖ ≤ 0 := by
    simp only [e, hX, hY, hA₀, ContinuousLinearMap.id_apply, sub_self, norm_zero, le_rfl]
  have hder (s : ℝ) (hs : s ∈ Ico 0 T) : ‖d s‖ ≤ M * ‖e s‖ + m := by
    have he : d s = B s (e s) + (b (Y s) - b (X s) - B s (Y s - X s)) := by
      dsimp [d, e]
      simp only [map_sub]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      (((B s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hbound s (Ico_subset_Icc_self hs)) (norm_nonneg _))) (hrem s (Ico_subset_Icc_self hs)))
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hec hed he₀ hder t ht
  simpa only [e, sub_zero, gronwallBound_of_K_ne_0 hM.ne', zero_mul, zero_add] using h

/-- The pathwise differentiability clause of nodes `conditional#derivative-flow` and
`bothmean#BEgrad`. At each time the initial-value derivative is the solution of
the variational equation along the reference path. -/
theorem conditionalDerivativeFlow_path_variational
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ A : ℝ → E →L[ℝ] E, A 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt A
        (-(HelfferSjostrand.hess Ψ (gradientDiffusionPath Ψ hΨ K hess x w t.toNNReal)).comp (A t))
        (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, HasFDerivAt
        (fun y => gradientDiffusionPath Ψ hΨ K hess y w t.toNNReal) (A t) x := by
  let X (z : E) (t : ℝ) := gradientDiffusionPath Ψ hΨ K hess z w t.toNNReal
  let W (t : ℝ) := w t.toNNReal - w 0
  let b (y : E) := -∇ Ψ y
  have hb : ContDiff ℝ 1 b := (HelfferSjostrand.contDiff_gradient hΨ (by norm_num)).neg
  have hbD (y : E) : fderiv ℝ b y = -HelfferSjostrand.hess Ψ y := by
    exact fderiv_neg
  let B (t : ℝ) := fderiv ℝ b (X x t)
  have hXcont (z : E) : Continuous (X z) :=
    (gradientDiffusionPath Ψ hΨ K hess z w).continuous.comp continuous_real_toNNReal
  have hBcont : Continuous B := (hb.continuous_fderiv (by simp)).comp (hXcont x)
  have hlin : ContinuousOn (fun s => ContinuousLinearMap.compL ℝ E E E (B s)) (Icc 0 T) :=
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp hBcont).continuousOn
  obtain ⟨A, hA₀, hA, _⟩ := semigroupLinearFinite hT hlin (ContinuousLinearMap.id ℝ E)
  have ha (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt A ((B s).comp (A s)) (Icc 0 T) s := hA s hs
  refine ⟨A, hA₀, fun s hs => ?_, fun t ht => ?_⟩
  · have hh := ha s hs
    change HasDerivWithinAt A ((fderiv ℝ b (X x s)).comp (A s)) (Icc 0 T) s at hh
    rwa [hbD] at hh
  have hX₀ (z : E) : X z 0 = z := by
    change gradientDiffusionPath Ψ hΨ K hess z w (0 : ℝ).toNNReal = z
    rw [Real.toNNReal_zero, gradientDiffusionPath_apply]
    simp
  have hpath (z : E) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (fun t => X z t - W t) (b (X z s)) (Icc 0 T) s :=
    gradientDiffusionPath_sub_forcing_hasDerivWithinAt Ψ hΨ K hess z w hs
  have hXY (z : E) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (X z - X x) (b (X z s) - b (X x s)) (Icc 0 T) s := by
    have heq : X z - X x = (fun t => X z t - W t) - (fun t => X x t - W t) := by
      funext t
      simp only [Pi.sub_apply]
      abel
    rw [heq]
    exact (hpath z s hs).sub (hpath x s hs)
  let C := Real.exp (max K 0 * T)
  have hC : 0 < C := Real.exp_pos _
  have hdiff (z : E) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖X z s - X x s‖ ≤ C * ‖z - x‖ := by
    have h := gradientDiffusionPath_sub_le Ψ hΨ K hess z x w s.toNNReal
    change ‖X z s - X x s‖ ≤ Real.exp (K * (s.toNNReal : ℝ)) * ‖z - x‖ at h
    rw [Real.coe_toNNReal _ hs.1] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul (le_max_left K 0) hs.2 hs.1 (le_max_right _ _))) (norm_nonneg _))
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image (hXcont x).norm.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := T)).bddAbove_image hBcont.norm.continuousOn
  let M := max M₀ 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hB (s : ℝ) (hs : s ∈ Icc 0 T) : ‖B s‖ ≤ M :=
    (hM₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let G := (Real.exp (M * t) - 1) / M
  have hG : 0 ≤ G :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hM.le ht.1))) hM.le
  apply hasFDerivAt_iff_isLittleO.mpr
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' := ε / (C * (G + 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ, hδ, hTaylor⟩ := semigroupUniformTaylor hb N hε'
  filter_upwards [ball_mem_nhds x (div_pos hδ hC)] with z hz
  have hz' : C * ‖z - x‖ < δ := by
    rw [mem_ball, dist_eq_norm, lt_div_iff₀ hC] at hz
    simpa only [mul_comm] using hz
  have hrem (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖b (X z s) - b (X x s) - B s (X z s - X x s)‖ ≤ ε' * C * ‖z - x‖ := by
    have h := hTaylor (X x s) (hN ⟨s, hs, rfl⟩) (X z s) ((hdiff z s hs).trans_lt hz')
    exact h.trans ((mul_le_mul_of_nonneg_left (hdiff z s hs) hε'.le).trans_eq (mul_assoc _ _ _).symm)
  have hr := semigroupLinearization_remainder b B hM (X x) (X z) A
    (hX₀ x) (hX₀ z) (hXcont x).continuousOn (hXcont z).continuousOn (hXY z) hA₀ ha hB hrem ht
  change ‖X z t - X x t - A t (z - x)‖ ≤ ε * ‖z - x‖
  refine hr.trans ?_
  calc
    _ = ε' * C * G * ‖z - x‖ := by dsimp [G]; ring
    _ ≤ ε' * C * (G + 1) * ‖z - x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (mul_nonneg hε'.le hC.le)) (norm_nonneg _)
    _ = _ := by
      rw [mul_assoc ε', show ε' * (C * (G + 1)) = ε from div_mul_cancel₀ _ (by positivity)]

/-- The weighted DF bound for the actual initial-value derivative. -/
theorem conditionalDerivativeFlow_fderiv_weighted
    (Ψ : E → ℝ) (hΨ : ContDiff ℝ 2 Ψ) (K : ℝ)
    (hess : ∀ x u : E, -K * ‖u‖ ^ 2 ≤ ⟪u, HelfferSjostrand.hess Ψ x u⟫_ℝ)
    (ρ : E ≃L[ℝ] E) (hρ : ∀ u v : E, ⟪ρ u, v⟫_ℝ = ⟪u, ρ v⟫_ℝ)
    (κ : ℝ) (hκ : ∀ x u : E, κ * ‖u‖ ^ 2 ≤
      ⟪ρ u, HelfferSjostrand.hess Ψ x (ρ.symm u)⟫_ℝ)
    (x : E) (w : C(ℝ≥0, E)) (t : ℝ≥0) :
    ‖ρ.toContinuousLinearMap.comp ((fderiv ℝ
      (fun y => gradientDiffusionPath Ψ hΨ K hess y w t) x).comp
      ρ.symm.toContinuousLinearMap)‖ ≤ Real.exp (-κ * (t : ℝ)) := by
  obtain ⟨A, hA₀, hA, hd⟩ := conditionalDerivativeFlow_path_variational Ψ hΨ K hess x w
    (T := t) t.2
  have he := (hd t (right_mem_Icc.mpr t.2)).fderiv
  simp only [Real.toNNReal_coe] at he
  rw [he]
  exact conditionalDerivativeFlow_weightedNorm
    (fun s => gradientDiffusionPath Ψ hΨ K hess x w s.toNNReal) A ρ hρ t.2 hκ hA₀ hA

end Phi44.Proofs.TorusRev.Infra
