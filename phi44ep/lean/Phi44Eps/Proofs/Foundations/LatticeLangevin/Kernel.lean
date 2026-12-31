module

public import Phi44Eps.Proofs.Foundations.LatticeLangevin.OneSite
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# Weighted fields and one step of the Picard iteration

A matrix `M` with `∑ₓ ϱ(x) |M(x,y)| ≤ K ϱ(y)` acts on the fields that are summable with the weight `ϱ` (`paper/phi44eps.tex`, e.vol.weight, line 5668). `picard_step`: let
`u` and `u'` solve the equation at every site in the environments of `p` and `p'`. If `|p - p'| ≤ G e^{λt}`, then `|u - u'| ≤ (e + |M|G/λ) e^{λt}`, where `e` bounds the
differences of the initial values and of the noises. For `λ = 2K + 1` the weighted sum of `|M|G/λ` is at most half of that of `G`.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.LatticeLangevin

variable {X : Type*}

/-- The matrix `M` is bounded on the fields that are summable with the weight `ϱ`. -/
structure IsWeightedKernel (ϱ : X → ℝ) (M : X → X → ℝ) (K : ℝ) : Prop where
  pos : ∀ x, 0 < ϱ x
  nonneg : 0 ≤ K
  summable : ∀ y, Summable fun x => ϱ x * |M x y|
  tsum_le : ∀ y, ∑' x, ϱ x * |M x y| ≤ K * ϱ y

/-- A nonnegative field that is summable with the weight. -/
structure IsMajorant (ϱ B : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ B x
  summable : Summable fun x => ϱ x * B x

/-- The field `|M| B`. -/
@[expose] noncomputable def absOp (M : X → X → ℝ) (B : X → ℝ) (x : X) : ℝ := ∑' y, |M x y| * B y

/-- The influence `-Mφ` of the other sites. -/
@[expose] noncomputable def env (M : X → X → ℝ) (φ : X → ℝ) (x : X) : ℝ := -∑' y, M x y * φ y

/-- The paths of fields that are continuous at every site and have summable maxima on bounded time intervals. -/
structure IsClassPath (ϱ : X → ℝ) (u : ℝ≥0 → X → ℝ) : Prop where
  continuous : ∀ x, Continuous fun t => u t x
  bound : ∀ T : ℝ≥0, ∃ B, IsMajorant ϱ B ∧ ∀ t ≤ T, ∀ x, |u t x| ≤ B x

variable {ϱ : X → ℝ} {M : X → X → ℝ} {K : ℝ}

theorem IsMajorant.add {B B' : X → ℝ} (h : IsMajorant ϱ B) (h' : IsMajorant ϱ B') : IsMajorant ϱ fun x => B x + B' x :=
  ⟨fun x => add_nonneg (h.nonneg x) (h'.nonneg x), by simpa only [mul_add] using h.summable.add h'.summable⟩

theorem IsMajorant.mul_const {B : X → ℝ} (h : IsMajorant ϱ B) {c : ℝ} (hc : 0 ≤ c) : IsMajorant ϱ fun x => B x * c :=
  ⟨fun x => mul_nonneg (h.nonneg x) hc, by simpa only [mul_assoc] using h.summable.mul_right c⟩

theorem IsMajorant.of_le (hϱ : ∀ x, 0 < ϱ x) {B B' : X → ℝ} (h : IsMajorant ϱ B) (h0 : ∀ x, 0 ≤ B' x) (hle : ∀ x, B' x ≤ B x) : IsMajorant ϱ B' :=
  ⟨h0, h.summable.of_nonneg_of_le (fun x => mul_nonneg (hϱ x).le (h0 x)) fun x => mul_le_mul_of_nonneg_left (hle x) (hϱ x).le⟩

private theorem summable_pairs (hM : IsWeightedKernel ϱ M K) {B : X → ℝ} (hB : IsMajorant ϱ B) :
    Summable fun p : X × X => ϱ p.2 * |M p.2 p.1| * B p.1 := by
  have h0 : (0 : X × X → ℝ) ≤ fun p : X × X => ϱ p.2 * |M p.2 p.1| * B p.1 := fun p =>
    mul_nonneg (mul_nonneg (hM.pos p.2).le (abs_nonneg (M p.2 p.1))) (hB.nonneg p.1)
  refine (summable_prod_of_nonneg h0).2 ⟨fun y => (hM.summable y).mul_right (B y), ?_⟩
  simp only [tsum_mul_right]
  refine (hB.summable.mul_left K).of_nonneg_of_le (fun y => mul_nonneg (tsum_nonneg fun x => mul_nonneg (hM.pos _).le (abs_nonneg _)) (hB.nonneg y)) fun y => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM.tsum_le y) (hB.nonneg y)

theorem summable_absOp (hM : IsWeightedKernel ϱ M K) {B : X → ℝ} (hB : IsMajorant ϱ B) (x : X) : Summable fun y => |M x y| * B y := by
  have h := (summable_pairs hM hB).prod_symm.prod_factor x
  simp only [Prod.swap_prod_mk, mul_assoc] at h
  exact (summable_mul_left_iff (hM.pos x).ne').1 h

theorem isMajorant_absOp (hM : IsWeightedKernel ϱ M K) {B : X → ℝ} (hB : IsMajorant ϱ B) : IsMajorant ϱ (absOp M B) := by
  refine ⟨fun x => tsum_nonneg fun y => mul_nonneg (abs_nonneg _) (hB.nonneg y), ?_⟩
  have h := (summable_pairs hM hB).prod_symm.prod
  simp only [Prod.swap_prod_mk, mul_assoc, tsum_mul_left] at h
  exact h

theorem tsum_absOp_le (hM : IsWeightedKernel ϱ M K) {B : X → ℝ} (hB : IsMajorant ϱ B) : ∑' x, ϱ x * absOp M B x ≤ K * ∑' x, ϱ x * B x := by
  have hs := summable_pairs hM hB
  have h1 : ∑' x, ϱ x * absOp M B x = ∑' y, ∑' x, ϱ x * |M x y| * B y := by
    rw [Summable.tsum_comm hs.prod_symm]
    simp only [absOp, mul_assoc, tsum_mul_left]
  rw [h1, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun y => ?_) hs.prod (hB.summable.mul_left K)
  rw [tsum_mul_right, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hM.tsum_le y) (hB.nonneg y)

theorem summable_env (hM : IsWeightedKernel ϱ M K) {B φ : X → ℝ} (hB : IsMajorant ϱ B) (hφ : ∀ x, |φ x| ≤ B x) (x : X) : Summable fun y => M x y * φ y :=
  .of_norm_bounded (summable_absOp hM hB x) fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)

theorem abs_env_le (hM : IsWeightedKernel ϱ M K) {B φ : X → ℝ} (hB : IsMajorant ϱ B) (hφ : ∀ x, |φ x| ≤ B x) (x : X) : |env M φ x| ≤ absOp M B x := by
  rw [env, abs_neg, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (summable_absOp hM hB x).hasSum fun y => ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hφ y) (abs_nonneg _)

theorem env_sub (hM : IsWeightedKernel ϱ M K) {B B' φ ψ : X → ℝ} (hB : IsMajorant ϱ B) (hφ : ∀ x, |φ x| ≤ B x) (hB' : IsMajorant ϱ B') (hψ : ∀ x, |ψ x| ≤ B' x)
    (x : X) : env M φ x - env M ψ x = env M (fun y => φ y - ψ y) x := by
  simp only [env, mul_sub]
  rw [(summable_env hM hB hφ x).tsum_sub (summable_env hM hB' hψ x)]
  ring

theorem continuous_env (hM : IsWeightedKernel ϱ M K) {u : ℝ≥0 → X → ℝ} (hu : IsClassPath ϱ u) (x : X) : Continuous fun t => env M (u t) x := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨B, hB, hle⟩ := hu.bound (t + 1)
  have h : ContinuousOn (fun s => ∑' y, M x y * u s y) (Iic (t + 1)) :=
    continuousOn_tsum (fun y => ((hu.continuous y).const_mul (M x y)).continuousOn) (summable_absOp hM hB x) fun y s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hle s hs y) (abs_nonneg _)
  exact (h.continuousAt (Iic_mem_nhds (lt_add_one t))).neg

theorem isClassPath_zero (ϱ : X → ℝ) : IsClassPath ϱ fun _ _ => 0 :=
  ⟨fun _ => continuous_const, fun _ => ⟨fun _ => 0, ⟨fun _ => le_rfl, by simp⟩, fun _ _ _ => by simp⟩⟩

/-- `e` bounds the difference of the data `(u₀, w)` and `(u₀', w')` up to the time `T`. -/
@[expose] def DataBound (T : ℝ≥0) (u₀ u₀' : X → ℝ) (w w' : X → ℝ≥0 → ℝ) (e : X → ℝ) : Prop :=
  ∀ x, ∃ W : ℝ, (∀ t ≤ T, √2 * |w x t - w' x t| ≤ W) ∧ |u₀ x - u₀' x| + 2 * W ≤ e x

/-- **One step of the iteration.** -/
theorem picard_step (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {p p' u u' : ℝ≥0 → X → ℝ} {w w' : X → ℝ≥0 → ℝ}
    (hp : IsClassPath ϱ p) (hp' : IsClassPath ϱ p') (hu : ∀ x, OneSite (a x) g (fun t => env M (p t) x) (w x) fun t => u t x)
    (hu' : ∀ x, OneSite (a x) g (fun t => env M (p' t) x) (w' x) fun t => u' t x) {T : ℝ≥0} {e G : X → ℝ} (he : DataBound T (u 0) (u' 0) w w' e)
    (he0 : ∀ x, 0 ≤ e x) (hG : IsMajorant ϱ G) {l : ℝ} (hl : 0 < l) (h : ∀ t ≤ T, ∀ x, |p t x - p' t x| ≤ G x * Real.exp (l * t)) :
    ∀ t ≤ T, ∀ x, |u t x - u' t x| ≤ (e x + absOp M G x * l⁻¹) * Real.exp (l * t) := by
  intro t ht x
  obtain ⟨W, hW, hWe⟩ := he x
  have hr := continuous_real_toNNReal
  have hc := (continuous_env hM hp x).comp hr
  have hc' := (continuous_env hM hp' x).comp hr
  refine (oneSite_compare (ha x) hg (continuous_env hM hp x) (continuous_env hM hp' x) (hu x) (hu' x) fun s hs => hW s (hs.trans ht)).trans ?_
  have h1 : ∀ s ∈ Icc (0 : ℝ) t, |env M (p s.toNNReal) x - env M (p' s.toNNReal) x| ≤ absOp M G x * Real.exp (l * s) := by
    intro s hs
    have hsT : s.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.2 hs.2).trans ht
    obtain ⟨B, hB, hle⟩ := hp.bound T
    obtain ⟨B', hB', hle'⟩ := hp'.bound T
    have h2 := h s.toNNReal hsT
    rw [Real.coe_toNNReal s hs.1] at h2
    rw [env_sub hM hB (hle _ hsT) hB' (hle' _ hsT)]
    refine (abs_env_le hM (hG.mul_const (Real.exp_pos (l * s)).le) h2 x).trans_eq ?_
    simp only [absOp, ← mul_assoc, tsum_mul_right]
  have hexp : ∫ s in (0 : ℝ)..t, Real.exp (l * s) ≤ l⁻¹ * Real.exp (l * t) := by
    rw [intervalIntegral.integral_comp_mul_left (fun s => Real.exp s) hl.ne', integral_exp, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by simp) (inv_nonneg.2 hl.le)
  have hA := (isMajorant_absOp hM hG).nonneg x
  have h3 : ∫ s in (0 : ℝ)..t, |env M (p s.toNNReal) x - env M (p' s.toNNReal) x| ≤ absOp M G x * (l⁻¹ * Real.exp (l * t)) := by
    refine (intervalIntegral.integral_mono_on t.2 ((hc.sub hc').abs.intervalIntegrable _ _)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _ |>.intervalIntegrable _ _) h1).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hexp hA
  have h4 : e x ≤ e x * Real.exp (l * t) := le_mul_of_one_le_right (he0 x) (Real.one_le_exp (by positivity))
  calc _ ≤ e x + absOp M G x * (l⁻¹ * Real.exp (l * t)) := add_le_add hWe h3
    _ ≤ _ := by rw [add_mul, mul_assoc]; exact add_le_add_left h4 _

end Phi44Eps.Proofs.LatticeLangevin
