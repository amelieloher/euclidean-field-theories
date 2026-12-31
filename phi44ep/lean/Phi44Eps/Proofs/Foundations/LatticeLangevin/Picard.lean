module

public import Phi44Eps.Proofs.Foundations.LatticeLangevin.Kernel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Existence and stability for infinitely many sites

The equation at every site of a countable set, with an interaction that is bounded on the fields summable with a weight `ϱ`. `stability` bounds the difference of two
solutions by that of their data; `exists_solution` constructs the solution as the limit of the Picard iteration, in which every step solves the equations of single sites in
the environment of the last step. This replaces the limit of tori in Steps 2 and 3 of the proof of Proposition 15.6 (`paper/phi44eps.tex`, lines 5698–5709).
-/

public section

open MeasureTheory Set Filter
open scoped NNReal Topology

namespace Phi44Eps.Proofs.LatticeLangevin

variable {X : Type*} {ϱ : X → ℝ} {M : X → X → ℝ} {K : ℝ}

/-- An initial field and a path of the noise in the weighted classes. -/
structure IsData (ϱ : X → ℝ) (u₀ : X → ℝ) (w : X → ℝ≥0 → ℝ) : Prop where
  initial : IsMajorant ϱ fun x => |u₀ x|
  zero : ∀ x, w x 0 = 0
  continuous : ∀ x, Continuous (w x)
  bound : ∀ T : ℝ≥0, ∃ B, IsMajorant ϱ B ∧ ∀ t ≤ T, ∀ x, |w x t| ≤ B x

/-- `u` solves the equation at every site, and its maxima over bounded time intervals are summable with the weight. -/
structure IsSolution (ϱ : X → ℝ) (M : X → X → ℝ) (a : X → ℝ) (g : ℝ) (w : X → ℝ≥0 → ℝ) (u : ℝ≥0 → X → ℝ) : Prop where
  classPath : IsClassPath ϱ u
  oneSite : ∀ x, OneSite (a x) g (fun t => env M (u t) x) (w x) fun t => u t x

private theorem rate_pos (hK : 0 ≤ K) : 0 < 2 * K + 1 := by linarith

private theorem tsum_step_le (hM : IsWeightedKernel ϱ M K) {G : X → ℝ} (hG : IsMajorant ϱ G) :
    ∑' x, ϱ x * (absOp M G x * (2 * K + 1)⁻¹) ≤ 2⁻¹ * ∑' x, ϱ x * G x := by
  have hl := rate_pos hM.nonneg
  have h0 : 0 ≤ ∑' x, ϱ x * G x := tsum_nonneg fun x => mul_nonneg (hM.pos x).le (hG.nonneg x)
  simp only [← mul_assoc, tsum_mul_right]
  rw [← div_eq_mul_inv, div_le_iff₀ hl]
  refine (tsum_absOp_le hM hG).trans ?_
  nlinarith only [h0, hM.nonneg]

private theorem isMajorant_step (hM : IsWeightedKernel ϱ M K) {G : X → ℝ} (hG : IsMajorant ϱ G) : IsMajorant ϱ fun x => absOp M G x * (2 * K + 1)⁻¹ :=
  (isMajorant_absOp hM hG).mul_const (inv_nonneg.2 (rate_pos hM.nonneg).le)

/-- **Stability.** The difference of two solutions at one site is bounded by the weighted sum of the difference of the data. -/
theorem stability (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {u u' : ℝ≥0 → X → ℝ} {w w' : X → ℝ≥0 → ℝ}
    (hu : IsSolution ϱ M a g w u) (hu' : IsSolution ϱ M a g w' u') {T : ℝ≥0} {e : X → ℝ} (he : DataBound T (u 0) (u' 0) w w' e) (heM : IsMajorant ϱ e) :
    ∀ t ≤ T, ∀ x, ϱ x * |u t x - u' t x| ≤ 2 * (∑' x, ϱ x * e x) * Real.exp ((2 * K + 1) * t) := by
  have hl := rate_pos hM.nonneg
  obtain ⟨B, hB, hle⟩ := hu.classPath.bound T
  obtain ⟨B', hB', hle'⟩ := hu'.classPath.bound T
  set b : ℝ := ∑' x, ϱ x * (B x + B' x) with hb
  set s : ℝ := ∑' x, ϱ x * e x with hs
  have hs0 : 0 ≤ s := tsum_nonneg fun x => mul_nonneg (hM.pos x).le (heM.nonneg x)
  have key : ∀ n : ℕ, ∃ G, IsMajorant ϱ G ∧ ∑' x, ϱ x * G x ≤ 2 * s + 2⁻¹ ^ n * b ∧
      ∀ t ≤ T, ∀ x, |u t x - u' t x| ≤ G x * Real.exp ((2 * K + 1) * t) := by
    intro n
    induction n with
    | zero =>
      refine ⟨_, hB.add hB', by rw [pow_zero, one_mul]; linarith only [hs0], fun t ht x => ?_⟩
      refine ((abs_sub _ _).trans (add_le_add (hle t ht x) (hle' t ht x))).trans ?_
      exact le_mul_of_one_le_right ((hB.add hB').nonneg x) (Real.one_le_exp (by positivity))
    | succ n ih =>
      obtain ⟨G, hG, hsum, h⟩ := ih
      refine ⟨_, heM.add (isMajorant_step hM hG), ?_, picard_step hM ha hg hu.classPath hu'.classPath hu.oneSite hu'.oneSite he heM.nonneg hG hl h⟩
      simp only [mul_add]
      rw [heM.summable.tsum_add (isMajorant_step hM hG).summable]
      have h1 := tsum_step_le hM hG
      rw [pow_succ]
      linarith only [h1, hsum]
  intro t ht x
  have hlim : Tendsto (fun n : ℕ => (2 * s + 2⁻¹ ^ n * b) * Real.exp ((2 * K + 1) * t)) atTop (𝓝 ((2 * s + 0 * b) * Real.exp ((2 * K + 1) * t))) :=
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const b).const_add _).mul_const _
  rw [zero_mul, add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  obtain ⟨G, hG, hsum, h⟩ := key n
  calc ϱ x * |u t x - u' t x| ≤ ϱ x * (G x * Real.exp ((2 * K + 1) * t)) := mul_le_mul_of_nonneg_left (h t ht x) (hM.pos x).le
    _ = ϱ x * G x * Real.exp ((2 * K + 1) * t) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hG.summable.le_tsum x fun y _ => mul_nonneg (hM.pos y).le (hG.nonneg y)).trans hsum) (Real.exp_pos _).le

private theorem dataBound_zero {u₀ : X → ℝ} {w : X → ℝ≥0 → ℝ} {T : ℝ≥0} {B : X → ℝ} (h : ∀ t ≤ T, ∀ x, |w x t| ≤ B x) :
    DataBound T u₀ (fun _ => 0) w (fun _ _ => 0) fun x => |u₀ x| + B x * (2 * √2) := fun x =>
  ⟨√2 * B x, fun t ht => by simpa using mul_le_mul_of_nonneg_left (h t ht x) (Real.sqrt_nonneg 2), by simp only [sub_zero]; linarith⟩

/-- One step of the iteration exists. -/
private theorem exists_step (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {u₀ : X → ℝ} {w : X → ℝ≥0 → ℝ} (hd : IsData ϱ u₀ w)
    {p : ℝ≥0 → X → ℝ} (hp : IsClassPath ϱ p) : ∃ u, IsClassPath ϱ u ∧ u 0 = u₀ ∧ ∀ x, OneSite (a x) g (fun t => env M (p t) x) (w x) fun t => u t x := by
  choose v hv0 hv using fun x => exists_oneSite (ha x) hg (continuous_env hM hp x) (hd.continuous x) (hd.zero x) (u₀ x)
  refine ⟨fun t x => v x t, ⟨fun x => (hv x).continuous, fun T => ?_⟩, funext hv0, hv⟩
  have hl := rate_pos hM.nonneg
  obtain ⟨B, hB, hle⟩ := hd.bound T
  obtain ⟨G, hG, hGle⟩ := hp.bound T
  have he := hd.initial.add (hB.mul_const (c := 2 * √2) (by positivity))
  have h := picard_step hM ha hg hp (isClassPath_zero ϱ) hv (u' := fun _ _ => 0) (w' := fun _ _ => 0)
    (fun x => by simpa only [env, mul_zero, tsum_zero, neg_zero] using oneSite_zero (a x) g) (T := T) (e := fun x => |u₀ x| + B x * (2 * √2))
    (by simpa only [hv0] using dataBound_zero hle) he.nonneg hG hl fun t ht x => by
      rw [sub_zero]
      exact (hGle t ht x).trans (le_mul_of_one_le_right (hG.nonneg x) (Real.one_le_exp (by positivity)))
  refine ⟨_, (he.add (isMajorant_step hM hG)).mul_const (Real.exp_pos ((2 * K + 1) * T)).le, fun t ht x => ?_⟩
  have h1 := h t ht x
  rw [sub_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hl.le)) ?_)
  exact (he.add (isMajorant_step hM hG)).nonneg x

/-- The iterates. -/
private theorem exists_iterates (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {u₀ : X → ℝ} {w : X → ℝ≥0 → ℝ}
    (hd : IsData ϱ u₀ w) : ∃ U : ℕ → ℝ≥0 → X → ℝ, (∀ n, IsClassPath ϱ (U n)) ∧ (U 0 = fun _ _ => 0) ∧ (∀ n, U (n + 1) 0 = u₀) ∧
      ∀ n x, OneSite (a x) g (fun t => env M (U n t) x) (w x) fun t => U (n + 1) t x := by
  choose S hS1 hS2 hS3 using fun p : {p : ℝ≥0 → X → ℝ // IsClassPath ϱ p} => exists_step hM ha hg hd p.2
  set V : ℕ → {p : ℝ≥0 → X → ℝ // IsClassPath ϱ p} := fun n => (fun p => ⟨S p, hS1 p⟩)^[n] ⟨_, isClassPath_zero ϱ⟩ with hV
  have hVs : ∀ n, (V (n + 1)).1 = S (V n) := fun n => by simp only [hV, Function.iterate_succ_apply']
  refine ⟨fun n => (V n).1, fun n => (V n).2, rfl, fun n => ?_, fun n => ?_⟩
  · change (V (n + 1)).1 0 = u₀
    rw [hVs]
    exact hS2 _
  · change ∀ x, OneSite (a x) g (fun t => env M ((V n).1 t) x) (w x) fun t => (V (n + 1)).1 t x
    rw [hVs]
    exact hS3 _

/-- The differences of the iterates decay geometrically on `[0,T]`. -/
private theorem exists_increment_bound (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {w : X → ℝ≥0 → ℝ}
    {u₀ : X → ℝ} {U : ℕ → ℝ≥0 → X → ℝ} (hU : ∀ n, IsClassPath ϱ (U n)) (hU0 : ∀ n, U (n + 1) 0 = u₀)
    (hUs : ∀ n x, OneSite (a x) g (fun t => env M (U n t) x) (w x) fun t => U (n + 1) t x) (T : ℝ≥0) :
    ∃ (G : ℕ → X → ℝ) (P : X → ℝ), IsMajorant ϱ P ∧ (∀ n x, 0 ≤ G n x) ∧ (∀ x, HasSum (fun n => G n x) (P x)) ∧
      ∀ n, ∀ t ≤ T, ∀ x, |U (n + 1) t x - U n t x| ≤ G n x := by
  have hl := rate_pos hM.nonneg
  obtain ⟨B, hB, hle⟩ := (hU 0).bound T
  obtain ⟨B', hB', hle'⟩ := (hU 1).bound T
  set G : ℕ → X → ℝ := fun n => (fun G x => absOp M G x * (2 * K + 1)⁻¹)^[n] fun x => B' x + B x with hG
  have hGs : ∀ n, G (n + 1) = fun x => absOp M (G n) x * (2 * K + 1)⁻¹ := fun n => by simp only [hG, Function.iterate_succ_apply']
  have hGm : ∀ n, IsMajorant ϱ (G n) := by
    intro n
    induction n with
    | zero => exact hB'.add hB
    | succ n ih => rw [hGs]; exact isMajorant_step hM ih
  have hsum : ∀ n, ∑' x, ϱ x * G n x ≤ 2⁻¹ ^ n * ∑' x, ϱ x * G 0 x := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      rw [hGs, pow_succ', mul_assoc]
      exact (tsum_step_le hM (hGm n)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have hinc : ∀ n, ∀ t ≤ T, ∀ x, |U (n + 1) t x - U n t x| ≤ G n x * Real.exp ((2 * K + 1) * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      refine ((abs_sub _ _).trans (add_le_add (hle' t ht x) (hle t ht x))).trans ?_
      exact le_mul_of_one_le_right ((hGm 0).nonneg x) (Real.one_le_exp (by positivity))
    | succ n ih =>
      have h := picard_step hM ha hg (hU (n + 1)) (hU n) (hUs (n + 1)) (hUs n) (T := T) (e := fun _ => 0)
        (fun x => ⟨0, by simp, by simp [hU0]⟩) (fun _ => le_rfl) (hGm n) hl ih
      simpa only [zero_add, hGs] using h
  have hpair : Summable fun p : ℕ × X => ϱ p.2 * G p.1 p.2 := by
    have h0 : (0 : ℕ × X → ℝ) ≤ fun p : ℕ × X => ϱ p.2 * G p.1 p.2 := fun p => mul_nonneg (hM.pos p.2).le ((hGm p.1).nonneg p.2)
    refine (summable_prod_of_nonneg h0).2 ⟨fun n => (hGm n).summable, ?_⟩
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _).of_nonneg_of_le
      (fun n => tsum_nonneg fun x => mul_nonneg (hM.pos x).le ((hGm n).nonneg x)) hsum
  have hGsum : ∀ x, Summable fun n => G n x := fun x => (summable_mul_left_iff (hM.pos x).ne').1 (hpair.prod_symm.prod_factor x)
  have hP : IsMajorant ϱ fun x => ∑' n, G n x := by
    refine ⟨fun x => tsum_nonneg fun n => (hGm n).nonneg x, ?_⟩
    have h := hpair.prod_symm.prod
    simp only [Prod.swap_prod_mk, tsum_mul_left] at h
    exact h
  have hE := (Real.exp_pos ((2 * K + 1) * T)).le
  refine ⟨fun n x => G n x * Real.exp ((2 * K + 1) * T), _, hP.mul_const hE, fun n x => mul_nonneg ((hGm n).nonneg x) hE, fun x => (hGsum x).hasSum.mul_right _,
    fun n t ht x => (hinc n t ht x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hl.le)) ((hGm n).nonneg x)

/-- **Existence.** -/
theorem exists_solution [Countable X] (hM : IsWeightedKernel ϱ M K) {a : X → ℝ} {g : ℝ} (ha : ∀ x, 0 ≤ a x) (hg : 0 ≤ g) {u₀ : X → ℝ} {w : X → ℝ≥0 → ℝ}
    (hd : IsData ϱ u₀ w) : ∃ u, u 0 = u₀ ∧ IsSolution ϱ M a g w u := by
  obtain ⟨U, hU, hUz, hU0, hUs⟩ := exists_iterates hM ha hg hd
  choose G P hP hG0 hGP hinc using exists_increment_bound hM ha hg hU hU0 hUs
  have hsm : ∀ t x, Summable fun n => U (n + 1) t x - U n t x := fun t x =>
    .of_norm_bounded (hGP t x).summable fun n => hinc t n t le_rfl x
  have hUsum : ∀ n t x, U n t x = ∑ k ∈ Finset.range n, (U (k + 1) t x - U k t x) := fun n t x => by
    rw [Finset.sum_range_sub (fun k => U k t x), hUz, sub_zero]
  set u : ℝ≥0 → X → ℝ := fun t x => ∑' n, (U (n + 1) t x - U n t x) with hu
  have hlim : ∀ t x, Tendsto (fun n => U n t x) atTop (𝓝 (u t x)) := fun t x => by
    simpa only [← hUsum] using (hsm t x).hasSum.tendsto_sum_nat
  have hUP : ∀ T, ∀ t ≤ T, ∀ n x, |U n t x| ≤ P T x := by
    intro T t ht n x
    rw [hUsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => hinc T k t ht x).trans ?_)
    exact sum_le_hasSum _ (fun k _ => hG0 T k x) (hGP T x)
  have huP : ∀ T, ∀ t ≤ T, ∀ x, |u t x| ≤ P T x := fun T t ht x => le_of_tendsto' (hlim t x).abs fun n => hUP T t ht n x
  have huc : IsClassPath ϱ u := by
    refine ⟨fun x => continuous_iff_continuousAt.2 fun t => ?_, fun T => ⟨P T, hP T, huP T⟩⟩
    have h : ContinuousOn (fun s => ∑' n, (U (n + 1) s x - U n s x)) (Iic (t + 1)) :=
      continuousOn_tsum (fun n => (((hU (n + 1)).continuous x).sub ((hU n).continuous x)).continuousOn) (hGP (t + 1) x).summable
        fun n s hs => hinc (t + 1) n s hs x
    exact h.continuousAt (Iic_mem_nhds (lt_add_one t))
  have hu0 : u 0 = u₀ := funext fun x => tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim 0 x)) (by simp only [hU0]; exact tendsto_const_nhds)
  refine ⟨u, hu0, huc, fun x => ⟨huc.continuous x, fun t => ?_⟩⟩
  have hr := continuous_real_toNNReal
  have henv : ∀ s, Tendsto (fun n => env M (U n s) x) atTop (𝓝 (env M (u s) x)) := fun s => by
    refine (tendsto_tsum_of_dominated_convergence (summable_absOp hM (hP s) x) (fun y => (hlim s y).const_mul (M x y)) (.of_forall fun n y => ?_)).neg
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hUP s s le_rfl n y) (abs_nonneg _)
  have hint : Tendsto (fun n => ∫ s in (0 : ℝ)..t, (env M (U n s.toNNReal) x - a x * U (n + 1) s.toNNReal x - g * U (n + 1) s.toNNReal x ^ 3)) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, (env M (u s.toNNReal) x - a x * u s.toNNReal x - g * u s.toNNReal x ^ 3))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => absOp M (P t) x + a x * P t x + g * P t x ^ 3) (.of_forall fun n => ?_)
      (.of_forall fun n => .of_forall fun s hs => ?_) intervalIntegrable_const (.of_forall fun s _ => ?_)
    · have h1 := (continuous_env hM (hU n) x).comp hr
      have h2 := ((hU (n + 1)).continuous x).comp hr
      exact ((h1.sub (h2.const_mul (a x))).sub ((h2.pow 3).const_mul g)).aestronglyMeasurable
    · rw [uIoc_of_le (NNReal.coe_nonneg t)] at hs
      have hst : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
      have h1 := abs_env_le hM (hP t) (hUP t _ hst n) x
      have h2 := hUP t _ hst (n + 1) x
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 ?_)) ?_)
      · rw [abs_mul, abs_of_nonneg (ha x)]
        exact mul_le_mul_of_nonneg_left h2 (ha x)
      · rw [abs_mul, abs_of_nonneg hg, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 3) hg
    · have h2 := (tendsto_add_atTop_iff_nat 1).2 (hlim s.toNNReal x)
      exact ((henv _).sub (h2.const_mul (a x))).sub ((h2.pow 3).const_mul g)
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (hlim t x)) ?_
  have h := (hint.const_add (u₀ x)).add_const (√2 * w x t)
  rw [hu0]
  refine h.congr fun n => ?_
  rw [(hUs n x).integral_eq t, hU0]

end Phi44Eps.Proofs.LatticeLangevin
