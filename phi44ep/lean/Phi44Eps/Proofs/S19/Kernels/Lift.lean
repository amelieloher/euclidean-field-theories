module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Proofs.S8.Cutoff.ExpMoment
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exponential moments on the torus through lifts to `ℤ³`

Paper `paper/phi44eps.tex`, lines 8295–8310. A nonnegative function `F` on the torus is lifted to `ℤ³`: it is the image under the projection of a family of point masses `f i` at the sites `X i`, and the sums of `f i e^{θ·X i}` are at most `M` for
all `θ` in a cube (`HasLift`). On `ℤ³` the weight `e^{θ·x}` is multiplicative, so the lift of a convolution is the family of the sums `X i + Y j`, and the bounds multiply (`HasLift.conv`). A lift bounds the exponential moment on the torus
(`HasLift.moment_le`), and `HasLift.resolvent_moment_le` is the Neumann series.
-/

public section

open Finset Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.BlockSymbol

open Cutoff

variable {N : ℕ} [NeZero N] {a : ℝ} {F G : TorusSite N → ℝ≥0∞} {p q : ℝ≥0∞}

/-- `F` is the projection of a family of masses on `ℤ³` with exponential moments at most `M`. -/
@[expose] def HasLift (a : ℝ) (F : TorusSite N → ℝ≥0∞) (M : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (f : ι → ℝ≥0∞) (X : ι → Site), (∀ φ : TorusSite N → ℝ≥0∞, ∑ x, F x * φ x = ∑' i, f i * φ (torusProj N (X i))) ∧
    ∀ θ : Fin 3 → ℝ, (∀ k, |θ k| ≤ a) → ∑' i, f i * ENNReal.ofReal (expWeight θ (X i)) ≤ M

omit [NeZero N] in
private theorem proj_add (x y : Site) : torusProj N (x + y) = torusProj N x + torusProj N y := by
  funext k
  simp [torusProj]

/-- The lift of a convolution. -/
theorem HasLift.conv (hF : HasLift a F p) (hG : HasLift a G q) : HasLift a (fun x => ∑ z, F (x - z) * G z) (p * q) := by
  obtain ⟨ι, f, X, h1, h2⟩ := hF
  obtain ⟨κ, g, Y, h3, h4⟩ := hG
  refine ⟨ι × κ, fun i => f i.1 * g i.2, fun i => X i.1 + Y i.2, fun φ => ?_, fun θ hθ => ?_⟩
  · calc ∑ x, (∑ z, F (x - z) * G z) * φ x = ∑ z, G z * ∑ x, F x * φ (x + z) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Equiv.sum_comp (Equiv.addRight z)]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Equiv.coe_addRight, add_sub_cancel_right]
          ring
      _ = ∑' z, ∑' i, G z * (f i * φ (torusProj N (X i) + z)) := by
          rw [tsum_fintype]
          exact Finset.sum_congr rfl fun z _ => by rw [h1 fun x => φ (x + z), ENNReal.tsum_mul_left]
      _ = ∑' i, f i * ∑ z, G z * φ (torusProj N (X i) + z) := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun i => ?_
          rw [tsum_fintype, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = ∑' i, ∑' j, f i * g j * φ (torusProj N (X i + Y j)) := by
          refine tsum_congr fun i => ?_
          rw [h3 fun z => φ (torusProj N (X i) + z), ← ENNReal.tsum_mul_left]
          exact tsum_congr fun j => by rw [proj_add, mul_assoc]
      _ = _ := (ENNReal.tsum_prod (f := fun i j => f i * g j * φ (torusProj N (X i + Y j)))).symm
  · calc ∑' i : ι × κ, f i.1 * g i.2 * ENNReal.ofReal (expWeight θ (X i.1 + Y i.2))
        = ∑' i, ∑' j, f i * ENNReal.ofReal (expWeight θ (X i)) * (g j * ENNReal.ofReal (expWeight θ (Y j))) := by
          rw [← ENNReal.tsum_prod]
          refine tsum_congr fun i => ?_
          rw [expWeight_add, ENNReal.ofReal_mul (expWeight_nonneg _ _)]
          ring
      _ = (∑' i, f i * ENNReal.ofReal (expWeight θ (X i))) * ∑' j, g j * ENNReal.ofReal (expWeight θ (Y j)) := by
          simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      _ ≤ p * q := mul_le_mul' (h2 θ hθ) (h4 θ hθ)

/-- The lift of a sum. -/
theorem HasLift.add (hF : HasLift a F p) (hG : HasLift a G q) : HasLift a (fun x => F x + G x) (p + q) := by
  obtain ⟨ι, f, X, h1, h2⟩ := hF
  obtain ⟨κ, g, Y, h3, h4⟩ := hG
  refine ⟨ι ⊕ κ, Sum.elim f g, Sum.elim X Y, fun φ => ?_, fun θ hθ => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, h1, h3]
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    rfl
  · rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact add_le_add (h2 θ hθ) (h4 θ hθ)

/-- The mass one at the origin. -/
theorem hasLift_delta : HasLift a (fun x : TorusSite N => if x = 0 then 1 else 0) 1 := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun φ => ?_, fun θ _ => ?_⟩
  · have h : torusProj N 0 = 0 := by
      funext k
      simp [torusProj]
    simp [h]
  · simp [expWeight_zero]

/-- A finite function has a lift, with some finite bound. -/
theorem exists_hasLift (hF : ∀ x, F x ≠ ⊤) : ∃ m : ℝ≥0∞, m ≠ ⊤ ∧ HasLift a F m := by
  refine ⟨∑ x, F x * ENNReal.ofReal (Real.exp (∑ k, a * |(torusRep x k : ℝ)|)), ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (hF x) ENNReal.ofReal_ne_top,
    TorusSite N, F, torusRep, fun φ => ?_, fun θ hθ => ?_⟩
  · simp only [tsum_fintype, torusProj_torusRep]
  · rw [tsum_fintype]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Finset.sum_le_sum fun k _ => ?_))) _
    calc θ k * (torusRep x k : ℝ) ≤ |θ k * (torusRep x k : ℝ)| := le_abs_self _
      _ = |θ k| * |(torusRep x k : ℝ)| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hθ k) (abs_nonneg _)

/-- `e^{a|x|}` is at most the sum of `e^{θ·x}` over the eight vectors `θ` with the entries `±a`. -/
private theorem exp_norm_le (ha : 0 ≤ a) (x : Site) : Real.exp (a * siteNorm x) ≤ ∑ s : Fin 3 → Bool, expWeight (fun k => if s k then a else -a) x := by
  refine le_trans ?_ (Finset.single_le_sum (f := fun s : Fin 3 → Bool => expWeight (fun k => if s k then a else -a) x) (fun s _ => expWeight_nonneg _ _) (Finset.mem_univ fun k => decide (0 ≤ x k)))
  refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left (KernelBounds.siteNorm_le_sum x) ha).trans_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : 0 ≤ x k
  · have h1 : (0 : ℝ) ≤ x k := Int.cast_nonneg h
    simp [h, abs_of_nonneg h1]
  · have h1 : (x k : ℝ) ≤ 0 := Int.cast_nonpos.2 (le_of_not_ge h)
    simp [h, abs_of_nonpos h1]

/-- **The exponential moment on the torus.** -/
theorem HasLift.moment_le (ha : 0 ≤ a) (hF : HasLift a F p) : ∑ x, F x * ENNReal.ofReal (Real.exp (a * torusNorm x)) ≤ 8 * p := by
  obtain ⟨ι, f, X, h1, h2⟩ := hF
  rw [h1]
  calc ∑' i, f i * ENNReal.ofReal (Real.exp (a * torusNorm (torusProj N (X i))))
      ≤ ∑' i, ∑' s : Fin 3 → Bool, f i * ENNReal.ofReal (expWeight (fun k => if s k then a else -a) (X i)) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [tsum_fintype, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun s _ => expWeight_nonneg _ _]
        refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_) (exp_norm_le ha (X i)))) _
        exact mul_le_mul_of_nonneg_left (LowerKernel.torusNorm_torusProj_le _) ha
    _ = ∑' s : Fin 3 → Bool, ∑' i, f i * ENNReal.ofReal (expWeight (fun k => if s k then a else -a) (X i)) := ENNReal.tsum_comm
    _ ≤ ∑' _s : Fin 3 → Bool, p := by
        refine ENNReal.tsum_le_tsum fun s => h2 _ fun k => ?_
        split_ifs
        · rw [abs_of_nonneg ha]
        · rw [abs_neg, abs_of_nonneg ha]
    _ = 8 * p := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
        simp

/-- **The Neumann series**: if `V = δ + F * V` for a finite `V`, and `F` has a lift with the bound `q < 1`, then the exponential moment of `V` is at most `8/(1-q)`. -/
theorem HasLift.resolvent_moment_le (ha : 0 ≤ a) {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hF : HasLift a F (.ofReal q)) {V : TorusSite N → ℝ≥0∞} (hV : ∀ x, V x ≠ ⊤)
    (h : ∀ x, V x = (if x = 0 then 1 else 0) + ∑ z, F (x - z) * V z) : ∑ x, V x * ENNReal.ofReal (Real.exp (a * torusNorm x)) ≤ .ofReal (8 / (1 - q)) := by
  obtain ⟨m, hm, hm1⟩ := exists_hasLift (a := a) hV
  have h1 : 0 < 1 - q := sub_pos.2 hq
  have hstep (n : ℕ) : HasLift a V (.ofReal (1 / (1 - q) + q ^ n * m.toReal)) := by
    induction n with
    | zero =>
      obtain ⟨ι, f, X, h2, h3⟩ := hm1
      refine ⟨ι, f, X, h2, fun θ hθ => (h3 θ hθ).trans ?_⟩
      rw [← ENNReal.ofReal_toReal hm, pow_zero, one_mul, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      have h2 := (hasLift_delta (N := N) (a := a)).add (hF.conv ih)
      rw [← funext h] at h2
      convert h2 using 1
      rw [← ENNReal.ofReal_mul hq0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      congr 1
      field_simp
      ring
  have hlim : Tendsto (fun n : ℕ => 8 * ENNReal.ofReal (1 / (1 - q) + q ^ n * m.toReal)) atTop (𝓝 (.ofReal (8 / (1 - q)))) := by
    have h2 : Tendsto (fun n : ℕ => 8 * (1 / (1 - q) + q ^ n * m.toReal)) atTop (𝓝 (8 * (1 / (1 - q) + 0 * m.toReal))) :=
      (((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).mul_const _).const_add _).const_mul _
    have h3 := ENNReal.tendsto_ofReal h2
    have e : 8 * (1 / (1 - q) + 0 * m.toReal) = 8 / (1 - q) := by ring
    rw [e] at h3
    refine h3.congr fun n => ?_
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
  exact ge_of_tendsto' hlim fun n => (hstep n).moment_le ha

end Phi44Eps.Proofs.BlockSymbol
