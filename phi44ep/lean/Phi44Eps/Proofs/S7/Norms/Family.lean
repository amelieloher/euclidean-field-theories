module

public import Phi44Eps.Proofs.S7.Norms.Pairing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Families of weights that are Lipschitz in the length, in weighted `ℓ¹`

Paper `paper/phi44eps.tex`, lines 2129–2134: "The error is uniform in `f`, because … the derivative of the weights of `E_R` is continuous in `R` in `ℓ¹` with the weight". It suffices that every
weight is differentiable at `R` and that the difference quotients have a common summable bound, `LipFamily`. Then the difference quotients converge in the weighted `ℓ¹`, by dominated convergence.
-/

@[expose] public section

open Finset Filter
open scoped Topology

namespace Phi44Eps.Proofs.NormFlow

section Calculus

variable {X : Type} {R : ℝ} {ω : X → ℝ} {E E' : ℝ → X → ℝ}

/-- Near the length `R`, the functions `E r` and the difference quotients at `R` have a common summable bound in `ℓ¹` with the weight `ω`. -/
def LipFamily (R : ℝ) (ω : X → ℝ) (E : ℝ → X → ℝ) : Prop :=
  ∃ M : X → ℝ, Summable M ∧ ∀ᶠ r in 𝓝 R, ∀ x, |E r x| * ω x ≤ M x ∧ |E r x - E R x| * ω x ≤ |r - R| * M x

theorem LipFamily.add (h : LipFamily R ω E) (h' : LipFamily R ω E') (hω : ∀ x, 0 ≤ ω x) : LipFamily R ω fun r x => E r x + E' r x := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨M', hM', h'⟩ := h'
  refine ⟨fun x => M x + M' x, hM.add hM', ?_⟩
  filter_upwards [h, h'] with r h h' x
  constructor
  · refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hω x)).trans ?_
    linarith [(h x).1, (h' x).1]
  · rw [add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hω x)).trans ?_
    linarith [(h x).2, (h' x).2]

/-- The product with a function of the length that is differentiable at `R`. -/
theorem LipFamily.smul (h : LipFamily R ω E) (hω : ∀ x, 0 ≤ ω x) {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ R) :
    LipFamily R ω fun r x => φ r * E r x := by
  obtain ⟨M, hM, h⟩ := h
  obtain ⟨C, hC⟩ := hφ.hasDerivAt.isBigO_sub.bound
  have hb : ∀ᶠ r in 𝓝 R, |φ r| ≤ |φ R| + 1 :=
    (hφ.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one |φ R|))).mono fun _ h => h.le
  refine ⟨fun x => (|φ R| + 1 + |C|) * M x, hM.mul_left _, ?_⟩
  filter_upwards [h, hC, hb] with r h hC hb x
  have h0 : 0 ≤ |E r x| * ω x := mul_nonneg (abs_nonneg _) (hω x)
  have h0' : 0 ≤ |E r x - E R x| * ω x := mul_nonneg (abs_nonneg _) (hω x)
  have hM0 : 0 ≤ M x := h0.trans (h x).1
  have hC' : |φ r - φ R| ≤ |C| * |r - R| := hC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
  constructor
  · calc |φ r * E r x| * ω x = |φ r| * (|E r x| * ω x) := by rw [abs_mul, mul_assoc]
      _ ≤ (|φ R| + 1) * M x := mul_le_mul hb (h x).1 h0 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg C)) hM0
  · calc |φ r * E r x - φ R * E R x| * ω x = |(φ r - φ R) * E r x + φ R * (E r x - E R x)| * ω x := by congr 2; ring
      _ ≤ (|φ r - φ R| * |E r x| + |φ R| * |E r x - E R x|) * ω x := by
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (hω x)
        rw [abs_mul, abs_mul]
      _ = |φ r - φ R| * (|E r x| * ω x) + |φ R| * (|E r x - E R x| * ω x) := by ring
      _ ≤ |C| * |r - R| * M x + (|φ R| + 1) * (|r - R| * M x) :=
        add_le_add (mul_le_mul hC' (h x).1 h0 (by positivity)) (mul_le_mul (le_add_of_nonneg_right zero_le_one) (h x).2 h0' (by positivity))
      _ = _ := by ring

theorem LipFamily.sum {κ : Type*} (s : Finset κ) {E : κ → ℝ → X → ℝ} (hω : ∀ x, 0 ≤ ω x) (h : ∀ k ∈ s, LipFamily R ω (E k)) :
    LipFamily R ω fun r x => ∑ k ∈ s, E k r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, summable_zero, Eventually.of_forall fun r x => by simp⟩
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (h k (mem_insert_self k s)).add (ih fun j hj => h j (mem_insert_of_mem hj)) hω

/-- A smaller weight, up to a constant. -/
theorem LipFamily.weight (h : LipFamily R ω E) {ω' : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hω : ∀ x, ω' x ≤ C * ω x) : LipFamily R ω' E := by
  obtain ⟨M, hM, h⟩ := h
  refine ⟨fun x => C * M x, hM.mul_left C, h.mono fun r h x => ⟨?_, ?_⟩⟩
  · calc _ ≤ |E r x| * (C * ω x) := mul_le_mul_of_nonneg_left (hω x) (abs_nonneg _)
      _ = C * (|E r x| * ω x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h x).1 hC
  · calc _ ≤ |E r x - E R x| * (C * ω x) := mul_le_mul_of_nonneg_left (hω x) (abs_nonneg _)
      _ = C * (|E r x - E R x| * ω x) := by ring
      _ ≤ C * (|r - R| * M x) := mul_le_mul_of_nonneg_left (h x).2 hC
      _ = _ := by ring

end Calculus

/-! ### Weights of configurations -/

section Weights

variable {m : ℕ} {R : ℝ} {E : ℝ → (Fin m → Site) → ℝ} {D : (Fin m → Site) → ℝ}

/-- The weight is `1 + max_i |x_i|`. -/
def MomentLip (R : ℝ) (E : ℝ → (Fin m → Site) → ℝ) : Prop :=
  LipFamily R (fun x : PinnedFamily Site m => size x.1) fun r x => E r x.1

theorem MomentLip.hasMoment (h : MomentLip R E) : ∀ᶠ r in 𝓝 R, HasMoment (E r) := by
  obtain ⟨M, hM, h⟩ := h
  exact h.mono fun r h => Summable.of_nonneg_of_le (fun x => mul_nonneg (abs_nonneg _) (size_pos x.1).le) (fun x => (h x).1) hM

theorem MomentLip.momentNorm_sub_le (h : MomentLip R E) : ∃ S : ℝ, ∀ᶠ r in 𝓝 R, momentNorm (fun x => E r x - E R x) ≤ |r - R| * S := by
  have hm := h.hasMoment
  obtain ⟨M, hM, h⟩ := h
  refine ⟨∑' x, M x, ?_⟩
  filter_upwards [h, hm] with r h hr
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun x => (h x).2) (hr.sub hm.self_of_nhds) (hM.mul_left _)

/-- The difference quotient at the length `R`. -/
noncomputable def quotient (E : ℝ → (Fin m → Site) → ℝ) (R r : ℝ) (x : Fin m → Site) : ℝ := (r - R)⁻¹ * (E r x - E R x)

private theorem quotient_bound {M : PinnedFamily Site m → ℝ} {r : ℝ} (hr : r ≠ R)
    (h : ∀ x : PinnedFamily Site m, |E r x.1 - E R x.1| * size x.1 ≤ |r - R| * M x) (x : PinnedFamily Site m) :
    |quotient E R r x.1| * size x.1 ≤ M x := by
  have h0 : 0 < |r - R| := abs_pos.2 (sub_ne_zero.2 hr)
  rw [quotient, abs_mul, abs_inv, mul_assoc]
  exact (inv_mul_le_iff₀ h0).2 (h x)

private theorem tendsto_quotient (hd : ∀ x, HasDerivAt (fun r => E r x) (D x) R) (x : Fin m → Site) :
    Tendsto (fun r => quotient E R r x) (𝓝[≠] R) (𝓝 (D x)) :=
  (hasDerivAt_iff_tendsto_slope.1 (hd x)).congr fun r => by rw [slope_def_field, quotient, div_eq_inv_mul]

/-- The derivatives have a finite first moment, and the difference quotients converge to them in the weighted `ℓ¹`. -/
theorem MomentLip.derivative (h : MomentLip R E) (hd : ∀ x, HasDerivAt (fun r => E r x) (D x) R) :
    HasMoment D ∧ (∀ᶠ r in 𝓝[≠] R, HasMoment (quotient E R r)) ∧
      Tendsto (fun r => momentNorm fun x => quotient E R r x - D x) (𝓝[≠] R) (𝓝 0) := by
  obtain ⟨M, hM, h⟩ := h
  have hq : ∀ᶠ r in 𝓝[≠] R, ∀ x : PinnedFamily Site m, |quotient E R r x.1| * size x.1 ≤ M x := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with r h hr
    exact quotient_bound hr fun x => (h x).2
  have hD (x : PinnedFamily Site m) : |D x.1| * size x.1 ≤ M x :=
    le_of_tendsto (((tendsto_quotient hd x.1).abs).mul_const _) (hq.mono fun r h => h x)
  have h0 (w : (Fin m → Site) → ℝ) (x : PinnedFamily Site m) : 0 ≤ |w x.1| * size x.1 := mul_nonneg (abs_nonneg _) (size_pos x.1).le
  refine ⟨Summable.of_nonneg_of_le (h0 D) hD hM, hq.mono fun r h => Summable.of_nonneg_of_le (h0 _) h hM, ?_⟩
  have ht : Tendsto (fun r => ∑' x : PinnedFamily Site m, |quotient E R r x.1 - D x.1| * size x.1) (𝓝[≠] R)
      (𝓝 (∑' _ : PinnedFamily Site m, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (hM.add hM) (fun x => ?_) (hq.mono fun r h x => ?_)
    · have h1 := (((tendsto_quotient hd x.1).sub_const (D x.1)).abs).mul_const (size x.1)
      simpa only [sub_self, abs_zero, zero_mul] using h1
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (size_pos x.1).le)]
      refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (size_pos x.1).le).trans ?_
      rw [add_mul]
      exact add_le_add (h x) (hD x)
  rwa [tsum_zero] at ht

/-- If the total mass does not depend on the length, the derivatives have total mass zero. -/
theorem MomentLip.mass_derivative (h : MomentLip R E) (hd : ∀ x, HasDerivAt (fun r => E r x) (D x) R)
    (hmass : ∀ᶠ r in 𝓝 R, shapeMass (E r) = 0) : shapeMass D = 0 := by
  obtain ⟨hD, hq, ht⟩ := h.derivative hd
  have hm := h.hasMoment
  have hle : ∀ᶠ r in 𝓝[≠] R, |shapeMass D| ≤ momentNorm fun x => quotient E R r x - D x := by
    filter_upwards [hq, hm.filter_mono nhdsWithin_le_nhds, hmass.filter_mono nhdsWithin_le_nhds] with r hq hr h0
    have h1 : shapeMass (quotient E R r) = 0 := by
      have h2 : shapeMass (quotient E R r) = (r - R)⁻¹ * (shapeMass (E r) - shapeMass (E R)) := by
        rw [shapeMass, shapeMass, shapeMass, ← hr.summable.tsum_sub hm.self_of_nhds.summable, ← tsum_mul_left]
        rfl
      rw [h2, h0, hmass.self_of_nhds, sub_zero, mul_zero]
    have h2 : shapeMass D = -∑' x : PinnedFamily Site m, (quotient E R r x.1 - D x.1) := by
      rw [hq.summable.tsum_sub hD.summable]
      change _ = -(shapeMass (quotient E R r) - shapeMass D)
      rw [h1]
      ring
    rw [h2, abs_neg]
    refine tsum_of_norm_bounded (f := fun x : PinnedFamily Site m => quotient E R r x.1 - D x.1) (hq.sub hD).hasSum fun x => ?_
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_size x.1)
  exact abs_nonpos_iff.1 (ge_of_tendsto ht hle)

end Weights

end Phi44Eps.Proofs.NormFlow
