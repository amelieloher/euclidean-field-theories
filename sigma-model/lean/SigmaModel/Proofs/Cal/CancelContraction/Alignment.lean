module

public import SigmaModel.Proofs.Cal.CancelRemainder.Path
public import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Read a test relative to an aligned field, P2:L4940–4943
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.CalCancelContraction

open Compact Bg Set

private theorem normalized_segment_bound {X E : Type} [Fintype X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (S : Finset X) (F : Config X n → E) {C D : ℝ}
    (hD : 0 ≤ D) (e : Sph n) (r : X → Amb n) (t : ℝ)
    (hpos : ∀ z, 1/2 ≤ ‖(e : Amb n) + t • r z‖) (hle : ∀ z ∈ S, ‖r z‖ ≤ D)
    (hsmooth : ∀ v, DifferentiableAt ℝ (normalizedExtension F) (ambientConfig v))
    (hderiv : ∀ (v : Config X n) (w : X → Amb n),
      (∀ x, ⟪(v x : Amb n), w x⟫ = 0) → ∀ t : ℝ, 0 ≤ t → (∀ x ∈ S, ‖w x‖ ≤ t) →
        ‖fderiv ℝ (normalizedExtension F) (ambientConfig v) w‖ ≤ C*t) :
    ∃ v : E, HasDerivAt (fun t : ℝ => normalizedExtension F
      (fun z => hat ((e : Amb n) + t • r z))) v t ∧ ‖v‖ ≤ C*(2*D) := by
  let P := fun t : ℝ => fun z => (e : Amb n) + t • r z
  let N := fun t : ℝ => fun z => hat (P t z)
  have hz (x : X) : P t x ≠ 0 :=
    norm_pos_iff.1 ((by norm_num : (0 : ℝ) < 1/2).trans_le (hpos x))
  choose w hw using fun z : X =>
    CalCancelRemainder.exists_hasDerivAt_normalize (e : Amb n) (r z) t (hz z)
  let v : Config X n := fun z => unitSpin (P t z) (hz z)
  have hv : N t = ambientConfig v := rfl
  have hN : HasDerivAt N w t := hasDerivAt_pi.mpr fun z => (hw z).1
  have h := (hsmooth v).hasFDerivAt.comp_hasDerivAt_of_eq t hN hv
  refine ⟨_, h, hderiv v w (fun z => (hw z).2.1) (2*D) (by positivity) ?_⟩
  intro z hzS
  have hnorm : ‖P t z‖⁻¹ ≤ 2 := by
    apply inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2)
    simpa using hpos z
  exact ((hw z).2.2).trans (mul_le_mul hnorm (hle z hzS) (norm_nonneg _) (by norm_num))

/-- A global bound and a tangent derivative bound control an aligned difference by
the sum of the chords in the test patch. -/
theorem value_at_alignment_le {X E : Type} [Fintype X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (S : Finset X) (F : Config X n → E) {C : ℝ}
    (hC : 0 ≤ C) (e : Sph n) (q : Config X n) (hzero : F (fun _ => e) = 0)
    (hlocal : ∀ a b, Set.EqOn a b (S : Set X) → F a = F b)
    (hglobal : ∀ v, ‖F v‖ ≤ C)
    (hsmooth : ∀ v, DifferentiableAt ℝ (normalizedExtension F) (ambientConfig v))
    (hderiv : ∀ (v : Config X n) (w : X → Amb n),
      (∀ x, ⟪(v x : Amb n), w x⟫ = 0) → ∀ t : ℝ, 0 ≤ t → (∀ x ∈ S, ‖w x‖ ≤ t) →
        ‖fderiv ℝ (normalizedExtension F) (ambientConfig v) w‖ ≤ C*t) :
    ‖F q‖ ≤ 2*C * ∑ z ∈ S, ‖(q z : Amb n) - e‖ := by
  classical
  let D := ∑ z ∈ S, ‖(q z : Amb n) - e‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hle (z : X) (hz : z ∈ S) : ‖(q z : Amb n) - e‖ ≤ D :=
    Finset.single_le_sum (f := fun x => ‖(q x : Amb n) - e‖) (fun _ _ => norm_nonneg _) hz
  change ‖F q‖ ≤ 2*C*D
  by_cases hclose : ∀ z ∈ S, ‖(q z : Amb n) - e‖ ≤ 1
  · let q' : Config X n := fun z => if z ∈ S then q z else e
    let r (z : X) := (q' z : Amb n) - e
    have hr (z : X) : ‖r z‖ ≤ 1 := by
      by_cases hz : z ∈ S
      · simpa [r, q', hz] using hclose z hz
      · simp [r, q', hz]
    have hle' (z : X) (hz : z ∈ S) : ‖r z‖ ≤ D := by
      simpa [r, q', hz] using hle z hz
    have he : ‖(e : Amb n)‖ = 1 := by simp
    let P := fun t : ℝ => fun z => (e : Amb n) + t • r z
    have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (z : X) : 1/2 ≤ ‖P t z‖ := by
      have he1 := norm_sub_sq_real (q' z : Amb n) (e : Amb n)
      rw [norm_eq_of_mem_sphere (q' z), he, one_pow, real_inner_comm] at he1
      change ‖r z‖^2 = _ at he1
      have h := pow_le_pow_left₀ (norm_nonneg (r z)) (hr z) 2
      have hdot : 1/2 ≤ ⟪(e : Amb n), (q' z : Amb n)⟫ := by nlinarith
      have hp : ⟪(e : Amb n), P t z⟫ ≤ ‖P t z‖ := by
        simpa only [he, one_mul] using real_inner_le_norm (e : Amb n) (P t z)
      have hx := mul_le_mul_of_nonneg_left hdot ht.1
      have ht1 := ht.2
      dsimp only [P, r] at hp
      rw [inner_add_right, real_inner_smul_right, inner_sub_right,
        real_inner_self_eq_norm_sq, he, one_pow] at hp
      nlinarith only [hp, hx, ht1]
    let N := fun t : ℝ => fun z => hat (P t z)
    have hstep (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        ∃ v : E, HasDerivAt (normalizedExtension F ∘ N) v t ∧ ‖v‖ ≤ C*(2*D) := by
      exact normalized_segment_bound S F hD e r t (hpos t ht) hle' hsmooth hderiv
    choose! W hW hWb using hstep
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := normalizedExtension F ∘ N) (f' := W) (C := C*(2*D))
      (fun t ht => (hW t ht).hasDerivWithinAt)
      (fun t ht => hWb t (Ico_subset_Icc_self ht))
    have h0 : N 0 = ambientConfig (fun _ : X => e) := by
      funext x
      simp [N, P, hat, he, ambientConfig]
    have h1 : N 1 = ambientConfig q' := by
      funext x
      simp [N, P, r, hat, ambientConfig, add_sub_cancel, norm_eq_of_mem_sphere]
    have hq' : F q' = F q := hlocal q' q fun x hx => ite_eq_left hx
    rw [Function.comp_apply, Function.comp_apply, h0, h1] at h
    change ‖normalizedExtension F (fun x => (q' x : Amb n)) -
      normalizedExtension F (fun _ : X => (e : Amb n))‖ ≤ C * (2 * D) at h
    rw [CompactMinimumComparison.normalizedExtension_coe,
      CompactMinimumComparison.normalizedExtension_coe, hq', hzero, sub_zero] at h
    linarith only [h]
  · push Not at hclose
    obtain ⟨z, hz, hz1⟩ := hclose
    have hCD := mul_le_mul_of_nonneg_left (hz1.le.trans (hle z hz)) hC
    exact (hglobal q).trans (by nlinarith)

end SigmaModel.CalCancelContraction


