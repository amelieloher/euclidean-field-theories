module

public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Join.PathCalculus.SphereArc
public import SigmaModel.Proofs.Moves.NoiseFlow.SphereArc
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Sum of chords for `TiltRuleLipschitz` (P2:L5668–5669, L5681–5684)

First derivatives along individual spins control changes on any finite read set.
-/

public section

open SigmaModel.Compact Set InnerProductGeometry

namespace SigmaModel.TiltRuleLipschitz

open CompactLocalCentres CompactMoveLipschitz

private theorem single_derivative_le {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {f : Config I n → E}
    (q : Config I n) (i : I) {M : ℝ}
    (h : ∀ w : Amb n, ‖w‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension f) (fun x => (q x : Amb n)) (Pi.single i w)‖ ≤ M)
    (w : Amb n) :
    ‖fderiv ℝ (normalizedExtension f) (fun x => (q x : Amb n)) (Pi.single i w)‖ ≤ M * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hwpos := norm_pos_iff.mpr hw
  have hunit : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwpos.ne']
  have hbound := h _ hunit
  rw [Pi.single_smul, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hwpos,
    mul_comm] at hbound
  exact hbound

/-- If a function reads only `K`, first-derivative bounds on those coordinates give a
Lipschitz bound in the sum of their chord distances. -/
theorem norm_sub_le_sum_chord {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (hn : 2 ≤ n)
    (f : Config I n → E)
    (hf : ContDiffOn ℝ 1 (normalizedExtension f) (ambientChart Set.univ))
    (K : Finset I) (hloc : ∀ q q' : Config I n, (∀ i ∈ K, q i = q' i) → f q = f q')
    {M : ℝ} (hM : 0 ≤ M)
    (hder : ∀ (q : Config I n) i, i ∈ K → ∀ w : Amb n, ‖w‖ ≤ 1 →
      ‖fderiv ℝ (normalizedExtension f) (fun x => (q x : Amb n)) (Pi.single i w)‖ ≤ M)
    (q q' : Config I n) : ‖f q - f q'‖ ≤ 2 * M * ∑ i ∈ K, dist (q i) (q' i) := by
  have hdim : 1 < Module.finrank ℝ (Amb n) := by rwa [finrank_euclideanSpace_fin]
  let target := K.piecewise q' q
  have htarget : f target = f q' :=
    hloc _ _ fun i hi => Finset.piecewise_eq_of_mem _ _ _ hi
  have harc (i : I) :=
    exists_smooth_unit_arc (u := (q i : Amb n)) (v := (target i : Amb n)) (by simp) (by simp)
      (fun _ => JoinPathCalculus.exists_unit_perpendicular hdim (by simp))
  choose γ speed h₀ h₁ hγ using harc
  let p (t : ℝ) (i : I) := γ i t
  let u (t : ℝ) (i : I) := speed i t
  let r (t : ℝ) : Config I n :=
    fun i => ⟨p t i, Metric.mem_sphere.mpr (by rw [dist_zero_right]; exact (hγ i t).1)⟩
  have hr₀ : r 0 = q := funext fun i => Subtype.ext (h₀ i)
  have hr₁ : r 1 = target := funext fun i => Subtype.ext (h₁ i)
  have hsplit (t : ℝ) : (∑ i ∈ K, Pi.single i (u t i)) = u t := by
    funext i
    rw [Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with hi
    · rfl
    · have he : target i = q i := Finset.piecewise_eq_of_notMem _ _ _ hi
      symm
      apply norm_eq_zero.mp
      change ‖speed i t‖ = 0
      rw [(hγ i t).2.2, he, angle_self (spin_ne_zero (q i))]
  let L (t : ℝ) := fderiv ℝ (normalizedExtension f) (p t)
  have hd (t : ℝ) : HasDerivAt (fun s => normalizedExtension f (p s)) (L t (u t)) t := by
    have hchart : p t ∈ ambientChart (Set.univ : Set (Config I n)) :=
      ambientChart_coe _ (r t) (mem_univ _)
    have hf' := (hf.contDiffAt ((isOpen_ambientChart _ isOpen_univ).mem_nhds hchart))
    exact (hf'.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun i => (hγ i t).2.1)
  have hspeed (t : ℝ) (i : I) (hi : i ∈ K) : ‖u t i‖ ≤ 2 * dist (q i) (q' i) := by
    change ‖speed i t‖ ≤ 2 * ‖(q i : Amb n) - (q' i : Amb n)‖
    rw [(hγ i t).2.2, show target i = q' i from Finset.piecewise_eq_of_mem _ _ _ hi]
    exact (angle_le_pi_div_two_mul_chord (by simp) (by simp)).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (norm_nonneg _))
  have hbound (t : ℝ) : ‖L t (u t)‖ ≤ 2 * M * ∑ i ∈ K, dist (q i) (q' i) := by
    rw [← hsplit t, map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    calc
      ‖L t (Pi.single i (u t i))‖ ≤ M * ‖u t i‖ :=
        single_derivative_le (r t) i (hder (r t) i hi) _
      _ ≤ M * (2 * dist (q i) (q' i)) := mul_le_mul_of_nonneg_left (hspeed t i hi) hM
      _ = 2 * M * dist (q i) (q' i) := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hbound t)
  have hext (t : ℝ) : normalizedExtension f (p t) = f (r t) :=
    normalizedExtension_coe f (r t)
  simpa only [hext, hr₀, hr₁, htarget, norm_sub_rev (f q') (f q)] using h

end SigmaModel.TiltRuleLipschitz
