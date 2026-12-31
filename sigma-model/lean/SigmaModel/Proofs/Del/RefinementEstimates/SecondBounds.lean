module

public import SigmaModel.Proofs.Del.RefinementEstimates.LocalizedDifferences
public import SigmaModel.Proofs.Del.RefinementEstimates.StripAction
import SigmaModel.Proofs.Del.RefinementEstimates.Kernel
import SigmaModel.Proofs.Del.RefinementEstimates.Patch
import SigmaModel.Proofs.Del.PairedReverse.Tools
import SigmaModel.Proofs.Lift.Chart.Fourier
import SigmaModel.Proofs.Replace.Caccioppoli.Geometry

/-!
# DelRefinementEstimates: second differences on the actual sample
Reflect the larger patch, compare the actual and homogeneous residuals, and sum the
three scalar estimates. P2:L4446–4458 and P2:L4474.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del SigmaModel.Pred
open scoped Matrix

private theorem abs_spin_coord {n : ℕ} (s : Sph n) (j : Fin n) : |(s : Amb n) j| ≤ 1 :=
  (PiLp.norm_apply_le (s : Amb n) j).trans_eq (by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp s.property)

private theorem copy_residual {R : ℕ} [NeZero R] (K : Matrix (Site R R) (Site R R) ℝ)
    {a A E : ℝ} (ha : 0 < a) (hA : 0 ≤ A)
    (hK : ∀ x y, |K x y| ≤ A*Real.exp (-a*siteDist x y))
    (u v : Config (Site R R) 3) (x : Site R R) (j : Fin 3) (m : ℕ)
    (hcopy : ∀ y, siteDist x y ≤ m → u y = v y)
    (hf : |(K *ᵥ fun y => (u y : Amb 3) j) x| ≤ E) :
    |(K *ᵥ fun y => (v y : Amb 3) j) x| ≤
      E+2*A*CompactMargins.expMass (a/2)*Real.exp (-(a/2)*m) := by
  let U := fun y => (u y : Amb 3) j
  let V := fun y => (v y : Amb 3) j
  have hdiff : |(K *ᵥ (V-U)) x| ≤
      A*CompactMargins.expMass (a/2)*(0+2*Real.exp (-(a/2)*m)) := by
    apply local_row_action K _ ha hA (by norm_num) (by norm_num) x m (hK x)
    · intro y
      exact (abs_sub _ _).trans (by linarith [abs_spin_coord (v y) j, abs_spin_coord (u y) j])
    · intro y hy
      simp [U, V, hcopy y hy]
  have h : K *ᵥ V = K *ᵥ U + K *ᵥ (V-U) := by rw [Matrix.mulVec_sub]; abel
  change |(K *ᵥ V) x| ≤ _
  rw [h, Pi.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add hf hdiff).trans_eq ?_)
  ring

private theorem reference_covariant {R : ℕ} [NeZero R] (κ : Lattice → ℝ) (x y z : Site R R) :
    planeFold R (convKer κ) (x+z) (y+z) = planeFold R (convKer κ) x y := by
  simp only [planeFold, LiftChartBounds.fold_conv_displacement]
  exact congrArg (fun d : Site R R =>
    ∑' k : {k : Lattice // (Periods.square R R).proj k = d}, κ k.val)
    (add_sub_add_right_eq_sub y x z)

private theorem second_difference_sum {R : ℕ} [NeZero R] (o : Site R R) (r : ℕ)
    (u : Config (Site R R) 3) {c A : ℝ} (hc : 0 < c)
    (h : ∀ (a : Fin 3) (b : Fin 2),
      c/2*(∑ x ∈ ball o r, ∑ j : Fin 2,
        (((u (x+step R R j+step R R b) : Amb 3) a - (u (x+step R R j) : Amb 3) a) -
          ((u (x+step R R b) : Amb 3) a - (u x : Amb 3) a))^2) ≤ A) :
    secondDifferenceSq o r u ≤ 12*A/c := by
  have he (a : Fin 2) : (latticeStep a : Site R R) = step R R a := by
    fin_cases a <;> rfl
  have hnorm (x : Site R R) (b j : Fin 2) :
      ‖(u (x+latticeStep b+latticeStep j) : Amb 3) - u (x+latticeStep b) -
        u (x+latticeStep j) + u x‖^2 =
        ∑ a : Fin 3,
          (((u (x+step R R j+step R R b) : Amb 3) a - (u (x+step R R j) : Amb 3) a) -
            ((u (x+step R R b) : Amb 3) a - (u x : Amb 3) a))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro a _
    simp only [he, PiLp.add_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [show x+step R R b+step R R j = x+step R R j+step R R b by abel]
    ring
  have hreorder (f : Site R R → Fin 2 → Fin 2 → Fin 3 → ℝ) :
      (∑ x ∈ ball o r, ∑ b, ∑ j, ∑ a, f x b j a) =
        ∑ a, ∑ b, ∑ x ∈ ball o r, ∑ j, f x b j a := by
    rw [Finset.sum_comm (s := ball o r)]
    simp_rw [Finset.sum_comm (s := ball o r)]
    have h : (∑ b, ∑ j, ∑ a, ∑ x ∈ ball o r, f x b j a) =
        ∑ b, ∑ a, ∑ j, ∑ x ∈ ball o r, f x b j a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h, Finset.sum_comm (s := (Finset.univ : Finset (Fin 2)))]
  unfold secondDifferenceSq
  simp_rw [hnorm, hreorder]
  rw [le_div_iff₀ hc]
  have hs := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset (Fin 3))) =>
    Finset.sum_le_sum fun b (_ : b ∈ (Finset.univ : Finset (Fin 2))) => h a b
  simp only [Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  linarith only [hs]

/-- At a buffered square, the actual spin field inherits the scalar second-difference
estimate. The hypotheses give the local quantities directly in lattice units. -/
theorem actual_second_difference {R : ℕ} [NeZero R] {a a' A c d E B₀ : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hA : 0 ≤ A) (hc : 0 < c) (hd : 0 ≤ d)
    (K : Matrix (Site R R) (Site R R) ℝ) (κ : Lattice → ℝ)
    (o : Site R R) (r m : ℕ) (u : Config (Site R R) 3) :
    let l := 2*(r+2)+1
    let J := planeFold R (convKer κ)
    let E' := E+2*A*CompactMargins.expMass (a/2)*Real.exp (-(a/2)*m)
    (4*(l+m)+1 ≤ R) →
    (∀ x y, |K x y| ≤ A*Real.exp (-a*siteDist x y)) →
    (∀ x y, |J x y| ≤ A*Real.exp (-a*siteDist x y)) →
    (∀ x, ∑ y, K x y = 0) → (∀ x, ∑ y, J x y = 0) →
    J.transpose = J → (∀ f, c*dirichlet f ≤ quadratic J f) →
    (∀ e : Bond R, e.1 ∈ ball o (l+m) → chord u e ≤ d) →
    (∀ x ∈ ball o l, ∀ j : Fin 3, |(K *ᵥ fun y => (u y : Amb 3) j) x| ≤ E) →
    (∑ x ∈ ball o l, (⨆ y, Real.exp (2*a'*siteDist x y)*|K x y-J x y|^2) ≤ B₀) →
    secondDifferenceSq o r u ≤ 12/c*
      ((1/(2*c)+1/2)*(2*(ball o l).card*E'^2+
        2*d^2*(CompactMargins.expMass a'+GridStrip.moment a')^2*B₀) +
      324*d^2*(A*GridStrip.moment a+1/2)) := by
  dsimp only
  let l := 2*(r+2)+1
  let J := planeFold R (convKer κ)
  let E' := E+2*A*CompactMargins.expMass (a/2)*Real.exp (-(a/2)*m)
  intro hR hKdec hJdec hK0 hJ0 hJs hco hu hK hSparse
  obtain ⟨v, hcopy, hv⟩ := exists_chord_extension hR o u hd hu
  have heq : secondDifferenceSq o r u = secondDifferenceSq o r v := by
    unfold secondDifferenceSq
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => ?_
    have he (a : Fin 2) : (latticeStep a : Site R R) = step R R a := by
      fin_cases a <;> rfl
    have h0 := (CompactTransfer.ball_iff o x _).mp hx
    have h1 := ReplaceCaccioppoli.maxDist_step o x b
    have h2 := ReplaceCaccioppoli.maxDist_step o x j
    have h3 := ReplaceCaccioppoli.maxDist_step o (x+step R R b) j
    simp only [he]
    rw [hcopy _ ((CompactTransfer.ball_iff o _ _).mpr (by omega)),
      hcopy _ ((CompactTransfer.ball_iff o _ _).mpr (by omega)),
      hcopy _ ((CompactTransfer.ball_iff o _ _).mpr (by omega)),
      hcopy _ ((CompactTransfer.ball_iff o _ _).mpr (by omega))]
  rw [heq]
  have hKv (x : Site R R) (hx : x ∈ ball o l) (a : Fin 3) :
      |(K *ᵥ fun y => (v y : Amb 3) a) x| ≤ E' := by
    refine copy_residual K ha hA hKdec u v x a m ?_ (hK x hx a)
    intro y hy
    apply (hcopy y ?_).symm
    apply DelPairedReverse.nbhd_ball subset_rfl
    simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hx, (Bg.PathGeometry.dist_comm _ _).trans_le hy⟩
  have hs (a : Fin 3) : ∑ x ∈ ball o l, ((J *ᵥ fun y => (v y : Amb 3) a) x)^2 ≤
      2*(ball o l).card*E'^2+2*d^2*(CompactMargins.expMass a'+GridStrip.moment a')^2*B₀ := by
    refine strip_residual_bound ha' hd K J hK0 hJ0 _ ?_ o l (fun x hx => hKv x hx a) hSparse
    intro x y
    rw [← PiLp.sub_apply]
    exact (PiLp.norm_apply_le _ a).trans ((norm_sub_rev _ _).trans_le
      ((CompactMargins.chord_path v hv x y).trans_eq (mul_comm _ _)))
  have h := second_difference_sum o r v hc (fun a b => by
    have hch (x : Site R R) (b : Fin 2) :
        |(v (x+step R R b) : Amb 3) a-(v x : Amb 3) a| ≤ d := by
      rw [← PiLp.sub_apply]
      exact (PiLp.norm_apply_le _ a).trans ((norm_sub_rev _ _).trans_le (hv (x,b)))
    have hh := localized_second_difference ha hA hc hd J hJs (reference_covariant κ)
      hco hJdec (fun x => (v x : Amb 3) a) hch o r b
    apply hh.trans
    exact add_le_add (mul_le_mul_of_nonneg_left (hs a) (by positivity)) le_rfl)
  convert h using 1
  ring

end SigmaModel.DelRefinementEstimates

