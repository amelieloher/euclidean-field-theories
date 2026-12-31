module

public import SigmaModel.Proofs.Del.RefinementEstimates.CurvatureScale
public import SigmaModel.Proofs.Del.RefinementEstimates.PhysicalMesh

/-!
# DelRefinementEstimates: curvature on a physical square
Apply the localized curvature estimate at the scale of P2:L4450–4459.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del SigmaModel.Pred
open scoped Matrix

/-- The curvature coefficient depends on the radius in physical units. -/
@[expose] noncomputable def physicalCurvature (a a' A c τ M S d : ℝ) : ℝ :=
  curvatureConstant c (CompactMargins.expMass a'+GridStrip.moment a')
    (A*GridStrip.moment a+1/2) τ M S (4*d+11)

/-- The exponential second moment coefficient is nonnegative. -/
theorem strip_moment_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ GridStrip.moment a :=
  (Finset.sum_nonneg (fun _ _ => by positivity)).trans
    (GridStrip.sum_sq_exp_dist ha (0 : Site 1 1))

private theorem physical_counts {R : ℕ} (o : Site R R) {r : ℕ} {h d : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hr : (r : ℝ)*h ≤ d) :
    let l := 2*(r+2)+1
    (l : ℝ) ≤ (4*d+11)/h ∧ ((ball o l).card : ℝ) ≤ ((4*d+11)/h)^2 := by
  dsimp only
  let l := 2*(r+2)+1
  have hd := (by positivity : 0 ≤ (r : ℝ)*h).trans hr
  have hl : ((2*l+1 : ℕ) : ℝ) ≤ (4*d+11)/h := by
    apply (le_div_iff₀ hh).2
    push_cast
    dsimp [l]
    push_cast
    nlinarith only [hr, hh₁]
  have hcard : ((ball o l).card : ℝ) ≤ ((2*l+1 : ℕ) : ℝ)^2 := by
    have hn : (ball o l).card ≤ (2*l+1)^2 := by
      unfold ball square
      exact Finset.card_image_le.trans (by simp [Finset.card_product, pow_two])
    exact_mod_cast hn
  exact ⟨(Nat.cast_le.mpr (by omega : l ≤ 2*l+1)).trans hl,
    hcard.trans (pow_le_pow_left₀ (by positivity) hl 2)⟩

/-- Curvature of an actual sample at spacing h, in any square of bounded physical radius. -/
theorem physical_second_difference {R : ℕ} [NeZero R] {a a' A c τ M S h d : ℝ}
    (ha : 0 < a) (ha' : 0 < a') (hA : 0 ≤ A) (hc : 0 < c) (hτ : 0 ≤ τ)
    (hM : 0 ≤ M) (hS : 0 ≤ S) (hh : 0 < h) (hh₁ : h ≤ 1)
    (K : Matrix (Site R R) (Site R R) ℝ) (κ : Lattice → ℝ)
    (o : Site R R) (r m : ℕ) (u : Config (Site R R) 3)
    (hr : (r : ℝ)*h ≤ d) :
    let l := 2*(r+2)+1
    let J := planeFold R (convKer κ)
    (4*(l+m)+1 ≤ R) →
    (∀ x y, |K x y| ≤ A*Real.exp (-a*siteDist x y)) →
    (∀ x y, |J x y| ≤ A*Real.exp (-a*siteDist x y)) →
    (∀ x, ∑ y, K x y = 0) → (∀ x, ∑ y, J x y = 0) →
    J.transpose = J → (∀ f, c*dirichlet f ≤ quadratic J f) →
    (∀ e : Bond R, e.1 ∈ ball o (l+m) → chord u e ≤ τ*h^(9/10 : ℝ)) →
    (∀ x ∈ ball o l, ∀ j : Fin 3, |(K *ᵥ fun y => (u y : Amb 3) j) x| ≤
      M*h^(9/5 : ℝ)) →
    (∑ x ∈ ball o l, (⨆ y, Real.exp (2*a'*siteDist x y)*|K x y-J x y|^2) ≤ S*l) →
    2*A*CompactMargins.expMass (a/2)*Real.exp (-(a/2)*m) ≤ h^(9/5 : ℝ) →
    secondDifferenceSq o r u ≤ physicalCurvature a a' A c τ M S d*h^(4/5 : ℝ) := by
  dsimp only
  intro hR hK hJ hk hj hsym hquad hch hres hsparse htail
  have h := actual_second_difference ha ha' hA hc (by positivity)
    K κ o r m u hR hK hJ hk hj hsym hquad hch hres hsparse
  obtain ⟨hl, hcard⟩ := physical_counts o hh hh₁ hr
  have hm := strip_moment_nonneg ha
  have hmass : 0 ≤ CompactMargins.expMass (a/2) :=
    (Finset.sum_nonneg (fun _ _ => Real.exp_nonneg _)).trans
      (CompactMargins.site_exp_sum (half_pos ha) (0 : Site 1 1))
  refine h.trans (curvature_scale hh hh₁ hc (by positivity) hM hcard (by positivity) ?_ ?_)
  · rw [add_mul, one_mul]
    linarith only [htail]
  · exact mul_le_mul_of_nonneg_left hl hS

theorem physicalCurvature_nonneg {a a' A c τ M S d : ℝ} (ha : 0 < a)
    (hA : 0 ≤ A) (hc : 0 < c) (hS : 0 ≤ S) (hd : 0 ≤ d) :
    0 ≤ physicalCurvature a a' A c τ M S d := by
  have hm := strip_moment_nonneg ha
  unfold physicalCurvature curvatureConstant
  positivity

end SigmaModel.DelRefinementEstimates
