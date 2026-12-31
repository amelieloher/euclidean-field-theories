module

public import SigmaModel.Proofs.Screen.Hole.Geometry
public import SigmaModel.Proofs.Screen.HoleLabel.Pieces
public import SigmaModel.Proofs.FormCalc.Score.ScoreBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The weighted score bound used for ScreenHole, L5869 and L5886. -/

public section

open MeasureTheory

namespace SigmaModel.ScreenHole

open Bg FormCalc ScreenHoleLabelEnergy ScreenPairScore PathGeometry

variable {n t w : ℕ}

private theorem box_score_glue (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (η : Config (Site t w) n) (q : Config X n) :
    screenBoxScore β X A f (glue X q η) =
      rotScore β (bondCount (Subtype.val : X → Site t w)) (exteriorField X η)
        (fun x => f x) A (ambient q) := by
  have he : exteriorField X (glue X q η) = exteriorField X η := by
    funext x
    unfold exteriorField
    apply Finset.sum_congr rfl
    intro i _
    congr 1 <;> split <;> simp [glue, *]
  have hr : X.restrict (glue X q η) = q := by
    funext x
    simp [glue, x.property]
  rw [screenBoxScore, he, hr]

private theorem exterior_zero (X : Finset (Site t w)) (η : Config (Site t w) n)
    (f : Site t w → ℝ)
    (hf : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (x : X) (hx : exteriorField X η x ≠ 0) : f x = 0 := by
  by_contra h
  apply hx
  have hp (i : Fin 2) : x.val + step t w i ∈ X := by
    by_contra hn
    exact h (hf x ⟨_, hn, dist_step_le (x.val,i)⟩)
  have hm (i : Fin 2) : x.val - step t w i ∈ X := by
    by_contra hn
    have ht := dist_step_le (x.val - step t w i,i)
    simp only [sub_add_cancel] at ht
    exact h (hf x ⟨_, hn, (dist_comm _ _).trans_le ht⟩)
  simp [exteriorField, hp, hm]

theorem score_sum_le (X : Finset (Site t w)) (f : Site t w → ℝ)
    (e : X → ℝ) (he : ∀ x, 0 ≤ e x) :
    (∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y)^2 * (e x + e y))/4 ≤
      ∑ x : X, e x * dirichletSite X f x := by
  let c := fun x y : X => bondCount Subtype.val x y * (f x - f y)^2
  have hc (x y : X) : c x y = c y x := by
    dsimp [c]
    rw [Tools.bondCount_symm Subtype.val x y, ← neg_sub (f y) (f x), neg_sq]
  have heq (x : X) : dirichletSite X f x = ∑ y : X, c x y := by
    simp [dirichletSite, x.property, c]
  have hnon : 0 ≤ ∑ x : X, e x * dirichletSite X f x := by
    apply Finset.sum_nonneg
    intro x _
    rw [heq]
    exact mul_nonneg (he x) (Finset.sum_nonneg fun y _ =>
      mul_nonneg (Tools.bondCount_nonneg _ _ _) (sq_nonneg _))
  have hsum : ∑ x : X, ∑ y : X, c x y * (e x + e y) =
      2 * ∑ x : X, e x * dirichletSite X f x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y : X => c x y * e y)]
    simp_rw [hc _ _, ← Finset.sum_mul]
    simp_rw [← heq, mul_comm (dirichletSite X f _) (e _)]
    ring
  change (∑ x : X, ∑ y : X, c x y * (e x + e y))/4 ≤ _
  rw [hsum]
  linarith

/-- The conditional inverse of the score is bounded by a weighted sum of site energies. -/
theorem scalar_le_energy (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (X P : Finset (Site t w)) (W : Config (Site t w) n → ℝ) (K : (X → Amb n) → ℝ)
    (hW : WeightData β X P W K) (f s : Site t w → ℝ)
    (hboundary : ∀ x, (∃ x' ∉ X, siteDist x x' ≤ 1) → f x = 0)
    (hconst : ∀ x ∈ P, ∀ y ∈ P, f x = f y) (hs : ∀ x, 0 < s x)
    (A : Fin n × Fin n) (η : Config (Site t w) n) :
    let V := screenRotation (screenWeightedLaw β X η W) β (fun x : X => s x)
      Finset.univ (planeGen A.1 A.2)
    screenScalarInverse β X η W (screenBoxScore β X (planeGen A.1 A.2) f) s ≤
      ∑ x : X, (s x ^ 2 * labelCost (fun y : X => s y / √β) V x) * dirichletSite X f x := by
  classical
  intro V
  let ν := screenWeightedLaw β X η W
  obtain ⟨d, hd⟩ := weightedLaw_scoreLaw (by omega : 0 < n) X η W K
    hW.potential.continuous (hW.on_glue η)
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let K' := fun u => d + K u
  have hdata₀ := box_score_data hβ X P η s hs K hW.potential hW.local_potential hW.rotation d
  have hdata : IsScoreData β c g K' {x : X | x.val ∈ P} (fun x => f x) (fun x => s x) :=
    ⟨hdata₀.beta_pos, hdata₀.bond_symm, hdata₀.bond_nonneg, hdata₀.weight_smooth,
      hdata₀.weight_local, hdata₀.weight_rot, fun x hx => exterior_zero X η f hboundary x hx,
      fun x hx y hy => hconst x hx y hy, hdata₀.speed_pos⟩
  have hb := (ScoreBound.proof X n (by omega) β c g K' _ _ _ hdata _
    (plane_skew A)).2
  let U (m : Measure (Config X n)) :=
    screenRotation m β (fun x : X => s x) Finset.univ (planeGen A.1 A.2)
  have hU (m : Measure (Config X n)) : U m =
      cls m (rotArr (𝕜 := ℝ) (fun x : X => (s x / √β)⁻¹) fun _ => planeGen A.1 A.2) := by
    simp [U, screenRotation, inv_div]
  let G := screenBoxScore β X (planeGen A.1 A.2) f
  change minCost (fun x : X => s x / √β) (funCls ν fun q => G (glue X q η)) ≤
    ∑ x : X, (s x ^ 2 * labelCost (fun y : X => s y / √β) (U ν) x) * dirichletSite X f x
  have hv : ν = scoreLaw β c g K' := hd
  rw [hv, hU]
  unfold G
  simp_rw [box_score_glue]
  exact hb.trans (score_sum_le X f _ fun x =>
    mul_nonneg (sq_nonneg _) (label_nonneg _ _ _))

end SigmaModel.ScreenHole
