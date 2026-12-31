module

public import SigmaModel.Proofs.Screen.Hole.Score
public import SigmaModel.Proofs.Screen.GridScore.Energy
public import SigmaModel.Proofs.Screen.Hole.Fixing
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Screen.PairScore.VarianceBound

/-! The scalar score estimate and its integrability on a Gibbs fibre
at L6313–L6318. -/

public section

open MeasureTheory
open scoped InnerProductSpace
namespace SigmaModel.MassTestScore

open Bg FormCalc ScreenHoleLabelEnergy ScreenGridScore ScreenPairScore

variable {n t w : ℕ}

/-- The score inverse equals the squared graph projection. -/
theorem score_inverse_eq (β h : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ)
    (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let S := funCls (𝕜 := ℝ) ν fun q => screenBoxScore β X A f (glue X q η)
    ⟪S, (minPair (extGraph ℝ ν (fun _ => h / √β) 0) S).fst⟫_ℝ =
      screenScalarInverse β X η (fun _ => 1) (screenBoxScore β X A f) (fun _ => h) := by
  intro ν S
  rw [← FormCalc.Response.minPair_norm]
  unfold screenScalarInverse
  exact congrArg (fun ν' : Measure (Config X n) =>
    minCost (fun _ : X => h / √β)
      (funCls ν' fun q => screenBoxScore β X A f (glue X q η)))
    (weighted_one β X η).symm

/-- The score bound with constant speed and no interior weight, including β below one. -/
theorem scalar_le_label (hn : 3 ≤ n) {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (X : Finset (Site t w)) (f : Site t w → ℝ)
    (hboundary : ∀ x, (∃ y ∉ X, siteDist x y ≤ 1) → f x = 0)
    (a : Fin n × Fin n) (η : Config (Site t w) n) :
    let ν := condLaw β X η
    let V := screenRotation ν β (fun _ : X => h) Finset.univ (planeGen a.1 a.2)
    screenScalarInverse β X η (fun _ => 1) (screenBoxScore β X (planeGen a.1 a.2) f)
      (fun _ => h) ≤
      ∑ x : X, (h^2 * labelCost (fun _ => h/√β) V x) * dirichletSite X f x := by
  classical
  intro ν V
  obtain ⟨d, hd⟩ := weightedLaw_scoreLaw (by omega : 0 < n) X η
    (fun _ => 1) (fun _ => 0) continuous_const (by simp)
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let K : (X → Amb n) → ℝ := fun _ => d + 0
  have hfield (x : X) (hx : g x ≠ 0) : f x = 0 := by
    by_contra h
    apply hx
    have hp (i : Fin 2) : x.val + step t w i ∈ X := by
      by_contra hn'
      exact h (hboundary x ⟨_, hn', Bg.PathGeometry.dist_step_le (x.val,i)⟩)
    have hm (i : Fin 2) : x.val - step t w i ∈ X := by
      by_contra hn'
      have ht := Bg.PathGeometry.dist_step_le (x.val - step t w i,i)
      simp only [sub_add_cancel] at ht
      exact h (hboundary x ⟨_, hn', (Bg.PathGeometry.dist_comm _ _).trans_le ht⟩)
    simp [g, exteriorField, hp, hm]
  have hdata : IsScoreData β c g K ∅ (fun x => f x) (fun x : X => h) :=
    ⟨hβ, Tools.bondCount_symm _, Tools.bondCount_nonneg _, contDiff_const,
      fun _ _ _ => rfl, fun _ _ _ => rfl, hfield, by simp, fun _ => hh⟩
  have hb := (ScoreBound.proof X n (by omega) β c g K ∅ _ _ hdata _
    (plane_skew a)).2
  let U (m : Measure (Config X n)) :=
    screenRotation m β (fun _ : X => h) Finset.univ (planeGen a.1 a.2)
  have hU (m : Measure (Config X n)) : U m =
      cls m (rotArr (𝕜 := ℝ) (fun _ : X => (h/√β)⁻¹) fun _ => planeGen a.1 a.2) := by
    simp [U, screenRotation, inv_div]
  let F := screenBoxScore β X (planeGen a.1 a.2) f
  let W (m : Measure (Config X n)) := minCost (fun _ : X => h/√β)
    (funCls m fun q => F (glue X q η))
  have hν : ν = scoreLaw β c g K := (weighted_one β X η).symm.trans hd
  change W (screenWeightedLaw β X η (fun _ => 1)) ≤
    ∑ x : X, (h^2 * labelCost (fun _ => h/√β) (U ν) x) * dirichletSite X f x
  rw [show W (screenWeightedLaw β X η (fun _ => 1)) = W (scoreLaw β c g K) from
    congrArg W hd]
  rw [show (∑ x : X, (h^2 * labelCost (fun _ => h/√β) (U ν) x) * dirichletSite X f x) =
    ∑ x : X, (h^2 * labelCost (fun _ => h/√β) (U (scoreLaw β c g K)) x) *
      dirichletSite X f x from congrArg (fun m =>
        ∑ x : X, (h^2 * labelCost (fun _ => h/√β) (U m) x) * dirichletSite X f x) hν]
  unfold W F
  simp_rw [box_score_glue]
  rw [hU]
  exact hb.trans (ScreenHole.score_sum_le X f _ fun x =>
    mul_nonneg (sq_nonneg _) (label_nonneg _ _ x))

end SigmaModel.MassTestScore
