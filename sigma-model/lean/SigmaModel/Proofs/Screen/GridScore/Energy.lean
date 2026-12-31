module

public import SigmaModel.Statements.Screen.Grid
public import SigmaModel.Proofs.Screen.HoleLabel.Pieces
public import SigmaModel.Proofs.Screen.HoleLabel.Assembly
public import SigmaModel.Proofs.Screen.SlowEnergy.Closed.ScreenSlowEnergy
public import SigmaModel.Proofs.Screen.SlowEnergy.Closed.ScreenSmallEnergy
public import SigmaModel.Proofs.FormCalc.Score.ScoreBound
public import SigmaModel.Proofs.Tools.SphereBasics.Box
public import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Label energy and score bounds for the grid, L6100–L6109.
The weighted label energy estimates are used with constant weight one.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.ScreenGridScore

open Bg FormCalc ScreenHoleLabelEnergy

variable {n t w : ℕ}

theorem weighted_one (β : ℝ) (X : Finset (Site t w)) (η : Config (Site t w) n) :
    screenWeightedLaw β X η (fun _ => 1) = condLaw β X η := by
  simp [screenWeightedLaw]

theorem unitWeight (β : ℝ) (hβ : 1 ≤ β) (X : Finset (Site t w)) :
    WeightData (n := n) β X ∅ (fun _ => 1) (fun _ => 0) :=
  ⟨contDiff_const, fun _ _ _ => rfl, fun _ _ => rfl, by simp, fun _ => ⟨zero_le_one, hβ⟩⟩

theorem score_continuous (β : ℝ) (X : Finset (Site t w))
    (A : Matrix (Fin n) (Fin n) ℝ) (f : Site t w → ℝ) :
    Continuous (screenBoxScore β X A f) := by
  unfold screenBoxScore rotScore exteriorField ambient
  have h (x : Site t w) : Continuous (fun η : Config (Site t w) n => (η x : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply x)
  have hA (x : Site t w) :
      Continuous (fun η : Config (Site t w) n => Matrix.toEuclideanLin A (η x : Amb n)) :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp (h x)
  have he (x : X) : Continuous (fun η : Config (Site t w) n =>
      ∑ i : Fin 2, ((if x.val + step t w i ∈ X then 0 else (η (x.val + step t w i) : Amb n)) +
        (if x.val - step t w i ∈ X then 0 else (η (x.val - step t w i) : Amb n)))) := by
    apply continuous_finsetSum
    intro i _
    apply Continuous.add <;> split <;> first | exact continuous_const | exact h _
  simp only [Finset.restrict, RCLike.ofReal_real_eq_id, id_eq]
  fun_prop

private theorem field_boundary {X : Finset (Site t w)} (η : Config (Site t w) n)
    (x : X) (h : exteriorField X η x ≠ 0) : x.val ∈ screenInnerBoundary X := by
  refine ⟨x.property, ?_⟩
  by_contra! hn
  apply h
  unfold exteriorField
  simp [fun i => (hn i).1, fun i => (hn i).2]

private theorem score_glue (β : ℝ) (X : Finset (Site t w))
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

private theorem score_sum_bound (X : Finset (Site t w)) (S β : ℝ) (f : Site t w → ℝ)
    (hinc : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ S⁻¹)
    (hS : 0 < S) (ν : Measure (Config X n)) (s : X → ℝ) (U : FormSp ℝ ν 1) :
    (∑ x : X, ∑ y : X, bondCount Subtype.val x y * (f x - f y) ^ 2 *
      (s x ^ 2 * labelCost (fun z => s z / √β) U x +
        s y ^ 2 * labelCost (fun z => s z / √β) U y)) / 4 ≤
    2 * S⁻¹ ^ 2 * screenLabelEnergy β s U Finset.univ := by
  let c := bondCount (Subtype.val : X → Site t w)
  let e := fun x : X => s x ^ 2 * labelCost (fun z => s z / √β) U x
  have he (x : X) : 0 ≤ e x := mul_nonneg (sq_nonneg _) (label_nonneg _ _ _)
  have hterm (x y : X) :
      c x y * (f x - f y) ^ 2 * (e x + e y) ≤ c x y * S⁻¹ ^ 2 * (e x + e y) := by
    by_cases hxy : c x y = 0
    · simp [hxy]
    have hd := bond_dist hxy
    have hinc' : |f x - f y| ≤ S⁻¹ := by
      rcases Nat.eq_zero_or_pos (siteDist x.val y.val) with hz | hz
      · have h := (PathGeometry.dist_zero_iff x.val y.val).mp hz
        simp only [h, sub_self, abs_zero]
        positivity
      · exact hinc x x.property y y.property (by omega)
    have hs := pow_le_pow_left₀ (abs_nonneg _) hinc' 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (Tools.bondCount_nonneg _ _ _)) (add_nonneg (he _) (he _))
  have hsum : ∑ x : X, ∑ y : X, c x y * (e x + e y) ≤ 8 * ∑ x : X, e x := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y : X => c x y * e y)]
    simp_rw [← Finset.sum_mul]
    have hrow (x : X) : ∑ y, c x y ≤ 4 :=
      Tools.bondCount_row_le_four Subtype.val Subtype.val_injective x
    have hcol (x : X) : ∑ y, c y x ≤ 4 :=
      Tools.bondCount_col_le_four Subtype.val Subtype.val_injective x
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun x _ =>
      mul_le_mul_of_nonneg_right (hrow x) (he x)
    have h2 := Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun x _ =>
      mul_le_mul_of_nonneg_right (hcol x) (he x)
    rw [← Finset.mul_sum] at h1 h2
    linarith
  calc
    _ ≤ (∑ x : X, ∑ y : X, c x y * S⁻¹ ^ 2 * (e x + e y)) / 4 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
        Finset.sum_le_sum fun y _ => hterm x y) (by norm_num)
    _ = S⁻¹ ^ 2 * (∑ x : X, ∑ y : X, c x y * (e x + e y)) / 4 := by
      simp_rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := by
      unfold screenLabelEnergy
      change _ ≤ 2 * S⁻¹ ^ 2 * ∑ x : X, e x
      have h := mul_le_mul_of_nonneg_left hsum (sq_nonneg S⁻¹)
      linarith

theorem scalar_le_energy (hn : 3 ≤ n) {β S : ℝ} (hβ : 0 < β) (hS : 0 < S)
    (X : Finset (Site t w)) (f : Site t w → ℝ)
    (hboundary : ∀ x ∈ screenInnerBoundary X, f x = 0)
    (hinc : ∀ x ∈ X, ∀ y ∈ X, siteDist x y = 1 → |f x - f y| ≤ S⁻¹)
    (s : Site t w → ℝ) (hs : ∀ x, 0 < s x) (A : Fin n × Fin n)
    (η : Config (Site t w) n) :
    screenScalarInverse β X η (fun _ => 1) (screenBoxScore β X (planeGen A.1 A.2) f) s ≤
      2 * S⁻¹ ^ 2 * screenLabelEnergy β (fun x : X => s x)
        (screenRotation (screenWeightedLaw β X η (fun _ => 1)) β (fun x : X => s x)
          Finset.univ (planeGen A.1 A.2)) Finset.univ := by
  classical
  let ν := screenWeightedLaw β X η (fun _ => 1)
  obtain ⟨d, hd⟩ := weightedLaw_scoreLaw (by omega : 0 < n) X η
    (fun _ => 1) (fun _ => 0) continuous_const (by simp)
  let c := bondCount (Subtype.val : X → Site t w)
  let g := exteriorField X η
  let K : (X → Amb n) → ℝ := fun u => d + 0
  have hdata : IsScoreData β c g K ∅ (fun x => f x) (fun x : X => s x) :=
    ⟨hβ, Tools.bondCount_symm _, Tools.bondCount_nonneg _, contDiff_const,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun x hx => hboundary x (field_boundary η x hx),
      by simp, fun x => hs x⟩
  have hb := (ScoreBound.proof X n (by omega) β c g K ∅ _ _ hdata _
    (plane_skew A)).2
  let W (m : Measure (Config X n)) := minCost (fun x : X => s x / √β)
    (funCls m fun q => screenBoxScore β X (planeGen A.1 A.2) f (glue X q η))
  have hleft : screenScalarInverse β X η (fun _ => 1)
      (screenBoxScore β X (planeGen A.1 A.2) f) s = W (scoreLaw β c g K) :=
    congrArg W hd
  rw [hleft]
  let U (m : Measure (Config X n)) :=
    screenRotation m β (fun x : X => s x) Finset.univ (planeGen A.1 A.2)
  have hU (m : Measure (Config X n)) : U m =
      cls m (rotArr (𝕜 := ℝ) (fun x : X => (s x / √β)⁻¹) fun _ => planeGen A.1 A.2) := by
    unfold U screenRotation
    simp [inv_div]
  have hr : screenLabelEnergy β (fun x : X => s x) (U ν) Finset.univ =
      screenLabelEnergy β (fun x : X => s x) (U (scoreLaw β c g K)) Finset.univ :=
    congrArg (fun m => screenLabelEnergy β (fun x : X => s x) (U m) Finset.univ) hd
  change W (scoreLaw β c g K) ≤ 2 * S⁻¹ ^ 2 * screenLabelEnergy β _ (U ν) _
  rw [hr]
  unfold W
  simp_rw [score_glue]
  rw [hU]
  exact hb.trans (score_sum_bound X S β f hinc hS _ _ _)

end SigmaModel.ScreenGridScore
