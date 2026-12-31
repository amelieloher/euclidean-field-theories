module

public import SigmaModel.Proofs.Mob.Boundary.BallMoment
public import SigmaModel.Proofs.Mob.Boundary.StripGeometry

/-!
# The label energy in the boundary strip

L5586–L5592. A finite cover by tile-radius balls and Minkowski's inequality
turn the local second moment into the strip second moment.
-/

public section

namespace SigmaModel.MobBoundary

open MeasureTheory FormCalc CostTraceLow ScreenBallEnergy
open scoped ENNReal

noncomputable section

variable {n R : ℕ}

/-- Observed labels within eight observation lengths of the four sides. -/
@[expose] def stripLabels (a : Site R R) (s : ℕ) (r : ℝ) : Finset (square a s) :=
  Finset.univ.filter fun x =>
    ((x.val - a).1.val : ℝ) + 1 ≤ 8 * r ∨
    (s : ℝ) - (x.val - a).1.val ≤ 8 * r ∨
    ((x.val - a).2.val : ℝ) + 1 ≤ 8 * r ∨
    (s : ℝ) - (x.val - a).2.val ≤ 8 * r

private theorem energy_cover (β h : ℝ) (Q : Finset (Site R R)) (S : Finset Q)
    (T : Finset (Site R R)) (v : ℕ)
    (hcover : ∀ x ∈ S, ∃ y ∈ T, x.val ∈ screenBall Q y v)
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) :
    rotationEnergy β h Q Q S A η ≤
      ∑ y ∈ T, rotationEnergy β h Q Q
        (Finset.univ.filter fun x : Q => x.val ∈ screenBall Q y v) A η := by
  classical
  let e (x : Q) := labelCost (fun _ => h / √β) (boxCls β Q (rotationOn Q A) η) x
  have he (x : Q) : 0 ≤ e x := labelCost_nonneg SitePairBounds.proof _ _ _
  unfold rotationEnergy restrictedCost
  change (∑ x ∈ S, e x) ≤ ∑ y ∈ T, ∑ x ∈ Finset.univ.filter
    (fun x : Q => x.val ∈ screenBall Q y v), e x
  have hfilter : (∑ x ∈ S, e x) = ∑ x : Q, if x ∈ S then e x else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilter]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := T) (t := Finset.univ)]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    obtain ⟨y, hy, hxy⟩ := hcover x hx
    calc
      e x = (if x.val ∈ screenBall Q y v then e x else 0) := (ite_eq_left hxy).symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun y' => if x.val ∈ screenBall Q y' v then e x else 0)
        (fun _ _ => by split <;> simp [he]) hy
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg fun _ _ => by split <;> simp [he]

/-- The strip moment, at constant speed no greater than a tile side. -/
theorem strip_moment (hn : 3 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (L J j : ℕ), 2 ≤ L → j ≤ J → L ^ J ∣ R →
      ∀ (β r h h₀ : ℝ), 0 < β → 0 < h₀ → h₀ ≤ h → h ≤ (L : ℝ) ^ j →
        (L : ℝ) ^ j ≤ r →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ a, eLpNorm (traceRatio (n := n) β h₀ a (L ^ j)) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal K) →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.transpose = -A → soNormSq A ≤ 1 →
      ∀ a : Site R R,
        eLpNorm (rotationEnergy β h (square a (L ^ J)) (square a (L ^ J))
          (stripLabels a (L ^ J) r) A) 2 (torusLaw β R R n) ≤
          ENNReal.ofReal (C * K * r * (L : ℝ) ^ J) := by
  obtain ⟨C, hC, hb⟩ := ball_moment hn
  refine ⟨36 * C, by positivity, ?_⟩
  classical
  intro R _ hR L J j hL hj hd β r h h₀ hβ hh₀ hh hhv hvr K hK htrace A hA hNA a
  let v := L ^ j
  let s := L ^ J
  let Q := square a s
  let S := stripLabels a s r
  have hv : 0 < v := pow_pos (by omega) _
  have hvR : v ≤ R := Nat.le_of_dvd (NeZero.pos R) ((pow_dvd_pow L hj).trans hd)
  have hgeom := CostTraceStrip.proof R s v 0 hR hv (pow_dvd_pow L hj) hd a
  have hsat : ∀ x ∈ Q, costCellOf a v x ⊆ Q := by
    simpa only [zero_mul, Nat.cast_zero, Prod.mk_zero_zero, add_zero, mul_zero, Nat.sub_zero]
      using hgeom.2.1
  obtain ⟨T, hT, hdis, _⟩ := tiled_anchors hL ((pow_dvd_pow L hj).trans hd) a Q hsat
  have hvr' : (v : ℝ) ≤ r := by simpa [v] using hvr
  have hr : 0 < r := (show 0 < (v : ℝ) by exact_mod_cast hv).trans_le hvr'
  obtain ⟨U, hU, hcover⟩ := strip_cover hR hL hj hd a hr hvr
  let E (y : Site R R) := rotationEnergy β h Q Q
    (Finset.univ.filter fun x : Q => x.val ∈ screenBall Q y v) A
  have hdom (η : Config (Site R R) n) :
      rotationEnergy β h Q Q S A η ≤ ∑ y ∈ U, E y η := by
    apply energy_cover β h Q S U v (fun x hx => ?_) A η
    exact hcover x.val x.property ((Finset.mem_filter.mp hx).2)
  have hnorm (y : Site R R) : eLpNorm (E y) 2 (torusLaw β R R n) ≤
      ENNReal.ofReal (C * K * (v : ℝ) ^ 2) :=
    hb R hR β h h₀ hβ hh₀ hh v hv hvR (by simpa [v] using hhv) Q T hT hdis K hK
      htrace A hA hNA y
  have hsum := finite_moment (μ := torusLaw β R R n) (p := 2) (by norm_num) U E
    (fun _ => C * K * (v : ℝ) ^ 2) (fun _ _ => by positivity) (fun y _ => hnorm y)
  have hG := rotationEnergy_properties (by omega : 0 < n) β h Q Q S A
  refine (eLpNorm_mono_ae hG.1.aestronglyMeasurable (.of_forall fun η => ?_)).trans
    (hsum.trans ?_)
  · rw [Real.norm_of_nonneg (rotationEnergy_nonneg ..)]
    exact (hdom η).trans (le_abs_self _)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    change (U.card : ℝ) * (C * K * (v : ℝ) ^ 2) ≤ 36 * C * K * r * (L : ℝ) ^ J
    calc
      _ = C * K * ((U.card : ℝ) * (v : ℝ) ^ 2) := by ring
      _ ≤ C * K * (36 * r * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by simp only [s, Nat.cast_pow]; ring

end

end SigmaModel.MobBoundary

