module

public import SigmaModel.Proofs.Mob.Boundary.PlaneEnergy
public import SigmaModel.Proofs.Mob.Boundary.StripMoment
public import SigmaModel.Defs.Mob.Residual

/-!
# Exterior error for the boundary-strip energy

L5586–L5592. A trace over fixed coordinate planes gives one measurable
exterior error for all bounded skew rotations.
-/

public section

namespace SigmaModel.MobBoundary

open MeasureTheory FormCalc CostTraceLow
open scoped ENNReal

noncomputable section

private theorem full_rotation_eq {n R : ℕ} (β : ℝ) (Q : Finset (Site R R))
    (A : Matrix (Fin n) (Fin n) ℝ) (η : Config (Site R R) n) :
    boxCls β Q (rotArr (fun _ => (1 : ℝ)) fun _ => A) η =
      boxCls β Q (rotationOn Q A) η := by
  unfold boxCls
  apply congrArg (cls (condLaw β Q η))
  funext q I
  simp only [boxArr, rotationOn, rotArr, oneArr, (I 0).1.property, ite_eq_left]

theorem strip_exterior_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ C > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 3 ≤ R →
      ∀ (L J j : ℕ), 2 ≤ L → j ≤ J → L ^ J ∣ R →
      ∀ (β r h h₀ t : ℝ), 0 < β → 0 < h₀ → h₀ ≤ h → h ≤ (L : ℝ) ^ j →
        (L : ℝ) ^ j ≤ r → 0 < t →
      ∀ (K : ℝ), 0 ≤ K →
      (∀ a, eLpNorm (traceRatio (n := n) β h₀ a (L ^ j)) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal K) → ∀ a : Site R R,
        let s := L ^ J
        let Q := square a s
        MobExteriorBound (n := n) β Q 2 (C * (K / t) * (r / (s : ℝ))) fun η E =>
          ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A → (∀ i j, |A i j| ≤ 2) →
            (∑ x ∈ stripLabels a s r,
              labelCost (fun _ => h / √β)
                (boxCls β Q (rotArr (fun _ => (1 : ℝ)) fun _ => A) η) x) ≤
              t * (s : ℝ) ^ 2 * E := by
  obtain ⟨C, hC, hmoment⟩ := strip_moment hn
  let N := (planes n).card
  refine ⟨(4 * (N : ℝ) ^ 2 + 1) * C, by positivity, ?_⟩
  classical
  intro R _ hR L J j hL hj hd β r h h₀ t hβ hh₀ hh hhv hvr ht K hK htrace a s Q
  let S := stripLabels a s r
  let μ := torusLaw β R R n
  let G (p : Fin n × Fin n) := rotationEnergy β h Q Q S (planeGen p.1 p.2)
  let d := 4 * (N : ℝ) / (t * (s : ℝ) ^ 2)
  let E := fun η => d * ∑ p ∈ planes n, G p η
  have hs : 0 < (s : ℝ) := by
    exact_mod_cast (show 0 < s from pow_pos (by omega) _)
  have hr : 0 < r := (show 0 < (L : ℝ) ^ j by positivity).trans_le hvr
  have hd₀ : 0 ≤ d := by positivity
  have hG (p : Fin n × Fin n) :=
    rotationEnergy_properties (by omega : 0 < n) β h Q Q S (planeGen p.1 p.2)
  have hE₀ (η : Config (Site R R) n) : 0 ≤ E η :=
    mul_nonneg hd₀ (Finset.sum_nonneg fun p _ => rotationEnergy_nonneg ..)
  refine ⟨E, measurable_const.mul (Finset.measurable_sum _ fun p _ => (hG p).1), ?_, ?_,
    .of_forall fun η => ⟨hE₀ η, ?_⟩⟩
  · intro η η' hη
    unfold E
    exact congrArg (fun x : ℝ => d * x)
      (Finset.sum_congr rfl fun p _ => (hG p).2.2 η η' hη)
  · have hnorm (p : Fin n × Fin n) (hp : p ∈ planes n) :
        eLpNorm (G p) 2 μ ≤ ENNReal.ofReal (C * K * r * (s : ℝ)) := by
      have hplane : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have he := hmoment R hR L J j hL hj hd β r h h₀ hβ hh₀ hh hhv hvr K hK htrace
        (planeGen p.1 p.2) (CostPathLength.plane_skew ..)
        (CostPathLength.plane_norm _ _ hplane).le a
      simpa only [G, S, Q, s, Nat.cast_pow] using he
    have hsum := finite_moment (μ := μ) (p := 2) (by norm_num) (planes n) G
      (fun _ => C * K * r * (s : ℝ)) (fun _ _ => by positivity) hnorm
    have he := scaled_moment hd₀ hsum
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    refine he.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hden : t * (s : ℝ) ^ 2 ≠ 0 := by positivity
    calc
      _ = 4 * (N : ℝ) ^ 2 * C * (K / t) * (r / (s : ℝ)) := by
        unfold d N
        field_simp [ht.ne', hs.ne']
      _ ≤ _ := by
        gcongr
        linarith
  · intro A hA hentry
    rw [full_rotation_eq]
    change rotationEnergy β h Q Q S A η ≤ t * (s : ℝ) ^ 2 * E η
    refine (rotationEnergy_le_plane_sum (by omega) β h Q Q S η A hA hentry).trans_eq ?_
    change (4 * (N : ℝ)) * (∑ p ∈ planes n, G p η) = _
    unfold E d
    field_simp [ht.ne', hs.ne']

end

end SigmaModel.MobBoundary

