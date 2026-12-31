module

public import SigmaModel.Proofs.Join.Cutoff.Profile
public import SigmaModel.Proofs.Join.Cutoff.WeightedVariation
public import SigmaModel.Proofs.Join.Cutoff.WeightedRadialCost

/-!
JoinLogCutoff, L1 (P2:L4167–4169 replaced), including the outer-arm
endpoint estimate in the referee's repair.
-/

public section

namespace SigmaModel

open Compact JoinCutoff

namespace JoinCutoff

private theorem profile_cost_bound {p a r : ℕ} (ha : 2 ≤ a) (har : a < r)
    (hp : JoinFits p (joinCutoffOuter r)) (o : Site p p) (T : ℝ) (hT : 0 ≤ T) :
    ∑ x ∈ ball o (joinCutoffOuter r),
        joinCutoffCost (fun y => profile a r (joinRadius o y)) x *
          joinTimeWeight (profile a r (joinRadius o x)) T ≤
      12288 * (Real.sqrt T / Real.log ((r : ℝ) / a) +
        T / Real.log ((r : ℝ) / a) ^ 2) := by
  let u := profile a r
  let b := joinCutoffOuter r
  let Λ := Real.log ((r : ℝ) / a)
  let D := 2 / Λ
  let w n := joinTimeWeight (u n) T
  have hΛ : 0 < Λ := log_ratio_pos ha har
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hd (n : ℕ) : ((n : ℝ) + 1) * |u (n + 1) - u n| ≤ D :=
    profile_increment ha har n
  have hd' (n : ℕ) : |u (n + 1) - u n| ≤ D := by
    have h := hd n
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (abs_nonneg (u (n + 1) - u n))]
  have h₀ : u 0 = 0 := profile_inner_zero ha har (by omega)
  have h₁ : u 1 = 0 := profile_inner_zero ha har (by omega)
  have hb : u b = u (b + 1) := by
    have h : r * r ≤ b := by simp [b, joinCutoffOuter]
    rw [show u b = 0 from profile_outer_zero ha har h,
      show u (b + 1) = 0 from profile_outer_zero ha har (by omega)]
  have hv := weighted_variation u b r (by dsimp [b, joinCutoffOuter]; nlinarith)
    (Real.sqrt T) D (Real.sqrt_nonneg T) hD (fun n => (profile_range ha har n).1)
    (fun n hn => profile_mono ha har hn) (fun n hn => profile_antitone ha har hn) hd'
  rw [Real.sq_sqrt hT] at hv
  calc
    _ ≤ 384 * D * ∑ n ∈ Finset.range b, |u (n + 1) - u n| * (w n + w (n + 1)) :=
      weighted_radial_cost o b hp u w D (fun n => (JoinTimeWeight.proof _ T hT).1)
        (h₀.trans h₁.symm) hb hd
    _ ≤ 384 * D * (16 * Real.sqrt T + 8 * D * T) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by
      change 384 * (2 / Λ) * (16 * Real.sqrt T + 8 * (2 / Λ) * T) =
        12288 * (Real.sqrt T / Λ + T / Λ ^ 2)
      simp only [div_eq_mul_inv, ← inv_pow]
      ring

end JoinCutoff

theorem JoinLogCutoff.proof : JoinLogCutoff.Stmt := by
  refine ⟨12288, by norm_num, ?_⟩
  intro a r ha har p hp o
  have hχ : joinCutoff o a r = fun x => profile a r (joinRadius o x) :=
    funext (cutoff_eq_profile ha har o)
  dsimp only
  rw [hχ]
  dsimp only
  refine ⟨fun x => profile_range ha har _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [(mem_ring_iff o x (by omega)).mp hx]
    exact profile_ring ha har
  · intro x hx
    simp only [joinAnnulus, Finset.mem_sdiff, mem_ball_iff] at hx
    by_cases h : joinRadius o x ≤ a
    · exact profile_inner_zero ha har h
    · apply profile_outer_zero ha har
      unfold joinCutoffOuter at hx
      omega
  · intro x hx
    apply radial_cost_zero (c := 0)
    intro n _ hn
    rw [mem_ball_iff] at hx
    unfold joinCutoffOuter at hx
    exact profile_outer_zero ha har (by omega)
  · exact profile_cost_bound ha har hp o

end SigmaModel


