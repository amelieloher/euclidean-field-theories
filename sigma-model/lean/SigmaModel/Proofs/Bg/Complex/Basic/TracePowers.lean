module

public import SigmaModel.Statements.Bg.Complex.TracePowers

/-! Continuation and norm bound for the shifted trace (L7163–L7185). -/

public section

open scoped BigOperators

namespace SigmaModel.Bg

theorem TracePowers.proof : TracePowers.Stmt := by
  intro ι b ev phase hb hev hs hphase
  have hpow : ∀ t ≥ b, Summable (fun i => (ev i) ^ t) := fun t ht =>
    hs.of_nonneg_of_le (fun i => Real.rpow_nonneg (hev i).1 _)
      (fun i => Real.rpow_le_rpow_of_exponent_ge' (hev i).1 (hev i).2 hb.le ht)
  have hterm (z : ℂ) (hz : b ≤ z.re) (i : ι) :
      ‖(ev i : ℂ) ^ z * phase i‖ ≤ (ev i) ^ z.re := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_nonneg (hev i).1 (hb.trans_le hz).ne']
    exact mul_le_of_le_one_right (Real.rpow_nonneg (hev i).1 _) (hphase i)
  refine ⟨?_, fun z hz => ⟨hpow _ hz,
    (hpow _ hz).of_nonneg_of_le (fun _ => norm_nonneg _) (hterm z hz),
    tsum_of_norm_bounded (hpow _ hz).hasSum (hterm z hz)⟩⟩
  refine Complex.differentiableOn_tsum_of_summable_norm hs ?_
    (isOpen_lt continuous_const Complex.continuous_re) ?_
  · intro i
    by_cases he : ev i = 0
    · refine DifferentiableOn.congr (differentiableOn_const (c := (0 : ℂ))) ?_
      intro z hz
      have hre : b < z.re := hz
      have hz' : z ≠ 0 := fun h => by simp [h, hb.not_gt] at hre
      simp [he, Complex.zero_cpow hz']
    · have hn : (ev i : ℂ) ≠ 0 := by exact_mod_cast he
      intro z _
      exact ((differentiableAt_id.const_cpow (Or.inl hn)).mul_const _).differentiableWithinAt
  · intro i z hz
    exact (hterm z hz.le i).trans
      (Real.rpow_le_rpow_of_exponent_ge' (hev i).1 (hev i).2 hb.le hz.le)

end SigmaModel.Bg
