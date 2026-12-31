module

public import SigmaModel.Proofs.Exp.WeightLaw.MeanJets
public import SigmaModel.Defs.Exp.Step

/-! # The fixed-spin contribution to the sampling mean (L1324, L7073–L7085). -/

public section

namespace SigmaModel.WeightLaw

open LiftFlatScore

/-- The first cutoff times the tangent projection of a fixed spin is uniformly smooth
along any bounded jet of a unit parent spin. -/
theorem fixed_chart_jet (r : ℕ) (n : ℕ) (u K J : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
      (x : P) (T : P → Amb n) (q : Sph n), ‖T x‖ = 1 → JetAt r T x J →
      JetAt r (fun z => Bg.descendingCutoff ((K*u)^2) ((2*K*u)^2)
        (‖(q : Amb n)-T z‖^2) • tang (T z) q) x C := by
  let f := Bg.descendingCutoff ((K*u)^2) ((2*K*u)^2)
  have hf : ContDiff ℝ r f := by
    unfold f Bg.descendingCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  obtain ⟨C,hC,hCf⟩ := LiftFlatScore.JetAt.compact (S := Set.Icc (0 : ℝ) 4)
    isCompact_Icc (fun z _ => hf.contDiffAt)
  let B := r.factorial * C * (max 1 ((2:ℝ)^r*(1+J)^2))^r
  let D := 1 + (2:ℝ)^(2*r)*J^2
  refine ⟨(2:ℝ)^r*B*D, by dsimp [B,D]; positivity, ?_⟩
  intro P _ _ x T q hT₀ hT
  have hq : JetAt r (fun _ : P => (q : Amb n)) x 1 := by
    simpa using JetAt.const r (q : Amb n) x
  have hdiff := hq.sub hT
  have hsq : JetAt r (fun z => ‖(q:Amb n)-T z‖^2) x ((2:ℝ)^r*(1+J)^2) := by
    have hh := hdiff.inner hdiff
    simp only [real_inner_self_eq_norm_sq] at hh
    convert hh using 1
    ring
  have hmem : ‖(q:Amb n)-T x‖^2 ∈ Set.Icc (0:ℝ) 4 := by
    refine ⟨sq_nonneg _, ?_⟩
    have h := norm_sub_le (q:Amb n) (T x)
    rw [hT₀] at h
    have hq' : ‖(q:Amb n)‖ = 1 := by simp
    rw [hq'] at h
    nlinarith [norm_nonneg ((q:Amb n)-T x)]
  have hcut : JetAt r (fun z => f (‖(q:Amb n)-T z‖^2)) x B :=
    hsq.comp (hCf _ hmem)
  have htang : JetAt r (fun z => tang (T z) q) x D := by
    simpa only [mul_one,D] using tang_jet hT hq
  exact hcut.smul_fun htang

end SigmaModel.WeightLaw
