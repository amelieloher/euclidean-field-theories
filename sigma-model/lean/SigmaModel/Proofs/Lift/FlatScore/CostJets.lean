module

public import SigmaModel.Proofs.Lift.FlatScore.JetBounds
public import SigmaModel.Proofs.Lift.FlatScore.CostIdentity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Uniform jets of the normalized observation defect

The three scalar arguments in L3892–L3898 are the noise scale, the averaged
radial defect and the squared length of the averaged tangent.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace SigmaModel.LiftFlatScore

noncomputable section

def radialMean (u : ℝ × ℝ × ℝ) : ℝ := 1 + u.1 ^ 2 * u.2.1

def meanNorm (u : ℝ × ℝ × ℝ) : ℝ := Real.sqrt ((radialMean u) ^ 2 + u.1 ^ 2 * u.2.2)

def costRemainder (u : ℝ × ℝ × ℝ) : ℝ :=
  let a := radialMean u
  let N := meanNorm u
  let J := 2 * u.2.1 + u.1 ^ 2 * u.2.1 ^ 2 + u.2.2
  show ℝ from -(u.2.2 * (J + J / (N + 1) + N * u.2.1)) / (2 * N * (N + a))

theorem cost_defect_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v z : E) (t h : ℝ) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (ha : 0 < 1 + t ^ 2 * h) :
    let m := (1 + t ^ 2 * h) • v + t • z
    1 - inner ℝ v (‖m‖⁻¹ • m) - t ^ 2 * ‖z‖ ^ 2 / 2 =
      t ^ 4 * costRemainder (t, h, ‖z‖ ^ 2) := by
  intro m
  have hn : ‖m‖ = meanNorm (t, h, ‖z‖ ^ 2) := by
    unfold meanNorm
    rw [← Real.sqrt_sq (norm_nonneg m)]
    congr 1
    simp [m, radialMean, norm_add_sq_real, norm_smul, mul_pow, hv, hz, real_inner_smul_left,
      real_inner_smul_right, Real.norm_eq_abs, sq_abs]
  calc
    _ = -(t ^ 4) * ‖z‖ ^ 2 * (2 * h + t ^ 2 * h ^ 2 + ‖z‖ ^ 2 +
        (2 * h + t ^ 2 * h ^ 2 + ‖z‖ ^ 2) / (‖m‖ + 1) + ‖m‖ * h) /
        (2 * ‖m‖ * (‖m‖ + (1 + t ^ 2 * h))) := cost_defect v z t h hv hz ha
    _ = _ := by rw [hn]; simp only [costRemainder, radialMean]; ring

theorem normalized_cost_jets (r : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : E} {t : ℝ} (h z₂ : E → ℝ), |t| ≤ 1 →
      JetAt r h p A → JetAt r z₂ p A →
      0 ≤ z₂ p → 1 / 2 ≤ 1 + t ^ 2 * h p →
      JetAt r (fun q => costRemainder (t, h q, z₂ q)) p C := by
  let S := (Icc (-1 : ℝ) 1 ×ˢ (Icc (-A) A ×ˢ Icc 0 A)) ∩
    {u : ℝ × ℝ × ℝ | 1 / 2 ≤ radialMean u}
  have ha : ContDiff ℝ r radialMean := by unfold radialMean; fun_prop
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const ha.continuous)
  have hs (u : ℝ × ℝ × ℝ) (hu : u ∈ S) : ContDiffAt ℝ r costRemainder u := by
    have hrad : 1 / 2 ≤ radialMean u := hu.2
    have hnon : 0 ≤ u.2.2 := hu.1.2.2.1
    have hpos : 0 < radialMean u ^ 2 + u.1 ^ 2 * u.2.2 := by nlinarith
    have hN : ContDiffAt ℝ r meanNorm u :=
      ((ha.contDiffAt.pow 2).add ((contDiffAt_fst.pow 2).mul contDiffAt_snd.snd)).sqrt hpos.ne'
    have hNpos : 0 < meanNorm u := Real.sqrt_pos.2 hpos
    let J := fun q : ℝ × ℝ × ℝ => 2 * q.2.1 + q.1 ^ 2 * q.2.1 ^ 2 + q.2.2
    have hJ : ContDiffAt ℝ r J u := by unfold J; fun_prop
    have hD : ContDiffAt ℝ r (fun q => J q / (meanNorm q + 1)) u :=
      hJ.div (hN.add contDiffAt_const) (by positivity)
    have hden : 2 * meanNorm u * (meanNorm u + radialMean u) ≠ 0 := by
      have : 0 < radialMean u := by linarith
      positivity
    have hf : ContDiffAt ℝ r (fun q : ℝ × ℝ × ℝ => -(q.2.2 *
        (J q + J q / (meanNorm q + 1) + meanNorm q * q.2.1))) u :=
      (contDiffAt_snd.snd.mul ((hJ.add hD).add (hN.mul contDiffAt_snd.fst))).neg
    exact hf.div ((contDiffAt_const.mul hN).mul (hN.add ha.contDiffAt)) hden
  obtain ⟨B, hB, h⟩ := JetAt.compact hS hs
  refine ⟨r.factorial * B * A ^ r, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos r) hB)
    (one_le_pow₀ hA), ?_⟩
  intro E _ _ p t j z₂ ht hj hz hz₀ hrad
  have hin : (t, j p, z₂ p) ∈ S := by
    have hj' := hj.norm_le 0 (Nat.zero_le _)
    have hz' := hz.norm_le 0 (Nat.zero_le _)
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at hj' hz' ht
    exact ⟨⟨ht, hj', hz₀, hz'.2⟩, hrad⟩
  have hc : JetAt r (fun _ : E => t) p A :=
    (JetAt.const r t p).mono ((Real.norm_eq_abs t ▸ ht).trans hA)
  have hp : JetAt r (fun q => (t, j q, z₂ q)) p A := by
    simpa only [max_self] using hc.pair (hj.pair hz)
  simpa only [max_eq_right hA, Function.comp_def] using hp.comp (h _ hin)

end

end SigmaModel.LiftFlatScore
