module

public import SigmaModel.Statements.Mass.Angles
public import SigmaModel.Proofs.Mass.Pairing.GraphResidual
public import SigmaModel.Proofs.Bg.Forms.Hodge.Scalar
public import SigmaModel.Proofs.Bg.Forms.Penalty.ConstantSpeed
public import SigmaModel.Proofs.FormCalc.Score.ComplexPair
public import SigmaModel.Proofs.FormCalc.Response.Graph
public import SigmaModel.Proofs.Bg.Forms.Laws.LawInstances
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! MassAnglePairingLower, L6373–L6377. The norm of the graph residual is
bounded below by the real trial at the constant speed of the resolvent. -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENat

namespace SigmaModel

open FormCalc Bg

namespace MassPairingProof

variable {ι : Type} [Fintype ι] {n : ℕ}
variable {μ : Measure (Config ι n)} [IsFiniteMeasure μ]

private theorem trial_residual (F : Config ι n → ℝ) (η scale z : ℝ)
    (hη : 0 < η) (_hs : 0 ≤ scale) (hz : 0 < z) (hscale : z * scale ^ 2 ≤ 1)
    (ht : MassRealTrial μ F η scale) :
    η ^ 2 / 2 ≤ ‖funCls μ F‖ ^ 2 -
      ‖minPair (extGraph ℝ μ (fun _ => (√z)⁻¹) 0) (funCls μ F)‖ ^ 2 := by
  let f := funCls μ F
  let G := extGraph ℝ μ (fun _ => (√z)⁻¹) 0
  let m := minPair G f
  have hroot := Real.sqrt_pos.2 hz
  have hm : WithLp.toLp 2 (m.fst, m.snd) ∈ G := Response.minPair_mem G f
  let D := √z • m.snd
  have hD : WithLp.toLp 2 (m.fst, D) ∈ extGraph ℝ μ (fun _ => 1) 0 := by
    apply (Penalty.constSpeed_mem_iff (√z)⁻¹ (inv_ne_zero hroot.ne') _ _).2
    change WithLp.toLp 2 (m.fst, (√z)⁻¹ • (√z • m.snd)) ∈ G
    rwa [smul_smul, inv_mul_cancel₀ hroot.ne', one_smul]
  have htrial := ht ⟨_, hD⟩
  change η ≤ ‖f - m.fst‖ + scale * ‖D‖ at htrial
  have hsroot : scale * √z ≤ 1 := by
    have hsq : (scale * √z) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt hz.le, mul_comm]
      exact hscale
    nlinarith [mul_nonneg _hs hroot.le]
  have hterm : scale * ‖D‖ ≤ ‖m.snd‖ := by
    rw [show ‖D‖ = √z * ‖m.snd‖ by simp [D, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hroot.le], ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hsroot (norm_nonneg _)).trans_eq (one_mul _)
  have hle := htrial.trans (add_le_add_right hterm _)
  have hsq : η ^ 2 ≤ (‖f - m.fst‖ + ‖m.snd‖) ^ 2 :=
    pow_le_pow_left₀ hη.le hle 2
  rw [← graph_residual_sq G f]
  change η ^ 2 / 2 ≤ ‖f - m.fst‖ ^ 2 + ‖m.snd‖ ^ 2
  nlinarith [sq_nonneg (‖f - m.fst‖ - ‖m.snd‖)]

private theorem complex_residual (hcomplex : FormComplexify.Stmt)
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (w : ι → ℝ) :
    let f := funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
    let r := funCls (𝕜 := ℝ) μ (F ∘ ambient)
    ‖f‖ ^ 2 - ‖minPair (extGraph ℂ μ w 0) f‖ ^ 2 =
      ‖r‖ ^ 2 - ‖minPair (extGraph ℝ μ w 0) r‖ ^ 2 := by
  intro f r
  have hFc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => (F u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hF
  have hr := FiniteGap.funCls_isClass (μ := μ) hF
  have hf := FiniteGap.funCls_isClass (μ := μ) hFc
  have hcast : ∀ᵐ q ∂μ, ∀ I : Idx ι n 0, f.val q I =
      (r.val q I : ℂ) + Complex.I * ((0 : FormSp ℝ μ 0).val q I : ℂ) := by
    filter_upwards [hr, hf, Lp.coeFn_zero (Arr ℝ ι n 0) 2 μ] with q hq hqc hz I
    change r.val q = arr (funArr (F (ambient q))) at hq
    change f.val q = arr (funArr (F (ambient q) : ℂ)) at hqc
    rw [hq, hqc]
    change _ = _ + Complex.I * (((0 : Lp (Arr ℝ ι n 0) 2 μ) q I : ℝ) : ℂ)
    rw [hz]
    simp [arr, funArr]
  obtain ⟨C, _, hC, hnorm, _⟩ := hcomplex ι n 0 μ
  have he : C 0 (r, 0) = f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [hC 0 (r, 0), hcast] with q hq hq'
    exact PiLp.ext fun I => (hq I).trans (hq' I).symm
  have hn : ‖f‖ ^ 2 = ‖r‖ ^ 2 := by
    rw [← he, hnorm]
    simp
  have hp := minPair_complex_sq hcomplex w f r 0 hcast
  have hz : minPair (extGraph ℝ μ w 0) 0 = 0 := by
    change (extGraph ℝ μ w 0).starProjection 0 = 0
    exact map_zero _
  rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hp
  rw [hn, hp]

private theorem positive_pairing_lower (hcomplex : FormComplexify.Stmt)
    (F : (ι → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) (η scale z : ℝ)
    (hη : 0 < η) (hs : 0 ≤ scale) (hz : 0 < z) (hscale : z * scale ^ 2 ≤ 1)
    (ht : MassRealTrial μ (F ∘ ambient) η scale) :
    let f := funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
    η ^ 2 / 2 ≤ (massPairing μ z f f).re := by
  intro f
  let G := extGraph ℂ μ (fun _ => (√z)⁻¹) 0
  have hnorm := Response.minPair_norm G f
  have hp : (massPairing μ z f f).re = ‖f‖ ^ 2 - ‖minPair G f‖ ^ 2 := by
    rw [massPairing, ite_eq_left hz, inner_sub_right, ← hnorm, inner_self_eq_norm_sq_to_K]
    change (((‖f‖ : ℝ) : ℂ) ^ 2 - ((‖minPair G f‖ ^ 2 : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_pow, ← Complex.ofReal_sub]
    exact Complex.ofReal_re _
  rw [hp, complex_residual hcomplex F hF]
  exact trial_residual _ _ _ _ hη hs hz hscale ht

private theorem pairing_tendsto_zero (hpair : FormCalc.MassPairing.Stmt)
    {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (β : ℝ)
    (F : (Site R R → Amb n) → ℝ) (hF : ContDiff ℝ (↑(⊤ : ℕ∞)) F) :
    let μ := torusLaw β R R n
    let f := funCls (𝕜 := ℂ) μ (fun q => (F (ambient q) : ℂ))
    Tendsto (fun z => massPairing μ z f f) (𝓝[>] 0) (𝓝 (massPairing μ 0 f f)) := by
  intro μ f
  obtain ⟨c, hc⟩ := (LawInstances.proof n R R (by omega) β).2
  let U : (Site R R → Amb n) → ℝ :=
    fun u => pairPotential β (bondCount (id : Site R R → Site R R)) (fun _ => 0) u + c
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U := by
    unfold U pairPotential
    simp only [inner_zero_left, Finset.sum_const_zero, add_zero]
    apply ContDiff.add _ contDiff_const
    apply ContDiff.neg
    apply ContDiff.mul contDiff_const
    apply ContDiff.div_const
    apply ContDiff.sum
    intro x _
    apply ContDiff.sum
    intro y _
    exact contDiff_const.mul
      (ContDiff.inner ℝ (contDiff_apply ℝ (Amb n) x) (contDiff_apply ℝ (Amb n) y))
  have hμ : μ = expLaw U := hc
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  rw [hμ] at hprob
  let ν := expLaw U
  let Fc : (Site R R → Amb n) → ℂ := fun u => F u
  have hFc : ContDiff ℝ (↑(⊤ : ℕ∞)) Fc := Complex.ofRealCLM.contDiff.comp hF
  let A := FiniteGap.scalarTest Fc hFc
  let g := funCls ν (Fc ∘ ambient)
  let D := cls ν (A.ext (fun _ => 1))
  have hG : WithLp.toLp 2 (g, D) ∈ extGraph ℂ ν (fun _ => 1) 0 := by
    have h := ((SmoothFormClass.proof ℂ (Site R R) n 0 A (fun _ => 1)).2.2 ν).2.2
    simpa only [g, D, A, FiniteGap.scalarTest_val, funCls, Function.comp_apply] using h
  have ht := (hpair (Site R R) n (by omega) U hU hprob g g D D hG hG).2.2.1
  dsimp [f, μ]
  rw [hc]
  exact ht

end MassPairingProof

theorem MassAnglePairingLower.proof_of (hcomplex : Bg.FormComplexify.Stmt) :
    MassAnglePairingLower.Stmt := by
  intro hpair n hn β R _ _ _ F hF η scale hη hs μ f ht z hz hscale
  let : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  rcases hz.eq_or_lt with rfl | hz
  · have hlim := MassPairingProof.pairing_tendsto_zero hpair hn β F hF
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
    have hsmall : ∀ᶠ x : ℝ in 𝓝[>] 0, x * scale ^ 2 < 1 := by
      have hc : ContinuousAt (fun x : ℝ => x * scale ^ 2) 0 :=
        continuousAt_id.mul continuousAt_const
      apply eventually_nhdsWithin_of_eventually_nhds
      exact hc.tendsto.eventually (eventually_lt_nhds (by simp))
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hsmall]
      with x hx hxs
    exact MassPairingProof.positive_pairing_lower hcomplex F hF η scale x hη hs hx hxs.le ht
  · exact MassPairingProof.positive_pairing_lower hcomplex F hF η scale z hη hs hz hscale ht

end SigmaModel


