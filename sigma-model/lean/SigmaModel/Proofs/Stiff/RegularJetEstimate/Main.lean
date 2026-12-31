module

public import SigmaModel.Statements.Stiff.GaussianParts
public import SigmaModel.Statements.Stiff.RegularAssembly
import SigmaModel.Proofs.Stiff.RegularJetEstimate.Decay
import SigmaModel.Proofs.Stiff.RegularJetEstimate.Identity
import SigmaModel.Proofs.Stiff.RegularJetEstimate.PerData
import SigmaModel.Proofs.Stiff.GaussianFreeEnergy.Main
import SigmaModel.Proofs.Stiff.RegularMapDecay.Proof
import SigmaModel.Proofs.Stiff.RegularOutput.Proof
import SigmaModel.Proofs.Stiff.RegularFamily.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# `RegularJetEstimate`

P2:L2596–2601 with the proof L2735–2737. The Gaussian free energy of the scaled potential gives
the power `b^(-(8-m)/2)` at the pole, the regular free energy and the pole chart carry it to the
output, and the decay of each term is interpolated against it with the weight `1/24`.

The Gaussian identity of P2:L2709–2713 is proved in `Identity.lean`, for grids of side at
least ten. `proof_of` takes four statements as hypotheses; they are proved, and
`Closed/RegularJetEstimate.lean` gives `RegularJetEstimate.proof` without them.
-/

public section

open MeasureTheory Filter SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix ENNReal NNReal Topology

namespace SigmaModel

open RegularJetEstimate

/-- The decay estimate for the jets of the regular output. P2:L2596–2601. -/
theorem RegularJetEstimate.proof_of (hF : RegularFreeEnergy.Stmt)
    (hT : RegularScaledTaylor.Stmt) (hD : RegularDerivatives.Stmt)
    (hI : ConditionalInverse.Stmt) : RegularJetEstimate.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨ρA, hρA, hDec⟩ :=
    free_energy_decay hD hI RegularFamily.proof d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨ρM, hρM, hMap⟩ := RegularMapDecay.proof d hd φ hφ c B a hc hB ha
  obtain ⟨ρF, hρF, hFree⟩ := hF d hd φ hφ c B a vh hc hB ha hvh trunc radial
  obtain ⟨K2, hK2, hP2⟩ := poleJet_le_of_jet d 2 (by norm_num)
  obtain ⟨K4, hK4, hP4⟩ := poleJet_le_of_jet d 4 (by norm_num)
  obtain ⟨K6, hK6, hP6⟩ := poleJet_le_of_jet d 6 (by norm_num)
  set ρ := min ρA (min ρM ρF) with hρdef
  have hρ : 0 < ρ := lt_min hρA (lt_min hρM hρF)
  have hρ1 : ρ ≤ ρA := min_le_left _ _
  have hρ2 : ρ ≤ ρM := (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ ρF := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ/24, by positivity, fun rate hr hr' csp hcsp => ?_⟩
  obtain ⟨L1, hL1, hDec⟩ := hDec csp hcsp
  obtain ⟨L2, _, hMap⟩ := hMap csp hcsp
  obtain ⟨L3, _, hFree⟩ := hFree ρF hρF le_rfl csp hcsp
  obtain ⟨L4, _, hTay⟩ := hT d hd φ hφ c B a vh hc hB ha hvh trunc radial csp hcsp
  obtain ⟨L5, _, hOut⟩ := RegularOutput.proof d hd φ hφ c B a vh hc hB ha hvh csp hcsp
  refine ⟨max L1 (max L2 (max L3 (max L4 L5))), hL1.trans (le_max_left _ _),
    fun L hL h8 M hM M' p hM' hp => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hL
  obtain ⟨hL1', hL2', hL3', hL4', hL5'⟩ := hL
  obtain ⟨pG, hpG, hGF⟩ := GaussianFreeEnergy.proof d
  obtain ⟨Λ, hΛ, hTay⟩ := hTay L hL4' h8 M hM M' p hM' hp pG hpG
  obtain ⟨CG, hCG, hGF⟩ := hGF Λ hΛ
  obtain ⟨CM, hCM, hMap⟩ := hMap L hL2' h8 M hM
  refine ⟨(d:ℝ)^6 * CG + 1 + CM, by positivity, fun Cc ac hCc hac => ?_⟩
  obtain ⟨τ1, σ1, hτ1, hτ1', hσ1, hσ1', hTay⟩ := hTay Cc ac hCc hac
  obtain ⟨τ2, σ2, hτ2, _, hσ2, _, hFree⟩ :=
    hFree L hL3' h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ3, σ3, hτ3, _, hσ3, _, hDec⟩ :=
    hDec L hL1' h8 M hM M' p Cc ac hM' hp hCc hac
  obtain ⟨τ4, σ4, hτ4, _, hσ4, _, hOut⟩ :=
    hOut L hL5' h8 M hM M' p Cc ac hM' hp hCc hac
  refine ⟨min τ1 (min τ2 (min τ3 τ4)), min σ1 (min σ2 (min σ3 σ4)),
    lt_min hτ1 (lt_min hτ2 (lt_min hτ3 hτ4)), (min_le_left _ _).trans_lt hτ1',
    lt_min hσ1 (lt_min hσ2 (lt_min hσ3 hσ4)), (min_le_left _ _).trans_lt hσ1',
    fun tests ht hrad penCut wallCut j Ader Ch ch hCh hch => ?_⟩
  have r1 : ConditionalRadii tests τ1 σ1 := hrad.mono (min_le_left _ _) (min_le_left _ _)
  have r2 : ConditionalRadii tests τ2 σ2 :=
    hrad.mono ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_left _ _))
  have r3 : ConditionalRadii tests τ3 σ3 :=
    hrad.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r4 : ConditionalRadii tests τ4 σ4 :=
    hrad.mono ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨b1, hb1, hTay⟩ := hTay tests ht r1 j Ader Ch ch hCh hch
  obtain ⟨b2, CF, c1, hb2, hCF, hc1, hFree⟩ := hFree tests ht r2 penCut wallCut j Ader Ch ch
    hCh hch
  obtain ⟨b3, CA, hb3, hCA, hDec⟩ := hDec tests ht r3 penCut wallCut j Ader Ch ch hCh hch
  set K := max K2 (max K4 K6) with hKdef
  have hK : 0 < K := lt_of_lt_of_le hK2 (le_max_left _ _)
  have hev : ∀ᶠ b : ℝ in atTop, K*CF * (b^(3:ℝ) * Real.exp (-c1*b)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c1 hc1).const_mul (K*CF)
    rw [mul_zero] at h
    exact h.eventually_le_const one_pos
  obtain ⟨b4, hb4⟩ := eventually_atTop.mp hev
  refine ⟨max b1 (max b2 (max b3 (max b4 (K*CA + K*CF + 2*CM)))), hb1.trans (le_max_left _ _),
    fun g hgL D hDφ hDt hDtr hDra hpen hwall hb hin θ hθ1 hθ2 K' hK' => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨h1b, h2b, h3b, h4b, h5b⟩ := hb
  have hb : 1 ≤ D.b := hb1.trans h1b
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  have hprec : D.Precision c B a := hin.2.2.2.1
  obtain ⟨hPD, hinv, hrow, U, γ, P2, P4, hfam, h0, hdeg2, hdeg4, hact, hmom, hjet⟩ :=
    hTay g hgL D hDφ hDt hDtr hDra h1b hin
  -- the Gaussian terms as functions of the coordinates of the coarse field
  set G1 := polyMean D.covariance P2 with hG1def
  set G2 := fun θ => polyMean D.covariance P4 θ -
    (polyMean D.covariance (P2^2) θ - (polyMean D.covariance P2 θ)^2) / 2 with hG2def
  have hG1 : ContDiff ℝ (⊤ : ℕ∞) G1 := contDiff_polyMean _ _
  have hG2 : ContDiff ℝ (⊤ : ℕ∞) G2 :=
    (contDiff_polyMean _ _).sub
      (((contDiff_polyMean _ _).sub ((contDiff_polyMean _ _).pow 2)).div_const _)
  have h10 : 10 ≤ g.L := by
    rw [hgL]
    exact hL1.trans hL1'
  have hG : ∀ v, driftGaussianTerms (g.Q D.φ) D.tensors
      (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ v =
        (G1 ((fieldEquiv g.Y d).symm v), G2 ((fieldEquiv g.Y d).symm v)) := by
    intro v
    have h1 := gaussianTerms_actionTerms (stepData_of_input h10 hin hPD hinv) v
    have h2 : D.actionTerms v = fun y =>
        (MvPolynomial.eval (Sum.elim ((fieldEquiv g.Y d).symm v) y) P2,
          MvPolynomial.eval (Sum.elim ((fieldEquiv g.Y d).symm v) y) P4) := by
      funext y
      rw [← hact ((fieldEquiv g.Y d).symm v) y, ← fieldEquiv_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    rw [h2, gaussianTerms_eq] at h1
    exact h1.symm
  have h6 : iteratedFDeriv ℝ 6 G1 0 = 0 :=
    iteratedFDeriv_polyMean_eq_zero _ _ (lt_of_le_of_lt hdeg2 (by norm_num))
  have hFbound := hGF g.X (g.Y × Fin d) U D.scaledW γ D.stiffness D.schurMatrix P2 P4 D.b⁻¹
    hfam h0 hPD (fun i => by rw [hinv]; exact hrow i) (inv_nonneg.mpr hb0.le)
    (inv_le_one_of_one_le₀ hb) hdeg2 hdeg4 hmom hjet
  simp only [hinv, gaussianTerms_eq] at hFbound
  -- the output and the free energy at the constant field
  have hradD : ConditionalRadii D.tests τ4 σ4 := hDt.symm ▸ r4
  have hOut' := ((hOut tests ht r4 j Ader Ch ch hCh hch g hgL D hDφ hDt hin).2 θ hθ1 hθ2).1
  have hFs := contDiffAt_output D θ hradD.1 hOut'
  have hθ0 : θ ≠ 0 := (lt_of_lt_of_le (by norm_num) hθ1).ne'
  have hAjet := hDec g hgL D hDφ hDt hDtr hDra hpen hwall h3b hin
  have hHjet := hFree g hgL D hDφ hDt hDtr hDra hpen hwall h2b hin θ hθ1 hθ2
  have hMapD := hMap g hgL D hDφ M' p Cc ac Ch ch vh Ader j hin
  have hexp {rate' : ℝ} (h : ρ ≤ rate') (n : ℕ) :
      Real.exp (-rate' * n) ≤ Real.exp (-ρ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  refine errors_of_data (by omega) D hb hfam h0 G1 G2 hG1 hG2 hG h6 hCG.le
    (fun m hm1 hm label => hFbound m hm1 hm label) hprec.1 hCM.le hCA.le hCF.le hc1.le hK.le
    hρ.le hr' (fun Y Z => ?_) (fun m hm I v hv => ?_) (fun k hk hk6 J u hu => ?_) θ hθ0 hFs
    (fun k hk hk6 J u hu => ?_) (fun k hk hk3 Φ hΦ B' r hB' hr0 hjets I w hw => ?_) ?_
    (h5b.trans (le_self_pow₀ hb three_ne_zero)) K' hK'
  · rw [hDφ]
    exact (hMapD.1 Y Z).trans (mul_le_mul_of_nonneg_left (hexp hρ2 _) hCM.le)
  · rw [hDφ]
    exact (hMapD.2 m hm I v hv).trans (mul_le_mul_of_nonneg_left (hexp hρ2 _) hCM.le)
  · exact (hAjet k hk hk6 J u hu).trans (mul_le_mul_of_nonneg_left (hexp hρ1 _) hCA.le)
  · have hV : (fun _ => poleSpin d : Config g.Y (d+1)) ∈ chart (2 * D.tests.τ) :=
      pole_mem_chart (by have := hradD.1; positivity)
    refine (hHjet _ hV (poleFrame d g.X) (isFrame_pole D hprec) k hk (by omega) J u hu).trans ?_
    rw [show -c1 * D.b - ρF * diameter J = -c1 * D.b + -ρF * diameter J by ring, Real.exp_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hexp hρ3 _) (mul_nonneg hCF.le (Real.exp_nonneg _))
  · have hbase : 0 ≤ B' * Real.exp (-r * diameter I) := mul_nonneg hB' (Real.exp_nonneg _)
    have hk' : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk' with rfl | rfl | rfl
    · exact (hP2 g.coarse Φ hΦ B' r hB' hr0 hjets I w hw).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hbase)
    · exact (hP4 g.coarse Φ hΦ B' r hB' hr0 hjets I w hw).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hbase)
    · exact (hP6 g.coarse Φ hΦ B' r hB' hr0 hjets I w hw).trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hbase)
  · have h := hb4 D.b h4b
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at h
    rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos hb0 3)]
    calc K * CF * Real.exp (-c1 * D.b) * D.b^3
        = K * CF * (D.b^3 * Real.exp (-c1 * D.b)) := by ring
      _ ≤ 1 := h

end SigmaModel
