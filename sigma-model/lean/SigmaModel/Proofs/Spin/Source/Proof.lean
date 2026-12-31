module

public import SigmaModel.Proofs.Spin.Source.RealizedPreparation
public import SigmaModel.Proofs.Spin.Source.Continuation
public import SigmaModel.Proofs.Spin.Source.Closing
public import SigmaModel.Proofs.Spin.Source.SizeComparison
public import SigmaModel.Proofs.Spin.Source.RowTailBounds
public import SigmaModel.Proofs.Spin.Source.SourceScales
public import SigmaModel.Proofs.Spin.Source.OutputRoom
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights
public import SigmaModel.Proofs.Spin.Source.PlanarRows
public import SigmaModel.Proofs.Spin.Contraction.UniformReady
public import SigmaModel.Proofs.Spin.ActionExpansion.Proof
public import SigmaModel.Proofs.Obs.Isometry.Isometry
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-!
# Source contraction
L3428–L3431 and L3472–L3500. The selected harmonic test is propagated
through the realized auxiliary predictor and its actual output row,
with the variance correction and the two noise orders.
-/

public section

namespace SigmaModel

open Bg SpinSource SpinContraction ObsTorus
open scoped ENNReal Matrix

theorem SpinContractionSource.proof : SpinContractionSource.Stmt := by
  classical
  intro n hn φ hφ A Fc c C hc hC
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Bready, Lready, hBready, hLready, _, Hready⟩ :=
    uniform_ready_points Prediction.proof Covariance.proof Isometry.proof n hn φ hφ A Fc c C hc
  obtain ⟨B, Lrow, hB, _, Hrow⟩ := window_prediction_rows Prediction.proof n φ A Fc
  obtain ⟨R₁, Labs, hR₁, Habs⟩ := realized_abs_row Prediction.proof φ A Fc
  obtain ⟨R₂, Lplan, hR₂, Hplan⟩ := realized_planar_rows Prediction.proof φ A Fc
  obtain ⟨Lact, hLact, Hact⟩ := SpinActionExpansion.proof n hn φ hφ A Fc c C hc hC
  obtain ⟨Ljet, hLjet, Hjet⟩ := realized_score_jet Isometry.proof hn hφ A Fc c C hc
  let R := max R₁ R₂
  have hR : 0 < R := hR₁.trans_le (le_max_left _ _)
  let L₀ := Lready + Lrow + Labs + Lplan + Lact + Ljet + 24 * 16 * 11 * 2 ^ 10 + 3
  refine ⟨L₀, by dsimp only [L₀]; omega, ?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ J K hJ hK l hl
  have hL₁ : Lready ≤ L := by dsimp only [L₀] at hL; omega
  have hL₂ : Lrow ≤ L := by dsimp only [L₀] at hL; omega
  have hL₃ : Labs ≤ L := by dsimp only [L₀] at hL; omega
  have hL₄ : Lplan ≤ L := by dsimp only [L₀] at hL; omega
  have hL₅ : Lact ≤ L := by dsimp only [L₀] at hL; omega
  have hL₆ : Ljet ≤ L := by dsimp only [L₀] at hL; omega
  have hLlarge : (24 * 16 * 11 * 2 ^ 10 : ℝ) ≤ L := by
    exact_mod_cast (show 24 * 16 * 11 * 2 ^ 10 ≤ L by dsimp only [L₀] at hL; omega)
  obtain ⟨J₀, T, H, Cv, hJ₀, hT, hH, hCv, HR⟩ := Hready L hL₁
  obtain ⟨br, hbr, Hr⟩ := HR σpoly C_L A₀ d hCL hA₀ K 0 0 hK le_rfl
  obtain ⟨ηa, Ba, ba, da, hηa, hBa, hba, Ha⟩ := Hact L hL₅ σpoly C_L A₀ d hCL hA₀
  obtain ⟨Bj, bj, dj, hBj, hbj, Hj⟩ := Hjet L hL₆ σpoly C_L A₀ 1 d hCL hA₀ (by norm_num)
  obtain ⟨a, Vcov, ha, hVcov, Hcov⟩ := realized_covariance_weights n φ A Fc L
  obtain ⟨Csite, hCsite, Hsite⟩ := SpinAuxPotential.site_card_bound 1 L le_rfl
  obtain ⟨ηj, Cjet, hηj, hCjet, Hjets⟩ :=
    uniform_scalar_jets n l hn hl c (1 + 2 * C) hc (by linarith)
  obtain ⟨Cnorm, hCnorm, Hnorm⟩ :=
    projected_row_growth n (by omega) c (1 + 2 * C) hc (by linarith)
  let η := min ηa (min a ηj)
  have hη : 0 < η := lt_min hηa (lt_min ha hηj)
  have hη₁ : η ≤ ηa := min_le_left _ _
  have hη₂ : η ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ ηj := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₀, BK⟩ := source_constants_exists n l L J₀ B R Vcov Csite Cjet Cnorm C Ba
  obtain ⟨Cs, bs, hCs, hbs, Hs⟩ :=
    uniform_prepared_source n l hn hl K₀ η (by linarith [BK.two]) hη (da + 20)
  obtain ⟨bt, hbt, Ht⟩ := source_row_tails L n l c a (48 * 4 ^ 12 + 32 * 4 ^ 20)
    R C Vcov K hc ha (by positivity) hR.le hC.le hVcov.le hK
  obtain ⟨bq, hbq, Hq⟩ := adjacent_noise_ratio hK
  obtain ⟨bw, hbw, Hw⟩ := noise_mul_log_pow_small dj (ε := Bj⁻¹) (inv_pos.mpr hBj)
  obtain ⟨bh, hbh, Hh⟩ := noise_mul_log_pow_small 12 (ε := (2 * (48 * 4 ^ 12))⁻¹) (by positivity)
  let bl := sourceLargeStrength L n
  have hbl : 1 < bl := sourceLargeStrength_gt_one L n
  let b₀ := br + ba + bj + bs + bt + bq + bw + bh + bl
  have hb₀ : 1 < b₀ := by dsimp only [b₀]; linarith
  let Mfac := sourceSizeFactor L J₀ B
  have hMfac : 1 ≤ Mfac := by
    simpa only [Mfac, mul_one] using (sourceSizeFactor_bounds L J₀ B 1 hJ₀ hB.le le_rfl).1
  let C' := Cs * (Mfac * (1 + J)) ^ 6
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨4 * C', b₀, by positivity, hb₀, ?_⟩
  intro b b' hb hb' hdiff D O hD g o S S' x Y hx hY p hp hm p' hp' hm' G G' v a₀
  obtain ⟨hbrb, hbab, hbjb, hbsb, hbtb, hbqb, hbwb, hbhb, hblb⟩ :=
    source_thresholds br ba bj bs bt bq bw bh bl b hbr hba hbj hbs hbt hbq hbw hbh hbl hb
  obtain ⟨hbrb', _, _, _, hbtb', hbqb', _, _, hblb'⟩ :=
    source_thresholds br ba bj bs bt bq bw bh bl b' hbr hba hbj hbs hbt hbq hbw hbh hbl hb'
  have hDb := hD.1
  have hb1 := hb₀.trans_le hb
  have hb1' := hb₀.trans_le hb'
  have hσlow := hD.2.2.1
  have hσhigh := hD.2.2.2.1
  have hσ : 1 < D.σ := by linarith [Real.log_pos hb1]
  have hq := Hq b b' hbqb hbqb' hdiff
  have hbnoise' : 0 < spinNoise b' := hq.2.1
  have hgD : 0 < spinNoise D.b := hDb.symm ▸ hq.1
  have hgD' : spinNoise D.b ≤ 1 := by
    rw [hDb, spinNoise]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb1.le)
  have hratio : spinNoise b' / spinNoise D.b ≤ 2 := by rw [hDb]; exact hq.2.2.1
  obtain ⟨hlog, hlog', hlogb, hlogb', hσn, hσlarge, hradius⟩ :=
    source_scale_room L n b b' D.σ hb1 hb1' hσ hblb hblb' hσlow hq.2.2.2.2
  have hcliproom : (48 * 4 ^ 12 : ℝ) * spinNoise D.b * D.σ ^ 12 < 1 := by
    have h := Hh b D.σ hbhb (by linarith) hσhigh
    rw [hDb]
    norm_num at h ⊢
    linarith only [h]
  obtain ⟨_, _, hclip, _, hpoints⟩ := Hr b b' hbrb hbrb' hdiff D O hD
  obtain ⟨hS, hpoint⟩ := hpoints o x hx Y hY
  have hDcopy := hD
  obtain ⟨_, _, _, _, Kr, i, κr, C₀, ε, ε', hgEq, _, hreal⟩ := hDcopy
  have hreg := hreal.1.grid
  rw [hgEq] at hreg
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hreal
  let e : Sph n := ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin n) 1, by simp⟩
  have hbD : 0 < D.b := by rw [hDb]; linarith
  have hcD : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2 := by rw [hDb]; exact hclip
  obtain ⟨Q, hQ, hQeq, hread⟩ := linear_predictOn_continuation D hreal (by omega)
    hbD (by linarith) hcD e o Y (spinSharp x (spinRadius 1 b) p)
  rw [hgEq] at hread
  let κ := v * spinEigenvalue n l / 2
  have ha₀ : a₀ = 1 - κ * spinNoise D.b ^ 2 := by dsimp only [a₀, κ]; rw [hDb]; ring
  let E := fun V => Q V - a₀ • G' V
  obtain ⟨hEnear, hEeq⟩ := source_continuation (by omega : 2 ≤ n) Q hQ hQeq
    (spinSharp Y (spinRadius 1 b') p') a₀ b'
  refine ⟨E, hEnear, hEeq, fun V _ => ?_, ?_⟩
  · exact congrArg (fun z => z - a₀ • G' (ambientConfig V)) (hread V)
  have hreg' : g.IsLawful := hreg.lawful
  have hPQ := auxiliary_coarse φ L (spinRadius 1 b)
  have hplan := Hplan L hL₄ n b c C σpoly C_L A₀ d D O hD
  have habs := Habs L hL₃ n b c C σpoly C_L A₀ d D O hD
  have hcov := Hcov b c C σpoly C_L A₀ d D O hD
  have hrow := Hrow L hL₂ b c C σpoly C_L A₀ d D O hD o
  have hcard := Hsite b D.σ hb1.le hσ.le hlogb
  have htail := Ht b b' D.σ hbtb hbtb' hdiff hσlow hσhigh
  have hact := Ha b hbab D O hD
  have hjet := Hj b hbjb D O hD
  have hpointwise (V : Config S' n) (hV : spinGood b' 3 V) (u : S' → Amb n)
      (hu : SpinVelocity Y b' V u) :
      ‖E (ambientConfig V)‖ ≤ C' * spinNoise b ^ 3 * (spinSize Y b' J V).toReal ^ 6 ∧
      |spinParallel Y E (ambientConfig V)| ≤ C' * spinNoise b ^ 4 * (spinSize Y b' J V).toReal ^ 6 ∧
      ‖fderiv ℝ E (ambientConfig V) u‖ ≤ C' * spinNoise b ^ 3 * (spinSize Y b' J V).toReal ^ 6 ∧
      |fderiv ℝ (spinParallel Y E) (ambientConfig V) u| ≤
        C' * spinNoise b ^ 4 * (spinSize Y b' J V).toReal ^ 6 := by
    let P := stepPoint b b' J₀ D φ o x Y hS V
    have hready := hpoint V hV
    have hroom := point_output_room (J := J₀) D φ o x Y hY hS V hV (by omega)
      hlog hlogb hlog' hlogb'
      hLlarge hgD hratio
    have hWs (z : Src L (spinRadius 1 b) n) : |P.potential (z,P.coords)| ≤ spinNoise D.b := by
      have H := hjet P.pole P.coords (by simpa using hroom) z
      have H' := Hw b D.σ hbwb (by linarith) hσhigh
      have H'' : Bj * (spinNoise b * D.σ ^ dj) ≤ 1 :=
        (le_inv_mul_iff₀ hBj).mp (by simpa using H')
      rw [hDb]
      refine (le_add_of_nonneg_right (norm_nonneg _)).trans (H.trans ?_)
      nlinarith only [mul_le_mul_of_nonneg_right H'' hq.1.le]
    obtain ⟨D₂, D₄, hi, he⟩ := hact P.pole
    have hi₂ (i : _) : spinWickIncident (pointJointDist P) η i D₂ ≤ K₀ := by
      refine (incident_rate_mono D₂ (pointJointDist P) i hη₁
        (fun j => DriftHighPrediction.dist_nonneg _ _ _)).trans ?_
      exact (le_add_of_nonneg_right (by unfold spinWickIncident; positivity)).trans
        ((hi i).trans BK.incident)
    have hi₄ (i : _) : spinWickIncident (pointJointDist P) η i D₄ ≤ K₀ := by
      refine (incident_rate_mono D₄ (pointJointDist P) i hη₁
        (fun j => DriftHighPrediction.dist_nonneg _ _ _)).trans ?_
      exact (le_add_of_nonneg_left (by unfold spinWickIncident; positivity)).trans
        ((hi i).trans BK.incident)
    have he' : ∀ z w, ‖z‖ ≤ D.σ ^ 18 → ‖w‖ ≤ D.σ ^ 12 →
        let err := fun q : Src L (spinRadius 1 b) n × FixedPoleOut L (spinRadius 1 b) n =>
          P.potential q - spinNoise D.b ^ 2 *
            (spinWickEval D₂ (Sum.elim q.1 q.2) + spinWickEval D₄ (Sum.elim q.1 q.2))
        ‖err (z,w)‖ + ‖fderiv ℝ err (z,w)‖ ≤ Ba * spinNoise D.b ^ 4 * D.σ ^ da := by
      rw [hDb]
      exact he
    obtain ⟨hM, ⟨HP⟩⟩ := realized_preparation D φ o x hx Y hY hS V hV hb1' hJ₀ hlog' hlogb'
      hσ hgD hgD' hratio hcliproom hσlarge hreg' hPQ hradius O R Vcov B Csite Cjet Cnorm
      c C a η K₀ Ba
      hR.le hVcov.le hB.le hc hC ha hη hη₂ hBa.le BK hrow
      (fun x => (habs x).trans (le_max_left _ _)) hplan.1
      (fun x => (hplan.2.1 x).trans (le_max_right _ _)) hplan.2.2.1 hplan.2.2.2
      (congrArg StepOps.pred hreal.2.1) (congrArg StepOps.cov hreal.2.1)
      hcov.1 hcov.2 hcard p p' hp hm hp' hm' (fun _ => rfl)
      (Hjets η hη₃) Hnorm (by simpa only [hDb] using htail) da hready hroom hWs D₂ D₄ hi₂ hi₄ he'
    have hdiffQ : DifferentiableAt ℝ Q (ambientConfig V) := by
      obtain ⟨W, hW, hWQ, hWV⟩ := hQ
      exact (hWQ.contDiffAt (hW.mem_nhds (hWV V))).differentiableAt (by simp)
    have HC := Hs P A (by change bs ≤ D.b; rwa [hDb])
      (by change 1 + Real.log D.b / 2 ≤ D.σ; rwa [hDb])
      (by change D.σ ≤ 2 * (1 + Real.log D.b); rwa [hDb])
      hσn hreg hY _ κ hM _ _ _ _ _ _ hready U hU hUa
      (spinSharp x (spinRadius 1 b) p) (spinSharp Y (spinRadius 1 b') p') HP Q hdiffQ hread u hu
    have hsize := spinSize_compare Y V hbnoise' hJ hJ₀
    have hMbound : Mfac * P.outputSize ≤ Mfac * (1 + J) * (spinSize Y b' J V).toReal := by
      exact (mul_le_mul_of_nonneg_left hsize (by linarith : 0 ≤ Mfac)).trans_eq (by ring)
    have hbound (k : ℕ) : Cs * spinNoise D.b ^ k * (Mfac * P.outputSize) ^ 6 ≤
        C' * spinNoise b ^ k * (spinSize Y b' J V).toReal ^ 6 := by
      rw [hDb]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMbound 6)
        (by positivity)).trans_eq ?_
      dsimp only [C']
      rw [mul_pow]
      ring
    have hE : E = fun V => Q V - (1 - κ * spinNoise D.b ^ 2) • spinLinear l
        (spinSharp Y (spinRadius 1 b') p') V := by
      change (fun V => Q V - a₀ • G' V) = _
      rw [ha₀]
    rw [hE]
    -- align `HC` with the goal syntactically; unifying them up to `P` unfolds the norms
    simp only [show P.D = D from rfl, show P.V = V from rfl] at HC
    dsimp +instances only [S', g] at HC ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact HC.1.trans (hbound 3)
    · exact HC.2.1.trans (hbound 4)
    · exact HC.2.2.1.trans (hbound 3)
    · exact HC.2.2.2.trans (hbound 4)
  exact source_seminorm_of_pointwise Y b' J (spinNoise b) C' hbnoise'.le hq.1 hC'.le E hpointwise

end SigmaModel
