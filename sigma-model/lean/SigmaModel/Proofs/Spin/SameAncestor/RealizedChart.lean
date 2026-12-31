module

public import SigmaModel.Proofs.Spin.SameAncestor.SignedChart
public import SigmaModel.Proofs.Spin.SameAncestor.PointVariance
public import SigmaModel.Proofs.Spin.Source.PointJointBounds
public import SigmaModel.Proofs.Spin.Source.SourceScales
public import SigmaModel.Proofs.Spin.Source.OutputRoom
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights
public import SigmaModel.Proofs.Spin.Contraction.UniformReady
public import SigmaModel.Proofs.Spin.ActionExpansion.Proof
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! L3673–L3697 and L3721–L3727: the common-centre estimate on the
realized auxiliary square. -/

public section

namespace SigmaModel.SpinSameAncestor

open Bg SpinSource SpinContraction ObsTorus MeasureTheory
open scoped ENNReal Matrix

/-- Uniform chart covariance for signed mass-one rows in a realized step. -/
theorem realized_signed_covariance (hIso : Isometry.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (Fc : FormClass) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
      ∀ (η B K : ℝ), 0 < η → 0 < B → 0 < K →
      ∃ C' J b₀ : ℝ, 0 < C' ∧ 1 ≤ J ∧ 1 < b₀ ∧
      ∀ b b' : ℝ, b₀ ≤ b → b₀ ≤ b' → |b'-b| ≤ K →
      ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ Ag Fc c C b σpoly C_L A₀ d D O →
      ∀ (o : Lattice) (x : spinWindow o (spinRadius 1 b)), x.1 = o →
      ∀ (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
        Y.1 = (ordinaryGrid φ L).index o →
      ∃ (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
        (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
          spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
        ∀ (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n),
          spinGood b' 3 V →
        let P := stepPoint b b' J D φ o x Y hS V
        IsProbabilityMeasure P.law ∧
        (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (F : (spinWindow o (spinRadius 1 b) → Amb n) → E),
          D.predict (ordinaryGrid φ L) (fun q => F (fun y => q (P.inLabel y))) P.output =
            ∫ z, F (ambientConfig (P.q z)) ∂P.law) ∧
        ∀ {U : Type} (s : Finset U) (u : U → ℝ) (p : U → Lattice → ℝ)
          (δ : ℝ), 0 ≤ δ → δ ≤ 1+2*B →
          (∑ y ∈ s, |u y|) ≤ 1 → |∑ y ∈ s, u y| ≤ δ →
          (∀ y ∈ s, StarLe η o (p y) B ∧ HasSum (p y) 1) →
          (∀ y ∈ s, ∀ z ∈ s, StarLe η o (fun v => p y v-p z v) δ) →
          let F := fun z : Src L (spinRadius 1 b) n => ∑ y ∈ s, u y •
            spinLinear 1 (spinSharp x (spinRadius 1 b) (p y)) (ambientConfig (P.q z))
          let q := fun v => ∑ y ∈ s, u y *
            pushRow P.inLabel (spinSharp x (spinRadius 1 b) (p y)) v
          |spinContractedCovariance P.law F F -
            ((n : ℝ)-1)*spinNoise b^2*(∑ j, ∑ k, q j*D.ops.cov j k*q k)| ≤
              C'*(spinNoise b^4*δ^2*P.outputSize^6+spinNoise b^5) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨Br,Lr,_,_,_,Hr⟩ :=
    uniform_ready_points Prediction.proof Covariance.proof hIso n hn φ hφ Ag Fc c C hc
  obtain ⟨Brow,Lrow,hBrow,_,Hrow⟩ := window_prediction_rows Prediction.proof n φ Ag Fc
  obtain ⟨R,Labs,hR,Habs⟩ := realized_abs_row Prediction.proof φ Ag Fc
  obtain ⟨La,hLa,Ha⟩ := SpinActionExpansion.proof n hn φ hφ Ag Fc c C hc hC
  obtain ⟨Lj,hLj,Hj⟩ := realized_score_jet hIso hn hφ Ag Fc c C hc
  let L₀ := Lr+Lrow+Labs+La+Lj+24*16*11*2^10+3
  refine ⟨L₀,by dsimp [L₀]; omega,?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ η B K hη hB hK
  have hLr : Lr ≤ L := by dsimp [L₀] at hL; omega
  have hLrow : Lrow ≤ L := by dsimp [L₀] at hL; omega
  have hLabs : Labs ≤ L := by dsimp [L₀] at hL; omega
  have hLa' : La ≤ L := by dsimp [L₀] at hL; omega
  have hLj' : Lj ≤ L := by dsimp [L₀] at hL; omega
  have hLlarge : (24*16*11*2^10:ℝ) ≤ L := by
    exact_mod_cast (show 24*16*11*2^10 ≤ L by dsimp [L₀] at hL; omega)
  obtain ⟨J,T,H,Cv,hJ,_,_,_,HR⟩ := Hr L hLr
  obtain ⟨br,hbr,Hr'⟩ := HR σpoly C_L A₀ d hCL hA₀ K 0 0 hK le_rfl
  obtain ⟨ηa,Ba,ba,da,hηa,hBa,hba,Hact⟩ := Ha L hLa' σpoly C_L A₀ d hCL hA₀
  obtain ⟨Bj,bj,dj,hBj,hbj,Hjet⟩ := Hj L hLj' σpoly C_L A₀ 1 d hCL hA₀ (by norm_num)
  obtain ⟨α,Vcov,hα,hVcov,Hcov⟩ := realized_covariance_weights n φ Ag Fc L
  obtain ⟨Csite,hCsite,Hsite⟩ := SpinAuxPotential.site_card_bound 1 L le_rfl
  let η₀ := min η (min ηa α)
  have hη₀ : 0 < η₀ := lt_min hη (lt_min hηa hα)
  let K₀ := 2+2*(1+2*B)+Ba+Bj+Vcov+1+R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n
  have hK₀ : 1 ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B) by positivity,
      show 0 ≤ R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n by positivity]
  let h := max da dj
  obtain ⟨η',Ca,bs,hη',hη'₀,hCa,hbs,Hsigned⟩ :=
    signed_chart_covariance n 1 hn (by decide) η₀ K₀ hη₀ hK₀ h
  obtain ⟨bq,hbq,Hq⟩ := adjacent_noise_ratio hK
  let bl := sourceLargeStrength L n
  have hbl := sourceLargeStrength_gt_one L n
  let b₀ := br+ba+bj+bs+bq+bl
  have hb₀ : 1 < b₀ := by dsimp [b₀]; linarith
  let Mfac := 1+2*J*Brow+2*Brow/L*J+2*Brow+2*Brow/L+32*J+32
  have hMfac : 1 ≤ Mfac := by
    dsimp [Mfac]
    linarith [show 0 ≤ 2*J*Brow+2*Brow/L*J+2*Brow+2*Brow/L+32*J by positivity]
  have hfac₀ : 0 ≤ Mfac := zero_le_one.trans hMfac
  refine ⟨Ca*(4*Mfac^6+1),J,b₀,by positivity,hJ,hb₀,?_⟩
  intro b b' hb hb' hd D O hD o x hx Y hY
  have hb₁ := hb₀.trans_le hb
  have hb₁' := hb₀.trans_le hb'
  have hσlow := hD.2.2.1
  have hσhigh := hD.2.2.2.1
  have hσ : 1 < D.σ := by linarith [Real.log_pos hb₁]
  have hDb := hD.1
  have hq := Hq b b' (by dsimp [b₀] at hb; linarith)
    (by dsimp [b₀] at hb'; linarith) hd
  have hgD : 0 < spinNoise D.b := hDb.symm ▸ hq.1
  have hratio : spinNoise b' / spinNoise D.b ≤ 2 := by rw [hDb]; exact hq.2.2.1
  have hs := source_scale_room L n b b' D.σ hb₁ hb₁' hσ
    (by dsimp [b₀] at hb; linarith) (by dsimp [b₀] at hb'; linarith)
    hσlow hq.2.2.2.2
  obtain ⟨_,_,hclip,_,hpoints⟩ := Hr' b b' (by dsimp [b₀] at hb; linarith)
    (by dsimp [b₀] at hb'; linarith) hd D O hD
  obtain ⟨hS,hpoint⟩ := hpoints o x hx Y hY
  have hDcopy := hD
  obtain ⟨_,_,_,_,Kr,i,κr,C₀,ε,ε',hgEq,_,hreal⟩ := hDcopy
  have hreg := hreal.1.grid
  rw [hgEq] at hreg
  have hPQ := auxiliary_coarse φ L (spinRadius 1 b)
  have habs := Habs L hLabs n b c C σpoly C_L A₀ d D O hD
  have hrow := Hrow L hLrow b c C σpoly C_L A₀ d D O hD o
  have hcov := Hcov b c C σpoly C_L A₀ d D O hD
  have hcard := Hsite b D.σ hb₁.le hσ.le hs.upper
  have hact := Hact b (by dsimp [b₀] at hb; linarith) D O hD
  have hjet := Hjet b (by dsimp [b₀] at hb; linarith) D O hD
  let X := spinAux L (spinRadius 1 b)
  let D0 := X.per 0
  have hK_B : 2*(1+2*B) ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n by positivity]
  have hK_V : Vcov ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B)+R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n by positivity]
  have hK_A : Ba ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B)+R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n by positivity]
  have hK_J : Bj ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B)+R*(48*4^12)+(1+R)*(32*4^20)+2*Csite*n by positivity]
  have hKgeo : 1+R*(48*4^12)+(1+R)*(32*4^20) ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B)+2*Csite*n by positivity]
  have hKcard : 2*Csite*n ≤ K₀ := by
    dsimp [K₀]
    linarith [show 0 ≤ 2*(1+2*B)+R*(48*4^12)+(1+R)*(32*4^20) by positivity]
  refine ⟨hS,?_⟩
  intro V hV P
  have hready := hpoint V hV
  let : IsProbabilityMeasure P.law := hready.probability
  refine ⟨inferInstance, fun F => point_predict_value P (zero_lt_one.trans hready.sigma)
    hready.noise.ne' hready.clip (fun y => (hready.hemisphere y).le)
    (fun y => (hready.coordsSmall y).le) F, ?_⟩
  have hroom := point_output_room (J := J) D φ o x Y hY hS V hV
    (by have := hs.radius; omega) hs.log hs.upper hs.nextLog hs.nextUpper hLlarge hgD hratio
  have hrowP := point_row_bounds (J := J) D φ o x hx Y hY hS V hV hb₁' hJ
    hs.nextLog hs.nextUpper hσ.le hgD hratio hBrow.le hrow habs
  have hcov' (i : X.Grp 0 × Fin n) :
      ∑ j, Real.exp (η'*D0.dist i.1 j.1) * |P.covariance i j| ≤ K₀ :=
    (finite_row_rate_mono (P.covariance i) (fun j => D0.dist i.1 j.1)
      (hη'₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (fun j => DriftHighPrediction.dist_nonneg D0 _ _)).trans ((hcov.2 i).trans hK_V)
  have hcard' : (Fintype.card ((X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)) : ℝ) ≤
      K₀*D.σ^20 := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul]
    have h₀ := mul_le_mul_of_nonneg_right hcard.1 (Nat.cast_nonneg (α := ℝ) n)
    have h₁ := mul_le_mul_of_nonneg_right hcard.2 (Nat.cast_nonneg (α := ℝ) n)
    have H := mul_le_mul_of_nonneg_right hKcard (pow_nonneg (by linarith : 0 ≤ D.σ) 20)
    linarith only [h₀,h₁,H]
  let M := Mfac*P.outputSize
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hMfac hready.sizeLower
  have hzero : SpinVelocity P.Y b' P.V (fun _ => 0) := fun y => by
    constructor
    · simp
    · simp only [norm_zero]
      unfold spinNoise
      positivity
  have HB := point_joint_bounds P hx hY hreg.lawful hPQ hq.2.1 hJ hgD hratio hσ.le
    Brow R K₀ η' M hBrow.le hR.le hη'.le hrow hrowP hready.covariancePos.posSemidef
    hcov' hcard' hKgeo (by dsimp [M,Mfac]; exact le_rfl) hroom _ hzero
  have hdir : P.dir (fun _ => 0) = 0 := by funext j; simp [PredictionPoint.dir,spinProj]
  have htrans : P.translated (fun _ => 0) = 0 := by
    rw [PredictionPoint.translated,hdir]
    exact map_zero _
  rw [hdir,htrans] at HB
  obtain ⟨D₂,D₄,hIns,he⟩ := hact P.pole
  have hIns' (i : _) : spinWickIncident (pointJointDist P) η' i D₂ ≤ K₀ ∧
      spinWickIncident (pointJointDist P) η' i D₄ ≤ K₀ := by
    have hrate : η' ≤ ηa := hη'₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    refine ⟨(incident_rate_mono _ _ i hrate (fun j => (HB.nonnegSymm _ _).1)).trans ?_,
      (incident_rate_mono _ _ i hrate (fun j => (HB.nonnegSymm _ _).1)).trans ?_⟩
    · exact (le_add_of_nonneg_right (by unfold spinWickIncident; positivity)).trans
        ((hIns i).trans hK_A)
    · exact (le_add_of_nonneg_left (by unfold spinWickIncident; positivity)).trans
        ((hIns i).trans hK_A)
  let W := fun z : Src L (spinRadius 1 b) n => P.potential (z,P.coords)
  have hW : Measurable W := (hready.potentialSmooth.continuous.comp
    (continuous_id.prodMk continuous_const)).measurable
  have hWB (z : Src L (spinRadius 1 b) n) : |W z| ≤ K₀*spinNoise b^2*D.σ^h := by
    have h := hjet P.pole P.coords (by simpa using hroom) z
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans ?_)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK_J (sq_nonneg _))
      (pow_le_pow_right₀ hσ.le (le_max_right _ _)) (by positivity) (by positivity)
  have hwe (z : Src L (spinRadius 1 b) n) (hz : ‖z‖ ≤ D.σ^16) :
      |W z-spinNoise b^2*(spinWickEval D₂ (Sum.elim z P.coords)+
        spinWickEval D₄ (Sum.elim z P.coords))| ≤ K₀*spinNoise b^4*D.σ^h := by
    have h := he z P.coords (hz.trans (pow_le_pow_right₀ hσ.le (by decide))) hroom
    refine (le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans ?_)
    have hg : 0 ≤ spinNoise b := inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hK_A (pow_nonneg hg 4))
      (pow_le_pow_right₀ hσ.le (le_max_left _ _)) (by positivity) (by positivity)
  intro U s u p δ hδ hδB hu hm hp hdiff F q
  let p' := fun y => pushRow P.inLabel (spinSharp x (spinRadius 1 b) (p y))
  have hp' := push_sharp_rows (L := L) (r := spinRadius 1 b) (ordinaryGrid φ L) o x hx
    hη hB.le hδ s p (fun y hy => ⟨(hp y hy).2,(hp y hy).1⟩) hdiff
  have hr₀ : η₀ ≤ η := min_le_left _ _
  have hpB (y : U) (hy : y ∈ s) : (∑ j, p' y j) = 1 ∧
      (∑ j, Real.exp (η₀*D0.dist (P.inLabel x) j) * |p' y j|) ≤ K₀ := by
    have heq : P.inLabel x = inputLabel (ordinaryGrid φ L) o o := by
      change inputLabel (ordinaryGrid φ L) o x.1 = _
      rw [hx]
    rw [heq]
    exact ⟨(hp'.1 y hy).1, (finite_row_rate_mono _ _ hr₀
      (fun j => DriftHighPrediction.dist_nonneg _ _ _)).trans ((hp'.1 y hy).2.trans
        (by linarith))⟩
  have hpD (y : U) (hy : y ∈ s) (z : U) (hz : z ∈ s) :
      (∑ j, Real.exp (η₀*D0.dist (P.inLabel x) j) * |p' y j-p' z j|) ≤ 2*δ := by
    have heq : P.inLabel x = inputLabel (ordinaryGrid φ L) o o := by
      change inputLabel (ordinaryGrid φ L) o x.1 = _
      rw [hx]
    rw [heq]
    exact (finite_row_rate_mono (p' y-p' z) _ hr₀
      (fun j => DriftHighPrediction.dist_nonneg _ _ _)).trans (hp'.2 y hy z hz)
  have hchart := Hsigned b D.σ (by dsimp [b₀] at hb; linarith) hσlow hσ hσhigh
    hs.dimension hclip D0.dist (P.inLabel x) (0:Fin n) (pointJointDist P)
    (pointJointDist_fine P) P.pole P.covariance P.mean P.coords M hM HB s u p' (2*δ)
    (by positivity) (by linarith) hu (hm.trans (by linarith)) hpB hpD D₂ D₄ W hIns'
    hW hWB hwe
  have hclipP : |spinNoise P.D.b| * (2*P.D.σ^20) ≤ 1/2 := by
    change |spinNoise D.b| * (2*D.σ^20) ≤ 1/2
    rw [hDb]
    exact hclip
  exact finish_point_variance P (by omega) (zero_lt_one.trans hσ) hclipP
    hready.covariancePos.posSemidef b Ca Mfac δ hDb hCa.le s u
    (fun y => spinSharp x (spinRadius 1 b) (p y)) hchart

end SigmaModel.SpinSameAncestor
