module

public import SigmaModel.Proofs.Spin.Covariance.RealizedAction
public import SigmaModel.Proofs.Spin.Covariance.RealizedGeometry
public import SigmaModel.Proofs.Spin.Covariance.BudgetMonotone
public import SigmaModel.Proofs.Spin.Covariance.Scales
public import SigmaModel.Proofs.Spin.Contraction.PointGeometry
public import SigmaModel.Proofs.Spin.ChartShift.Chart

/-! L3678–L3699. The near covariance expansion at a realized good output. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource SpinContraction MeasureTheory

/-- The realized chart covariance has the exact leading mixed row form and
the required error scale, with a sixth moment of the output size. -/
theorem realized_near_covariance (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (hφ : IsBump φ) (A : ℕ → ℝ) (F : FormClass) (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∀ a B : ℝ, 0 < a → 0 < B →
    ∃ η C' c' b₀ : ℝ, 0 < η ∧ η ≤ a ∧ 0 < C' ∧ 0 < c' ∧ 1 < b₀ ∧
    ∀ b b' : ℝ, b₀ ≤ b → 1 < b' → L ≤ spinRadius 1 b → 1 ≤ Real.log b' →
    ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      Real.log b' ≤ 4*D.σ → spinNoise b' / spinNoise b ≤ 2 →
      |spinNoise b| * (2*D.σ^20) ≤ 1/2 →
    ∀ (o : Lattice) (x : spinWindow o (spinRadius 1 b)), x.1 = o →
      ∀ (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
      Y.1 = (ordinaryGrid φ L).index o →
      ∀ (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
        (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
          spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
        (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n),
      spinGood b' 3 V →
      let P := stepPoint b b' 1 D φ o x Y hS V
      let T := (spinAux L (spinRadius 1 b)).per 0
      ∀ y : (spinAux L (spinRadius 1 b)).Grp 0,
      let r := T.dist (P.inLabel P.x) y
      r ≤ spinRadius 1 b →
      ∀ p q : (spinAux L (spinRadius 1 b)).Grp 0 → ℝ,
        (∑ v, p v) = 1 → (∑ v, q v) = 1 →
        (∑ v, Real.exp (η*T.dist (P.inLabel P.x) v)*|p v|) ≤ B →
        (∑ v, Real.exp (η*T.dist y v)*|q v|) ≤ B →
      let f := fun z => spinLinear (n := n) 1 p
        (fun x => spinChartReadAmbient P.pole (spinNoise b) D.σ z x)
      let h := fun z => spinLinear (n := n) 1 q
        (fun x => spinChartReadAmbient P.pole (spinNoise b) D.σ z x)
      IsProbabilityMeasure P.law ∧ D.outputAt P.pole P.coords = P.output ∧
      |spinContractedCovariance P.law f h -
        spinNoise b^2*((n:ℝ)-1)*(∑ u, ∑ v, p u*D.ops.cov u v*q v)| ≤
        C'*(spinNoise b^4*P.outputSize^6*Real.exp (-c'*r)+spinNoise b^4/(1+r)^2) := by
  obtain ⟨L₁,hL₁,HA⟩ := realized_covariance_action n hn φ hφ A F c C hc hC
  obtain ⟨L₂,hL₂,HG⟩ := realized_mixed_geometry n hn φ A F
  refine ⟨max L₁ L₂,hL₁.trans (le_max_left _ _),?_⟩
  intro L _ hL σpoly C_L A₀ d hCL hA₀ a B ha hB
  obtain ⟨η₁,K₁,b₁,hη₁,hK₁,hb₁,k₁,HA⟩ := HA L ((le_max_left _ _).trans hL)
    σpoly C_L A₀ d hCL hA₀
  obtain ⟨η₂,K₂,R,hη₂,hK₂,hR,HG⟩ := HG L ((le_max_right _ _).trans hL)
  let η := min a (min η₁ η₂)
  have hη : 0 < η := by dsimp [η]; positivity
  let K := 1+K₁+K₂+B
  have hK : 1 ≤ K := by dsimp [K]; linarith
  obtain ⟨C₃,c',b₃,hC₃,hc',hb₃,k,H⟩ := near_chart_covariance n hn η K hη hK k₁
  obtain ⟨b₄,hb₄,Habs⟩ := near_remainder_absorb k C₃ hC₃
  let b₀ := b₁+b₃+b₄+Real.exp (2*n+2+2*(48*4^12+1))
  have hb₀ : 1 < b₀ := by dsimp [b₀]; linarith [Real.exp_pos (2*n+2+2*(48*4^12+1) : ℝ)]
  refine ⟨η,1+C₃*R^6,c',b₀,hη,min_le_left _ _,by positivity,hc',hb₀,?_⟩
  intro b b' hb hb' hr hlog' D O hD hlogb' hratio hclip o x hx Y hY hS V hV P T y r hr'
    p q hp hq hpB hqB f h
  have hbpos : 1 < b := hb₀.trans_le hb
  have hlarge : 2*(n:ℝ)+2 ≤ Real.log b := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < b)).2
    dsimp [b₀] at hb
    apply le_trans (Real.exp_le_exp.mpr (by linarith :
      2*(n:ℝ)+2 ≤ 2*n+2+2*(48*4^12+1)))
    linarith
  have hbig : 2*(48*4^12+1 : ℝ) ≤ Real.log b := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < b)).2
    dsimp [b₀] at hb
    apply le_trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n] :
      2*(48*4^12+1 : ℝ) ≤ 2*n+2+2*(48*4^12+1)))
    linarith
  have hlog : 1 ≤ Real.log b := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hσ : 1 < D.σ := by linarith [hD.2.2.1]
  have hnσ : (n:ℝ) ≤ D.σ^2 := by
    have h₁ := hD.2.2.1
    nlinarith only [hlarge,h₁,hσ,mul_nonneg (sub_nonneg.mpr hσ.le) (by linarith : 0 ≤ D.σ)]
  obtain ⟨hM,Hgeom⟩ := HG b b' c C hbpos hb' hc hr hlog hlog' σpoly C_L A₀ d D O
    hD hlogb' hratio o x hx Y hY hS V hV
  have hη₁' : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂' : η ≤ η₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hK₁' : K₁ ≤ K := by dsimp [K]; linarith
  have hK₂' : K₂ ≤ K := by dsimp [K]; linarith
  have hB' : B ≤ K := by dsimp [K]; linarith
  have HG' := Hgeom.mono hK₂' hη₂' (zero_lt_one.trans hσ).le
  obtain ⟨Action,hAction⟩ := HA b (by
      dsimp [b₀] at hb
      linarith [Real.exp_pos (2*n+2+2*(48*4^12+1) : ℝ)])
    D O hD hclip P.pole P.coords Hgeom.outputRoom
  change CovarianceActionData (pointJointDist P) P.coords (spinNoise b) D.σ η₁ K₁ k₁ at Action
  let Action' := Action.mono (fun i j => (Hgeom.bounds.nonnegSymm i j).1)
    hK₁' hη₁' (zero_lt_one.trans hσ).le
  have hb₃' : b₃ ≤ b := by dsimp [b₀] at hb; linarith [Real.exp_pos (2*n+2+2*(48*4^12+1) : ℝ)]
  have ht := H b D.σ hb₃' hD.2.2.1 hσ hD.2.2.2.1 hnσ hclip
    (pointJointDist P) T.dist (fun _ _ => rfl) (P.inLabel P.x) y P.pole D.ops.cov
    P.mean P.coords (R*P.outputSize) hM HG' p q hp hq (hpB.trans hB') (hqB.trans hB') Action'
  have he : spinChartLaw P.covariance P.mean Action'.potential = P.law := by
    change spinChartLaw P.covariance P.mean Action.potential = P.law
    rw [hAction]
    rfl
  change |spinContractedCovariance (spinChartLaw P.covariance P.mean Action'.potential) f h -
    spinNoise b^2*((n:ℝ)-1)*(∑ u, ∑ v, p u*D.ops.cov u v*q v)| ≤ _ at ht
  rw [he] at ht
  have hpμ : IsProbabilityMeasure P.law := by
    rw [← he]
    refine (SpinChartComparison.proof P.covariance P.mean Action'.potential
      (2*K*spinNoise b^2*D.σ^k₁) Hgeom.posDef (by positivity) Action'.measurable ?_).1
    intro z
    exact (abs_sub _ _).trans ((add_le_add (Action'.bound z) (Action'.bound 0)).trans_eq
      (by ring))
  have hg : 0 < spinNoise D.b := by rw [hD.1]; unfold spinNoise; positivity
  have hclipD : |spinNoise D.b| *(2*D.σ^20) ≤ 1/2 := by rw [hD.1]; exact hclip
  have hlarge' : (48*4^12:ℝ)*D.σ^12 < D.σ^20 := by
    have h₁ : (48*4^12:ℝ) < D.σ := by linarith [hD.2.2.1]
    have h₂ : D.σ ≤ D.σ^8 := by
      simpa using pow_le_pow_right₀ hσ.le (by decide : 1 ≤ (8:ℕ))
    calc
      _ < D.σ^8*D.σ^12 := mul_lt_mul_of_pos_right (h₁.trans_le h₂) (by positivity)
      _ = _ := by ring
  have hsmall : spinNoise D.b*((48*4^12)*D.σ^12) ≤ 1 := by
    rw [abs_of_pos hg] at hclipD
    have h := mul_le_mul_of_nonneg_left hlarge'.le hg.le
    linarith
  have hratio' : spinNoise b' / spinNoise D.b ≤ 2 := by rw [hD.1]; exact hratio
  obtain ⟨_,_,hhem,_,hcoords,_⟩ := point_output_geometry (J := 1) D φ o x Y hY hS V hV
    hb' le_rfl hlog' hlogb' hσ.le hg hratio' hsmall hlarge'
  refine ⟨hpμ,outputAt_of_coords D P.output (by linarith) hg.ne'
    (hclipD.trans_lt (by norm_num)) (fun y => (hhem y).le) (fun y => (hcoords y).le),?_⟩
  refine ht.trans ?_
  have hr₀ : 0 ≤ r := DriftHighPrediction.dist_nonneg T _ _
  have habs := Habs b D.σ r (by dsimp [b₀] at hb; linarith [Real.exp_pos (2*n+2+2*(48*4^12+1) : ℝ)])
    (zero_lt_one.trans hσ).le hD.2.2.2.1 hr₀ hr'
  have hcoeff : 1 ≤ 1+C₃*R^6 := by linarith [show 0 ≤ C₃*R^6 by positivity]
  have hc₃ : C₃ ≤ C₃*R^6 := le_mul_of_one_le_right hC₃.le (one_le_pow₀ hR)
  have hnon : 0 ≤ spinNoise b^4*P.outputSize^6*Real.exp (-c'*r) := by positivity
  have hnon' : 0 ≤ spinNoise b^4/(1+r)^2 := by positivity
  change C₃*(spinNoise b^4*(R*P.outputSize)^6*Real.exp (-c'*r)+
    spinNoise b^6*D.σ^k) ≤ _
  rw [mul_pow]
  nlinarith only [habs,hnon,hnon',
    mul_nonneg (sub_nonneg.mpr hcoeff) hnon']

end SigmaModel.SpinCovarianceProof


