module

public import SigmaModel.Proofs.Spin.Covariance.ChartBudget
public import SigmaModel.Proofs.Spin.Source.CovarianceWeights
public import SigmaModel.Proofs.Spin.Source.OutputRoom
public import SigmaModel.Proofs.Spin.Contraction.WindowRows
public import SigmaModel.Proofs.Spin.Contraction.UniformRowMass
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales
public import SigmaModel.Proofs.Obs.Covariance.Prediction

/-! L3693. The point mean and the coarse coordinates have quadratic weighted
growth in the same random output size, with uniform covariance and volume. -/

public section

namespace SigmaModel.SpinCovarianceProof

open Bg SpinSource SpinContraction

/-- Uniform free chart bounds for the ordinary-grid covariance calculation.
The direction in the existing source bounds is the zero direction. -/
theorem realized_mixed_geometry (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ)
    (A : ℕ → ℝ) (F : FormClass) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ η K R : ℝ, 0 < η ∧ 1 ≤ K ∧ 1 ≤ R ∧
    ∀ b b' c C : ℝ, 1 < b → 1 < b' → 0 < c →
      L ≤ spinRadius 1 b → 1 ≤ Real.log b → 1 ≤ Real.log b' →
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ)
      (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
      SpinStepChart φ A F c C b σpoly C_L A₀ d D O →
      Real.log b' ≤ 4*D.σ → spinNoise b' / spinNoise b ≤ 2 →
    ∀ (o : Lattice) (x : spinWindow o (spinRadius 1 b)), x.1 = o →
      ∀ (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
      Y.1 = (ordinaryGrid φ L).index o →
      ∀ (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
        (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
        (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n),
      spinGood b' 3 V →
      let P := stepPoint b b' 1 D φ o x Y hS V
      1 ≤ R*P.outputSize ∧
        MixedChartData (pointJointDist P) (P.inLabel P.x,⟨0,by omega⟩)
          P.covariance P.mean P.coords K (R*P.outputSize) D.σ η := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨B,L₁,hB,hL₁,Hrow⟩ := window_prediction_rows Prediction.proof n φ A F
  obtain ⟨Babs,L₂,hBa,Habs⟩ := realized_abs_row Prediction.proof φ A F
  let L₀ := max (max L₁ L₂) 4325376
  refine ⟨L₀,hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro L _ hL
  have hL₁' : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL₂' : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLbig : (24*16*11*2^10:ℝ) ≤ L := by
    have h := (le_max_right (max L₁ L₂) 4325376).trans hL
    norm_num
    exact_mod_cast h
  obtain ⟨η,Bc,hη,hBc,Hcov⟩ := realized_covariance_weights n φ A F L
  obtain ⟨Bd,hBd,Hdiag⟩ := realized_covariance_bounds Covariance.proof n φ A F L
  obtain ⟨Cs,hCs,Hcard⟩ := SpinAuxPotential.site_card_bound 1 L le_rfl
  let K := 1+Bc+Bd+2*n*Cs+Babs*(48*4^12)+(1+Babs)*(32*4^20)
  let R := 1+4*B+4*B/L+64
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ 2*(n:ℝ)*Cs+Babs*(48*4^12)+(1+Babs)*(32*4^20) by positivity]
  have hR : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ 4*B/L by positivity]
  refine ⟨η,K,R,hη,hK,hR,?_⟩
  intro b b' c C hb hb' hc hr hlog hlog' σpoly C_L A₀ d D O hD hlogb' hrat
    o x hx Y hY hS V hV P
  have hσ : 1 ≤ D.σ := by linarith [hD.2.2.1,Real.log_pos hb]
  have hlogb : Real.log b ≤ 2*D.σ := by linarith [hD.2.2.1]
  have hDb := hD.1
  have hg : 0 < spinNoise D.b := by rw [hDb]; unfold spinNoise; positivity
  have hg' : 0 < spinNoise b' := by unfold spinNoise; positivity
  have hrat' : spinNoise b' / spinNoise D.b ≤ 2 := by rw [hDb]; exact hrat
  have hrow := Hrow L hL₁' b c C σpoly C_L A₀ d D O hD o
  have habs := Habs L hL₂' n b c C σpoly C_L A₀ d D O hD
  have hrows := point_row_bounds D φ o x hx Y hY hS V hV hb' (le_refl 1) hlog'
    hlogb' hσ hg hrat' hB.le hrow habs
  have hroom := point_output_room (J := 1) D φ o x Y hY hS V hV hr hlog hlogb hlog' hlogb'
    hLbig hg hrat'
  obtain ⟨hpos,hdiag⟩ := Hdiag b c C σpoly C_L A₀ d D O hc hD
  obtain ⟨_,hcov⟩ := Hcov b c C σpoly C_L A₀ d D O hD
  have hdata := hD
  obtain ⟨_,_,_,_,Kr,i,κ,C₀,ε,ε',he,_,hreal⟩ := hdata
  have hreg := hreal.1.grid.lawful
  rw [he] at hreg
  have hcard := Hcard b D.σ hb.le hσ hlogb
  have hK' : 1+Babs*(48*4^12)+(1+Babs)*(32*4^20) ≤ K := by
    dsimp [K]
    linarith [show 0 ≤ 2*(n:ℝ)*Cs by positivity]
  have hBc' : Bc ≤ K := by dsimp [K]; linarith
    [show 0 ≤ 2*(n:ℝ)*Cs+Babs*(48*4^12)+(1+Babs)*(32*4^20) by positivity]
  have hCs' : 2*(n:ℝ)*Cs ≤ K := by dsimp [K]; linarith
    [show 0 ≤ Babs*(48*4^12)+(1+Babs)*(32*4^20) by positivity]
  have hcard' : (Fintype.card (((spinAux L (spinRadius 1 b)).Grp 0 × Fin n) ⊕
      ((spinAux L (spinRadius 1 b)).Grp 1 × Fin n)) : ℝ) ≤ K*D.σ^20 := by
    rw [Fintype.card_sum,Nat.cast_add,
      Fintype.card_prod (α := (spinAux L (spinRadius 1 b)).Grp 0) (β := Fin n),
      Fintype.card_prod (α := (spinAux L (spinRadius 1 b)).Grp 1) (β := Fin n),
      Nat.cast_mul,Nat.cast_mul,Fintype.card_fin]
    nlinarith only [mul_le_mul_of_nonneg_right hcard.1 (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hcard.2 (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right hCs' (pow_nonneg (zero_le_one.trans hσ) 20)]
  have hz : SpinVelocity Y b' V (fun _ => 0) := fun y => by
    simp only [inner_zero_right,norm_zero,true_and]
    unfold spinNoise
    positivity
  have hsize := (spinSize_chord_weight Y hg' (by norm_num : 0 < (1:ℝ)) V).1
  change 1 ≤ P.outputSize at hsize
  have hM : 1 ≤ R*P.outputSize := one_le_mul_of_one_le_of_one_le hR hsize
  have H := point_joint_bounds P hx hY hreg (auxiliary_coarse φ L _)
    hg' (le_refl 1) hg hrat' hσ B Babs K η (R*P.outputSize) hB.le hBa.le hη.le hrow
    hrows hpos.posSemidef (fun i => (hcov i).trans hBc') hcard' hK' (by
      change (1+2*1*B+2*B/L*1+2*B+2*B/L+32*1+32)*P.outputSize ≤ R*P.outputSize
      dsimp [R]
      ring_nf
      exact le_rfl) hroom _ hz
  have hd : P.dir (fun _ => 0) = 0 := by
    funext j
    simp [PredictionPoint.dir,spinProj]
  have ht : P.translated (fun _ => 0) = 0 := by
    rw [PredictionPoint.translated,hd]
    exact map_zero (coordinatePrediction P.D)
  rw [ht,hd] at H
  exact ⟨hM,⟨H,hpos,hroom⟩⟩

end SigmaModel.SpinCovarianceProof
