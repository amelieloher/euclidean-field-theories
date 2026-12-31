module

public import SigmaModel.Proofs.Pin.Leading.ChartSource
public import SigmaModel.Proofs.Pin.Leading.Point
public import SigmaModel.Proofs.Lift.FlatScore.Proof

/-! PinTensorLeading, L4474–L4487 and L4495–L4515.
The affine common-frame source determines a fixed wedge with exponentially
decaying entries. The finite inverse remainder and both chart multipliers
carry one more noise factor. -/

public section

namespace SigmaModel

open Bg PinLeading LiftInverseSource LiftVelocity LiftFlatScore LiftUncutSmoothProof
open scoped Matrix Matrix.Norms.Elementwise

noncomputable section

private theorem common_leading (hAffine : PinSourceAffine.Stmt) :
    ∀ (n L : ℕ) [NeZero L], 3 ≤ n → 2 ≤ L →
      ∀ (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
        (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ),
      (∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) → 0 < Bpoly → 0 < c → c ≤ C →
      ∃ K a : ℝ, 0 < K ∧ 0 < a ∧
      ∀ (J J' : ℕ) (Cjet : ℕ → ℝ), ∃ K' b₀ : ℝ, ∃ r : ℕ,
      0 < K' ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → D.order = J → D.upper = C →
      D.IsLocal φ A F σpoly Bpoly d Cjet →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ (e : Sph n) (S : PinSource ((liftAux L D.strength).Grp 1) n),
      ∃ T₀ : Matrix D.InputCoord D.InputCoord ℝ,
        (∀ i j, |T₀ i j| ≤ K * Real.exp (-a * D.pinDiameter S i.1 j.1)) ∧
        ∀ p ∈ D.commonBox 50,
          let qV := D.commonRead e p
          let Q := D.chart.commonFrame e qV.2
          let T := Qᵀ * D.pinChartInverse J' qV.2 S (D.chart.coordinates qV.1 qV.2) * Q
          ∀ i j, |T i j - T₀ i j| ≤ K' * spinNoise D.strength * Real.log D.strength^r := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨K₀,a₀,hK₀,ha₀,haff⟩ :=
    hAffine n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨a₁,K₁,b₁,ha₁,hK₁,hb₁,hcov⟩ :=
    flat_covariance_decay n hn φ A F L hL c C hc hcC
  obtain ⟨Kg,bg,dg,hKg,hbg,hgauss⟩ :=
    common_gaussian_bounds n hn φ A F L hL c C hc hcC
  obtain ⟨escore,hscore⟩ := LiftFlatScore.proof n hn φ A F L hL σpoly Bpoly d hσ hBpoly
  obtain ⟨bchart,hbchart,hchart⟩ := chart_threshold n
  obtain ⟨bvel,hbvel,hvel⟩ := velocity_threshold n
  let a := min a₀ a₁
  let K := K₁*K₀
  have ha : 0 < a := lt_min ha₀ ha₁
  have hK : 0 < K := mul_pos hK₁ hK₀
  refine ⟨K,a,hK,ha,?_⟩
  intro J J' Cjet
  obtain ⟨Ks,bs,r,hKs,hbs,hsource⟩ := haff J Cjet
  obtain ⟨Kw,bw,hKw,hbw,hwscore⟩ := hscore Cjet
  obtain ⟨Kf,Ef,hKf,hf⟩ := source_data (L := L) hn φ A F σpoly Bpoly d c C hc hcC J Cjet
  let B := 1 + K₀ + 2*Ks + Kg + Kw + Kf
  have hB : 1 ≤ B := by dsimp [B]; linarith
  let ip : InverseParams := ⟨c⁻¹,B,80,Ef,r,escore,inv_pos.mpr hc,hB⟩
  obtain ⟨Ku,t,hKu,ht,hinv⟩ := inverse_approximation ip J'
  let r' := max r (max (dg+80) 55)
  let Kcmp := K₀*Kg^2
  let K' := Ku+Kcmp
  let b₀ := max bs (max b₁ (max bg (max bw (max bchart (max bvel
    (Real.exp (max t (max 3 (n+1)))))))))
  have hK' : 0 < K' := by dsimp [K',Kcmp]; positivity
  refine ⟨K',b₀,r',hK',hbs.trans_le (le_max_left _ _),?_⟩
  intro D hb hJ hupper hl hprec e S
  have hbpos : 0 < D.strength := (Real.exp_pos _).trans (hbs.trans_le
    ((le_max_left _ _).trans hb))
  simp only [b₀, max_le_iff] at hb
  obtain ⟨hbs',hb₁',hbg',hbw',hbchart',hbvel',hbt⟩ := hb
  let s := Real.log D.strength
  let g := spinNoise D.strength
  obtain ⟨hs,hg,hg₁,hsmall,hclip⟩ := hvel D.strength hbvel'
  have hlog : max t (max 3 (n+1)) ≤ s := (Real.le_log_iff_exp_le hbpos).mpr hbt
  have ht' : t ≤ s := (le_max_left _ _).trans hlog
  have hs₃ : 3 ≤ s := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have hns : (n:ℝ)+1 ≤ s := (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  have hready : ChartReady D := ⟨hbpos,hs₃,(hchart D.strength hbchart').2⟩
  have hwide : (n:ℝ)*s^45 < radius D := by
    unfold radius
    calc
      _ < s*s^45 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = s^46 := by ring
      _ ≤ _ := pow_le_pow_right₀ hs (by decide)
  have hnoise : Real.exp (-s/2) = g := noise_exp hbpos
  have hnoise2 : g^2 = D.strength⁻¹ := by
    dsimp [g,spinNoise]
    rw [inv_pow,Real.sq_sqrt hbpos.le]
  obtain ⟨u,v,M,N,hu,hM,_,happrox⟩ :=
    hsource D hbs' hJ hupper hl hprec e S
  let P₀ := flatCovariance D e C
  let T₀ : Matrix D.InputCoord D.InputCoord ℝ :=
    Matrix.of fun i j => ((P₀*Mᵀ) i j - (M*P₀) i j)/2
  obtain ⟨hP₀,hker⟩ := hcov D hb₁' hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hprec e
  have hker' : KernelLe (fun i j : D.InputCoord => ((liftAux L D.strength).per 0).dist i.1 j.1)
      a P₀ K₁ K₁ := kernelLe_mono (fun i j => Tools.dist_nonneg _ _ _)
        (min_le_right _ _) le_rfl le_rfl hker
  have hM' (i j : D.InputCoord) : |M i j| ≤ K₀*Real.exp (-a*D.pinDiameter S i.1 j.1) :=
    (hM i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith [mul_le_mul_of_nonneg_right (min_le_left a₀ a₁)
        (diameter_nonneg D S i.1 j.1)])) hK₀.le)
  have hM₀ (i j : D.InputCoord) : |M i j| ≤ K₀ :=
    (hM' i j).trans (mul_le_of_le_one_right hK₀.le
      (Real.exp_le_one_iff.mpr (by nlinarith [diameter_nonneg D S i.1 j.1])))
  have hT₀ (i j : D.InputCoord) : |T₀ i j| ≤ K₁*K₀*Real.exp (-a*D.pinDiameter S i.1 j.1) :=
    leading_decay D hl.1 S P₀ M a K₁ K₀ ha.le hK₁.le hK₀.le hP₀ hker' hM' i j
  refine ⟨T₀, hT₀, ?_⟩
  intro p hp
  let qV := D.commonRead e p
  let V := qV.2
  let q := qV.1
  let Q := D.chart.commonFrame e V
  let P := commonCovariance D e C p.1
  let m := LiftInverseSource.commonMean D e C p.1
  let f := commonPinSource D e S p.1
  let W := fun z => LiftInverseSource.commonPerturbation D e (p.1,z)
  obtain ⟨hcard,hsmallout,hjets⟩ := hgauss D hbg' hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hprec e
  obtain ⟨hPs,_,hm,_,_,hPd,_,_,_,_⟩ := hjets p.1 hp.1
  have hdom := outputDomain_of_norm D.chart e hp.1
    (by
      have h := hsmallout
      exact (mul_le_mul_of_nonneg_left (by linarith : s^45 ≤ s^45+2)
        (mul_nonneg (abs_nonneg g) (Nat.cast_nonneg _))).trans_lt h)
  obtain ⟨hW,hparent,hfjets,hfval⟩ := hf D hready hJ hl hupper hprec e p.1 hp.1 hwide S
  have hWjets : HasPolynomialJets W :=
    LiftVectorPatchTools.jets_comp_linear Q.mulVecLin.toContinuousLinearMap hW
  have hscore' (z : D.InputCoord → ℝ) (i : D.InputCoord) :
      |coordDeriv i W z| ≤ B*s^escore*Real.exp (-s) := by
    have hh := (hwscore D hbw' hl e i).2 0 (by decide) (p.1,z) hp.1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hh
    rw [Real.exp_neg, Real.exp_log hbpos]
    calc
      _ ≤ Kw * D.strength⁻¹ * s^escore := hh
      _ ≤ B * D.strength⁻¹ * s^escore := by gcongr; dsimp [B]; linarith
      _ = _ := by ring
  have herr (z : D.InputCoord → ℝ) (hz : ‖z‖ ≤ s ^ (55:ℝ)) (i : D.InputCoord) :
      |f z i - f 0 i - (M *ᵥ z) i| ≤ B*s^r*Real.exp (-s/2) := by
    refine (affine_local D e S p.1 hp.1 hs u v M N (Ks*g*s^r)
      happrox z hz i).trans ?_
    rw [hnoise]
    calc
      _ = (2*Ks)*s^r*g := by ring
      _ ≤ _ := by gcongr; dsimp [B]; linarith
  have hPg : P.PosDef := spectral_posDef P (inv_pos.mpr (hc.trans_le hcC)) hPs
  have hdiag (i : D.InputCoord) : P i i ≤ c⁻¹ :=
    (le_abs_self _).trans ((Matrix.norm_entry_le_entrywise_sup_norm P).trans
      (spectral_entry_norm (inv_pos.mpr (hc.trans_le hcC)) (inv_anti₀ hc hcC) P hPs))
  have hKgB : Kg ≤ B := by dsimp [B]; linarith
  have hKfB : Kf ≤ B := by dsimp [B]; linarith
  have hK₀B : K₀ ≤ B := by dsimp [B]; linarith
  let data : InverseInput ip :=
    ⟨D.InputCoord,inferInstance,inferInstance,s,hs,P,m,W,f,M,hPg,hdiag,
      hcard.trans (mul_le_mul_of_nonneg_right hKgB (by positivity)),
      hm.trans (mul_le_mul_of_nonneg_right hKgB (by positivity)),
      hWjets,hfjets,hscore',fun z i => by
        rw [Real.exp_nat_mul, Real.exp_log hbpos]
        exact (hfval z i).trans (mul_le_mul_of_nonneg_right hKfB (by positivity)),
      fun i j => (hM₀ i j).trans hK₀B,herr⟩
  have hread := read_data D e p hs hg hsmall hclip hp
  let z := Qᵀ *ᵥ D.chart.coordinates q V
  have hz : ‖z‖ ≤ s ^ (51:ℝ) := recovered_box D e p hread (by linarith) hp
  let T := Qᵀ * D.pinChartInverse J' V S (D.chart.coordinates q V) * Q
  have hT : T = Matrix.of (liftInverseVector P m W f J' z) :=
    inverse_frame D e S p.1 _ J' hc hcC hupper hprec hdom hW hparent
  have hTdiff (i j : D.InputCoord) :
      |T i j - ((P*Mᵀ) i j - (M*P) i j)/2| ≤ Ku*s^r*g := by
    rw [hT]
    have hh := hinv data ht' z hz i j
    simpa only [data,ip,hnoise,Matrix.of_apply] using hh
  have hPQ (i j : D.InputCoord) : |P i j - P₀ i j| ≤ D.strength⁻¹*Kg*s^dg := by
    have hh := hPd.norm_le 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hh
    exact (Matrix.norm_entry_le_entrywise_sup_norm (P-P₀) (i := i) (j := j)).trans hh
  exact wedge_error D P P₀ M T K₀ Kg Ku r dg hK₀ hKg hKu hs hg hg₁ hnoise2
    hcard hM₀ hPQ hTdiff

theorem PinTensorLeading.proof_of (h : PinSourceAffine.Stmt) : PinTensorLeading.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨K,a,hK,ha,hcommon⟩ :=
    common_leading h n L hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC
  obtain ⟨M,hM,hcolumns⟩ := column_jet_bound n
  obtain ⟨bvel,hbvel,hvel⟩ := velocity_threshold n
  have hn' : 0 < n := by omega
  refine ⟨(n:ℝ)^2*M^2*K,a,by positivity,ha,?_⟩
  intro J J' Cjet
  obtain ⟨Kerr,b,r,hKerr,hb,happrox⟩ := hcommon J J' Cjet
  let r' := max r 55
  let K' := 1 + (n:ℝ)^2*(M^2*Kerr + 2*M*K*(2*M*n))
  refine ⟨K',max b bvel,r',by dsimp [K']; positivity,hb.trans_le (le_max_left _ _),?_⟩
  intro D hD hJ hupper hl hprec e S
  obtain ⟨T₀,hT₀,herr⟩ := happrox D ((le_max_left _ _).trans hD) hJ hupper hl hprec e S
  obtain ⟨hs,hg,hg₁,hsmall,hclip⟩ := hvel D.strength ((le_max_right _ _).trans hD)
  let B := frozenColumns D e * T₀ * (frozenColumns D e)ᵀ
  have hcol₀ (τ : RotPlane n) (j : Fin n) : |columnConst e τ j| ≤ M := by
    simpa only [columnConst,norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      (hcolumns e 0 0 (by simp) (by simp) τ j).norm_le 0 (by decide)
  refine ⟨B,fun x y => frozen_decay D e S T₀ a K M hK.le (by linarith)
    hT₀ hcol₀ x y,?_⟩
  intro p hp qV x y
  let s := Real.log D.strength
  let g := spinNoise D.strength
  let V := qV.2
  let q := qV.1
  let Q := D.chart.commonFrame e V
  let T := Qᵀ * D.pinChartInverse J' V S (D.chart.coordinates q V) * Q
  have hread := read_data D e p hs hg hsmall hclip hp
  have hT₀b (i j : D.InputCoord) : |T₀ i j| ≤ K :=
    (hT₀ i j).trans (mul_le_of_le_one_right hK.le
      (Real.exp_le_one_iff.mpr (by nlinarith [diameter_nonneg D S i.1 j.1])))
  have hTdiff (i j : D.InputCoord) : |T i j - T₀ i j| ≤ Kerr*g*s^r' :=
    (herr p hp i j).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (le_max_left _ _)) (by positivity))
  have hpn := box_norm D hs (box50_le55 D p hs hp)
  have hcol (i : LiftLabel ((liftAux L D.strength).Grp 0) n) (j : Fin n) :
      |columnFun D e i j p| ≤ M ∧ |columnConst e i.2 j| ≤ M ∧
        |columnFun D e i j p - columnConst e i.2 j| ≤ 2*M*n*g*s^r' := by
    obtain ⟨h₁,h₂,h₃⟩ := columns_bound D e p M (s^55) hM (one_le_pow₀ hs)
      (hcolumns e) hg.le hsmall hpn i j
    exact ⟨h₁,h₂,h₃.trans (by gcongr; exact le_max_right _ _)⟩
  have hpush := push_error D e p T T₀ M K (2*M*n*g*s^r')
    (Kerr*g*s^r') (by linarith) hK.le (by positivity) (by positivity) hT₀b hTdiff hcol x y
  have hformula := tensor_columns D e p hread J' S
  change D.pinUncutTensor J' q V S = g^2 • (columnMatrix D e p*T*(columnMatrix D e p)ᵀ)
    at hformula
  change |D.pinUncutTensor J' q V S x y - g^2 * B x y| ≤ K'*g^3*s^r'
  rw [hformula,Matrix.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg g)]
  refine (mul_le_mul_of_nonneg_left hpush (sq_nonneg g)).trans ?_
  calc
    _ = (K'-1)*g^3*s^r' := by dsimp [K']; ring
    _ ≤ _ := by gcongr; linarith

end

end SigmaModel
