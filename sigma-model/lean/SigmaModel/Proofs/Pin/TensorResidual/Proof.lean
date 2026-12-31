module

public import SigmaModel.Statements.Pin.Auxiliary
public import SigmaModel.Proofs.Pin.TensorResidual.CubeAccuracy
public import SigmaModel.Proofs.Pin.TensorResidual.CubeSource
public import SigmaModel.Proofs.Pin.TensorResidual.ParentData
public import SigmaModel.Proofs.Pin.TensorResidual.ReferenceBound
public import SigmaModel.Proofs.Pin.TensorResidual.InverseApplication

/-! PinTensorResidual, L4458–L4461 and L4485–L4493. The vector inverse in
parent coordinates, followed by the exact tensor divergence pushforward. -/

public section

namespace SigmaModel

open Bg Filter LiftUncutSmoothProof LiftFlatScore LiftPushforward
open scoped Matrix

noncomputable section

namespace PinTensorResidual

private theorem absorb_accuracy (b a K : ℝ) (hb : 1 ≤ b) (hK : K ≤ b) :
    K*b^(-a-6) ≤ b^(-(a+3)-1) := by
  have hb' := zero_lt_one.trans_le hb
  calc
    _ ≤ b*b^(-a-6) := mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hb'.le _)
    _ = b^(1+(-a-6)) := by rw [Real.rpow_add hb',Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hb (by linarith)

private theorem reference_and_source {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (hr : ChartReady D) (c C B a : ℝ) (d E : ℕ) (V : Config (Coarse D) n)
    (S : PinSource (Coarse D) n) (hB : 1 ≤ B) (ha : 0 < a)
    (hdata : LiftInverseData c C B D.strength 80 d (D.chart.precision V)
      (D.chart.drift V) (D.chart.perturbation V))
    (hlin : ‖D.chart.drift V‖ ≤ B*Real.log D.strength^d)
    (hF : ∀ i z, LiftFlatScore.JetAt 4 (fun y => D.pinChartSource V S y i) z
      (D.strength^E))
    (c₀ : ℝ) (hnear : ∀ z, ‖z‖ ≤ Real.log D.strength ^ (54:ℝ) →
      |coordDiv (fun y i => coordDeriv i (D.pinChartAction V) y)
        (D.pinChartSource V S) z - c₀| ≤ D.strength^(-(a+3)-1))
    (hlarge : 4*B^2 ≤ D.strength) :
    |c₀| ≤ B*D.strength^(80+d+E+1) ∧
      (∀ i r, r ≤ 4 → ∀ z, ‖iteratedFDeriv ℝ r (fun y => D.pinChartSource V S y i) z‖ ≤
        B*D.strength^(80+d+E+1)*(1+‖z‖)^ (0:ℕ)) := by
  have hH : (D.chart.precision V)ᵀ = D.chart.precision V := by
    ext i j
    have he := congrArg (fun H : Matrix D.InputCoord D.InputCoord ℝ => H i j) hdata.1.1
    simpa [Matrix.conjTranspose_apply] using he
  have hW := hdata.2.2.2.1
  have hscore : (fun y i => coordDeriv i (D.pinChartAction V) y) =
      fun y i => (D.chart.precision V *ᵥ y) i + D.chart.drift V i +
        coordDeriv i (D.chart.perturbation V) y := by
    funext y i
    exact pinChartAction_score D V y hH (hW.1.differentiable (by simp) y) i
  have hnear₀ := hnear 0 (by simpa using Real.rpow_nonneg (by positivity [hr.hs]) 54)
  rw [hscore] at hnear₀
  have hn₀ := hnear₀.trans (Real.rpow_le_one_of_one_le_of_nonpos hr.hb (by linarith))
  have hval i := (hF i 0).norm_le 0 (by decide)
  have hder i := (hF i 0).norm_le 1 (by decide)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hval
  simp only [norm_iteratedFDeriv_one] at hder
  refine ⟨reference_constant c C B D.strength d E _ _ _ _ hB hr.hb hr.hs
    hdata hlin hval hder c₀ hn₀ hlarge, ?_⟩
  intro i r hr' z
  refine ((hF i z).norm_le r hr').trans ?_
  simp only [pow_zero, mul_one]
  exact (pow_le_pow_right₀ hr.hb (by omega : E ≤ 80+d+E+1)).trans
    (le_mul_of_one_le_left (pow_nonneg hr.positive.le _) hB)

end PinTensorResidual

open PinTensorResidual in
theorem PinTensorResidual.proof : PinTensorResidual.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC a ha
  obtain ⟨B,d₀,hB,hparent⟩ := parent_data n L hn hL φ A F σpoly Bpoly d c C
    hc hcC hBpoly hσ
  obtain ⟨E,hsource⟩ := cube_source_jets n L 4 hn hL φ A F σpoly Bpoly d c C hc hcC hσ
  obtain ⟨J₀,hdiv⟩ := cube_divergence_accuracy n L hn hL φ A F σpoly Bpoly d c C
    hσ hBpoly hc hcC a ha
  obtain ⟨J'₀,hinverse⟩ := inverse_application n L c C B 80 d₀ (80+d₀+(E+1)+1) 0
    52 54 (a+3) hc hcC (by linarith) (by norm_num) (by norm_num) (by linarith)
  obtain ⟨T,hT,hthreshold⟩ := cube_threshold n
  refine ⟨J₀,J'₀,fun J hJ J' hJ' Cjet => ?_⟩
  obtain ⟨TP,hTP,hpdata⟩ := hparent Cjet
  obtain ⟨KS,TS,hKS,hTS,hsjet⟩ := hsource J Cjet
  obtain ⟨KD,TD,hKD,hTD,hd⟩ := hdiv J hJ Cjet
  obtain ⟨K,TI,hK,hTI,hinv⟩ := hinverse J' hJ'
  let b₀ := T+TP+TS+TD+TI+KS+KD+4*B^2
  have hpos := Real.exp_pos 1
  have hBsq : 0 ≤ 4*B^2 := by positivity
  refine ⟨K,b₀,hK,by dsimp [b₀]; nlinarith, ?_⟩
  intro D hb horder hupper hl hspec e S p hp
  have hlarge : 4*B^2 ≤ D.strength := by dsimp [b₀] at hb; linarith
  obtain ⟨hr,hscale,hsize,_⟩ := hthreshold L D (by dsimp [b₀] at hb; linarith)
  have hns : (n:ℝ) ≤ Real.log D.strength := by linarith
  obtain ⟨_,hparent'⟩ := hpdata D (by dsimp [b₀] at hb; linarith) hl hspec
  let V := D.chart.outputAt e p.1
  let z := D.chart.coordinates (D.commonRead e p).1 V
  obtain ⟨hdata,hlin⟩ := hparent' e p.1 hp.1
  have hF (i : D.InputCoord) (y : D.InputCoord → ℝ) :
      LiftFlatScore.JetAt 4 (fun y => D.pinChartSource V S y i) y (D.strength^(E+1)) := by
    have hj := hsjet D (by dsimp [b₀] at hb; linarith) hr horder hl hupper hspec
      e p.1 hp.1 S i y
    apply hj.mono
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (show KS ≤ D.strength by dsimp [b₀] at hb; linarith)
      (pow_nonneg hr.positive.le E)).trans_eq (by ring)
  obtain ⟨c₀,hnear⟩ := hd D (by dsimp [b₀] at hb; linarith) horder hupper hl hspec
    e p.1 hp.1 S
  have hnear' (y : D.InputCoord → ℝ) (hy : ‖y‖ ≤ Real.log D.strength^(54:ℝ)) :
      |coordDiv (fun y i => coordDeriv i (D.pinChartAction V) y)
        (D.pinChartSource V S) y - c₀| ≤ D.strength^(-(a+3)-1) := by
    rw [show (54:ℝ) = ((54:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hy
    exact (hnear y hy).trans (absorb_accuracy D.strength a KD hr.hb
      (by dsimp [b₀] at hb; linarith))
  obtain ⟨hc₀,hFbound⟩ := reference_and_source D hr c C B a d₀ (E+1) V S hB ha
    hdata hlin hF c₀ hnear' hlarge
  obtain ⟨hread,hTz,hz,hplateau⟩ := parent_point D hr hsize e p hp
  have hpoly i := cube_source_polynomial D hn hr hc hcC hl hupper hspec hns e p.1 hp.1 S i
  obtain ⟨U,hU,htrace⟩ := LiftUncut.joint_extension D hn hl.2.1 hl.2.2.1
    hl.2.2.2.2.1 hl.2.2.2.2.2.2.1 (by linarith [hr.log_ge]) hr.hb
  let U' : (Fine D → Amb n) → ℝ := fun u => U (u,ambientConfig V)
  have hU' : Differentiable ℝ U' :=
    (hU.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have htrace' (q : Config (Fine D) n) :
      U' (ambientConfig q) = D.chart.action q + D.chart.cost q V := htrace q V
  have h := hinv D (by dsimp [b₀] at hb; linarith) hupper V S hscale hdata hpoly
    hFbound c₀ hc₀ hnear' U' hU' htrace' z hz hplateau hTz
  intro v U E' x
  change ‖liftGenerator (pinSource D.uncut v.1 V S -
    pinDiv (fun q => D.chart.action q + D.chart.cost q V)
      (fun q => D.pinUncutTensor J' q V S) v.1) x (v.1 x)‖ ≤ _
  change D.chart.read V z = v.1 at hread
  rw [← hread, show -a-3 = -(a+3) by ring]
  exact h x

end
end SigmaModel
