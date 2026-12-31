module

public import SigmaModel.Proofs.Pin.SourceDivergence.PhysicalAlgebra
public import SigmaModel.Proofs.Pin.SourceDivergence.UncutChartDivergence
public import SigmaModel.Proofs.Pin.SourceDivergence.ErrorDerivatives
public import SigmaModel.Proofs.Pin.SourceDivergence.Accuracy
public import SigmaModel.Proofs.Lift.JointDivergence.Proof
public import SigmaModel.Proofs.Lift.Uncut.Bounds

/-! PinSourceDivergence, L4436–L4457. The source divergence is its output-only
term plus the controlled error of the joint lift, after one physical derivative
and the finite label sums. -/

public section

namespace SigmaModel

open Bg Filter LiftUncutSmoothProof LiftFlatScore LiftPushforward
open PinSourceDivergenceProof
open scoped Matrix

noncomputable section

private theorem source_threshold (n : ℕ) :
    ∃ T : ℝ, Real.exp 1 < T ∧ ∀ (L : ℕ) [NeZero L] (D : LiftStepData n L),
      T ≤ D.strength → ChartReady D ∧ ChartScale D.chart ∧
      (n+1 : ℝ) ≤ Real.log D.strength ∧ Real.log D.strength ^ 80 ≤ D.strength := by
  obtain ⟨T₁,hT₁,hscale⟩ := LiftFlatScore.chart_threshold n
  have hev : ∀ᶠ b : ℝ in atTop,
      max 3 (n+1 : ℝ) ≤ Real.log b ∧ Real.log b ^ 80 ≤ b := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 3 (n+1 : ℝ)),
      LocScore.logPower_eventually_le (80:ℝ) (a := 1) zero_lt_one zero_lt_one] with b hb hlog
    refine ⟨hb, ?_⟩
    rw [show (80:ℝ) = ((80:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.rpow_one, one_mul] at hlog
    exact hlog
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp hev
  refine ⟨max T₁ T₂, hT₁.trans_le (le_max_left _ _), ?_⟩
  intro L _ D hb
  have hgeom := hscale D.strength ((le_max_left _ _).trans hb)
  have ⟨hlog,hpow⟩ := hT₂ D.strength ((le_max_right _ _).trans hb)
  have hpos := (Real.exp_pos 1).trans ((hT₁.trans_le (le_max_left _ _)).trans_le hb)
  have hr : ChartReady D := ⟨hpos, (le_max_left _ _).trans hlog, hgeom.2⟩
  have hs := LiftJointDivergenceProof.ready_scales hr
  have hn' := (le_max_right (3:ℝ) _).trans hlog
  refine ⟨hr, ⟨by change 1 < Real.log D.strength; linarith [hr.log_ge],
    noise_pos hr, ?_⟩, hn', hpow⟩
  change 2 * spinNoise D.strength * Real.log D.strength ^ 60 < 1/2
  have he := hs.1
  change |spinNoise D.strength * Real.log D.strength ^ 60| * 2 < 1/2 at he
  rw [abs_of_nonneg (mul_nonneg (noise_pos hr).le (pow_nonneg
    (zero_le_one.trans hr.hs) _))] at he
  linarith

private theorem uncut_value_bound {n L : ℕ} [NeZero L] (D : LiftStepData n L)
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hcoh : LiftCoherentPair D e q V) (hready : RawReady D)
    (N : ℝ) (hjet : ∀ x α, LiftFlatScore.JetAt 0 (ambientUncut D e x α)
      (ambientConfig (Sum.elim q V)) N) :
    ∀ x α, |D.uncut q V x α| ≤ N := by
  intro x α
  have h := (hjet x α).norm_le 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  rw [ambientUncut_trace D hready e x α (Sum.elim q V)
    (fun j => (hcoh.1 j).1) hcoh.2.1] at h
  exact h

theorem PinSourceDivergence.proof : PinSourceDivergence.Stmt := by
  classical
  intro n L _ hn hL φ A F σpoly Bpoly d c C hσ hBpoly hc hcC a ha
  obtain ⟨E,hU⟩ := ambientUncut_jets n L 0 hn hL φ A F σpoly Bpoly d c C hc hcC hσ
  obtain ⟨KC,hKC,hcoords⟩ := ambientCoords_jets n 1
  obtain ⟨T,hT,hthreshold⟩ := source_threshold n
  obtain ⟨_,hjoint⟩ := LiftJointDivergence.proof n hn φ A F L hL σpoly Bpoly d c C
    hσ hBpoly hc hcC
  let M := a + E + 8
  obtain ⟨J₀,hJ₀⟩ := hjoint M (by dsimp [M]; positivity)
  refine ⟨J₀,fun J hJ Cjet => ?_⟩
  obtain ⟨KU,TU,hKU,hTU,huncut⟩ := hU J Cjet
  obtain ⟨KJ,TJ,hKJ,hTJ,hj⟩ := hJ₀ J hJ Cjet
  let Ci := 4*(L:ℝ)^2*Fintype.card (RotPlane n)
  let Co := 4*(Fintype.card (RotPlane n):ℝ)
  let K := 4*KJ*(KC*(Ci*KU+1)+Co)
  let b₀ := max T (max TU TJ)
  have hKC' : 0 < KC := zero_lt_one.trans_le hKC
  have hK : 0 < K := by dsimp [K,Ci,Co]; positivity
  refine ⟨K,b₀,hK,hT.trans_le (le_max_left _ _),?_⟩
  intro D hb horder hupper hl hspec e V hV S
  have ⟨hr,hscale,hsize,hlog⟩ := hthreshold L D ((le_max_left _ _).trans hb)
  have hready : RawReady D :=
    ⟨hr, raw_cov_posDef D c C hc hcC hupper hspec, raw_polynomial_jets D hn hr hl⟩
  have hU' := huncut D (((le_max_left _ _).trans (le_max_right T _)).trans hb)
    hr horder hl hupper hspec
  have hJ' := hj D (((le_max_right _ _).trans (le_max_right T _)).trans hb)
    hl horder hupper hspec
  have ⟨hCi,hCo⟩ := label_counts n L hr.hs
  have hI : (Fintype.card (LiftLabel (Fine D) n) : ℝ) ≤ Ci*D.strength :=
    hCi.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hO : (Fintype.card (LiftLabel (Coarse D) n) : ℝ) ≤ Co*D.strength :=
    hCo.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  refine ⟨sourceOutput D V S,fun z hz => ?_⟩
  let q := D.chart.read V z
  have hz' : ‖(D.chart.commonFrame e V)ᵀ *ᵥ z‖ ≤ Real.log D.strength ^ (55 : ℕ) := hz
  have ⟨hp,hread,hcoh⟩ := common_point D e V hV hr hscale hsize z hz'
  have hplateau := parent_plateau D e V hV hr hsize z hz'
  have hU'' : ∀ x α, |D.uncut q V x α| ≤ KU*D.strength^E :=
    uncut_value_bound D e q V hcoh hready _ fun x α =>
      hU' e x α (Sum.elim q V) hcoh
  let B := 2*KJ*D.strength^(-M)
  let W := KC*D.strength
  have hErr (α : LiftLabel (Coarse D) n) :
      |physicalError D α q V| ≤ B ∧
      (∀ x, |liftBasisDeriv x (fun r => physicalError D α r V) q| ≤ B*W) ∧
      (∀ x, |liftBasisDeriv x (physicalError D α q) V| ≤ B*W) := by
    have hjet := (hJ' e α).2
    have h := jointDefect_jet D hscale e α
      (LiftJointDivergenceProof.outputTerm D C J α) (KJ*D.strength^(-M))
    have hj' : LiftJetLe 1 (D.commonBox 55) (KJ*D.strength^(-M))
        (fun p => jointDefect D α (D.commonRead e p).1 (D.commonRead e p).2 -
          LiftJointDivergenceProof.outputTerm D C J α (D.commonRead e p).2) := by
      convert hjet using 1
      funext p
      unfold jointDefect
      congr 2
      funext b
      by_cases hba : b = α <;> simp [pinBasis, hba]
    have hco := hcoords L D hr e (Sum.elim q V) (fun j => (hV j).1.le)
    convert physicalError_bounds D hn hr hscale hsize hc hcC hl hupper hspec e V hV z hz'
      α B W (by simpa [B,mul_assoc] using h hj') hco using 1
  have hN : 0 ≤ KU * D.strength^E := mul_nonneg hKU.le (pow_nonneg hr.positive.le _)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (by norm_num) hKJ.le) (Real.rpow_nonneg hr.positive.le _)
  have hW : 0 ≤ W := mul_nonneg (zero_le_one.trans hKC) hr.positive.le
  have hbound := physical_source_bound D hn hr hc hcC hl hupper hspec e q V hcoh S
    (KU*D.strength^E) B (B*W) hN hB (mul_nonneg hB hW) hU''
    (fun α => (hErr α).1) (fun α => (hErr α).2.1) (fun α => (hErr α).2.2)
  rw [source_chart_divergence D hn hr hscale hc hcC hl hupper hspec e V z hplateau hcoh S]
  exact hbound.trans (accuracy_budget D.strength a KJ KU KC Ci Co _ _ E hr.hb
    hKJ.le hKU.le (zero_le_one.trans hKC) (by positivity) hI hO)

end

end SigmaModel
