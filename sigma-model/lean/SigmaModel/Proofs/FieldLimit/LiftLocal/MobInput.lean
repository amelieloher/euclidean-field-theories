module

public import SigmaModel.Proofs.FieldLimit.LiftLocal.RegularBounds
public import SigmaModel.Proofs.FieldLimit.LiftLocal.ObservedBound
public import SigmaModel.Proofs.Cost.FactorTwo.Closed.CostTraceRate
public import SigmaModel.Proofs.Mob.DirectionGram.Closed.MobDirectionGram
public import SigmaModel.Proofs.Mob.Closeness.Closed.MobDirectionCloseness
public import SigmaModel.Proofs.Mob.MeanCloseness.Closed.MobMeanCloseness
public import SigmaModel.Proofs.Mob.Nested.Closed.MobObservedDirection
public import SigmaModel.Proofs.Mob.Normalizer.Direction

/-! FieldLiftLocal, L8014–L8023: prepare the smoothed direction and trace
inputs and the observed-spin estimate on the same comparison history. -/

public section

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace SigmaModel.FieldLiftLocalAux

open CostLiftOne

/-- The common cell and observed-spin estimates used in the residual. -/
structure FieldMobData (n L J k : ℕ) (hk : k ≤ J) [NeZero L] (T : ℕ → ℕ) [∀ i, NeZero (T i)]
    (φ : ℝ → ℝ) (b S : ℕ → ℝ) (β p c D : ℝ) (ρ : ℝ → ℝ) : Prop where
  hpos : 0 < (L : ℝ)^k*S k^(-(1:ℝ))
  smooth : ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S k)
  direction : ∀ a : Site (T 0) (T 0), MobCostDirectionBounds (n := n) (L := L) ρ c β S k a
    (2*p) (D*S k^(-(1/3 : ℝ)))
  trace : ∀ a : Site (T 0) (T 0), MobTraceEnvelope (n := n) β (S k) a (L^k)
    ((L : ℝ)^k*S k^(-(1:ℝ))) (2*p) (D*S k^(-(1/3 : ℝ)))
  observed : ∀ z : Lattice, eLpNorm (fun q : (rectChain T T).LocHistory J n =>
    (q ⟨k,by omega⟩ (((rectChain T T).per k).proj z) : Amb n) -
      meanDir (q 0) (square (fieldCorner (T 0) (T 0) (L^k) z) (L^k)))
    (ENNReal.ofReal (2*p)) ((rectChain T T).locHistoryLaw (fun _ => ordinaryGrid φ L) b β J) ≤
      ENNReal.ofReal (D/Real.sqrt (S k))

/-- Select direction, trace and observation constants before the comparison period. -/
theorem mob_inputs (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ)
    (hcg : 0 < cg) (hcs : 0 < cs) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P Dlog M₀ : ℝ, 1000 ≤ P → 0 < M₀ →
    ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∃ c₀ > (0 : ℝ), ∀ c ≥ c₀, ∀ ρ : ℝ → ℝ, IsMobMollifier ρ →
    ∀ p : ℝ, 2 < p → ∃ D P₀ : ℝ, 0 ≤ D ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
      ∀ (β : ℝ) (b S : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J k : ℕ) (_hk : k < J) (T : ℕ → ℕ) [∀ i, NeZero (T i)],
      let s : StepScales n := ⟨L,H,P,Dlog,gridTop n L H β⟩
      RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b S Y κ Cf O ε →
      B₀ ≤ S k →
      LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
      ∀ j : ℕ, LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
      FieldMobData n L J k _hk.le T φ b S β p c D ρ := by
  obtain ⟨L₃,_,hRate⟩ := CostTraceRate.proof n hn
  obtain ⟨L₄,_,hGram⟩ := MobDirectionGram.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₅,_,hDir⟩ := MobDirectionCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₆,_,hMean⟩ := MobMeanCloseness.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₈,_,hObs⟩ := MobObservedDirection.proof n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨3+L₃+L₄+L₅+L₆+L₈,by omega,?_⟩
  intro L _ hL hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  have hL₂ : 2 ≤ L := by omega
  obtain ⟨H₃,hH₃,hRate⟩ := hRate L (by omega) hd
  obtain ⟨H₄,hH₄,hGram⟩ := hGram L (by omega) hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  obtain ⟨H₅,hH₅,hDir⟩ := hDir L (by omega) hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  obtain ⟨H₆,hH₆,hMean⟩ := hMean L (by omega) hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  obtain ⟨H₈,hH₈,hObs⟩ := hObs L (by omega) hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  refine ⟨2+H₃+H₄+H₅+H₆+H₈,by linarith,?_⟩
  intro H hH
  have hH' : 2 ≤ H := by linarith
  obtain ⟨c₄,hc₄,hGram⟩ := hGram H (by linarith)
  obtain ⟨c₅,hc₅,hDir⟩ := hDir H (by linarith)
  refine ⟨max c₄ c₅,lt_max_of_lt_left hc₄,?_⟩
  intro c hc ρ hρ p hp
  have hc' := hc₄.trans_le ((le_max_left _ _).trans hc)
  obtain ⟨Ct,B₃,hCt,hB₃,hRate⟩ := hRate H (by linarith) (2*p) 1 (by linarith) le_rfl
  obtain ⟨C₄,P₄,hC₄,hP₄,hGram⟩ := hGram c ((le_max_left _ _).trans hc) ρ hρ
    (2*p) (by linarith)
  obtain ⟨C₅,P₅,hC₅,hP₅,hDir⟩ := hDir c ((le_max_right _ _).trans hc) ρ hρ
    (2*p) 1 (by linarith) one_pos
  obtain ⟨C₆,P₆,hC₆,hP₆,hMean⟩ := hMean H (by linarith) (2*p) (by linarith)
  obtain ⟨C₈,P₈,hC₈,hP₈,hObs⟩ := hObs H (by linarith) (2*p) (by linarith)
  let Dc := Ct+C₄+C₅+C₆+C₈
  have hDc : 0 ≤ Dc := by dsimp [Dc]; positivity
  obtain ⟨Bsmall,hBsmall,hsmall⟩ := MobWeakPeriod.smoothThreshold c hc'
  refine ⟨Dc,1+P₄+P₅+P₆+P₈,hDc,by positivity,?_⟩
  intro Pper hPper
  obtain ⟨B₄,hB₄,hGram⟩ := hGram Pper (by linarith)
  obtain ⟨B₅,hB₅,hDir⟩ := hDir Pper (by linarith)
  obtain ⟨B₆,hB₆,hMean⟩ := hMean Pper (by linarith)
  obtain ⟨B₈,hB₈,hObs⟩ := hObs Pper (by linarith)
  let B₀ := 2+B₃+B₄+B₅+B₆+B₈+Bsmall
  have hB₀ : 1 < B₀ := by dsimp [B₀]; linarith
  refine ⟨B₀,hB₀,?_⟩
  intro β b S Y J k hkJ T _ s hs hSk0 hist j hmar
  have hkN : k ≤ s.N := hmar.1.le.trans hmar.2.1
  have hβ : 0 < β := by linarith [hs.beta_ge,hH']
  have hSk : 1 ≤ S k := hB₀.le.trans hSk0
  have hc : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J := by
    rw [← hs.grid]; exact hist.2.1.compatible
  have hreg := regular_history_steps hn hL₂ hr hH' hist
  have hreg' : ∀ i < J, (ordinaryGrid φ L).IsRegular Ag ∧ 0 < b i := by
    rw [hs.grid] at hreg; exact hreg
  have ht : 3 ≤ T 0 := hist.2.2.1
  have win := window_of_margin hL₂ hmar ht
  have hsm := (MobDirectionSmooth.proof n L hL₂ ρ hρ c hc' S k (fun i hi => by
    have hs' := MobWeakPeriod.earlierRemaining hn hL₂ hi
      (hs.strength i (hi.trans hkN)).2.1 (hs.strength k hkN).2.1
    have hb : Bsmall ≤ S i := by dsimp [B₀] at hSk0; linarith
    exact ⟨hBsmall.trans_le hb,hsmall _ hb⟩))
  have hdir a := hDir β b S Y hs k (by dsimp [B₀] at hSk0; linarith) (T 0) (T 0) win a
  have hmean a := hMean β b S Y hs k (by dsimp [B₀] at hSk0; linarith) (T 0) (T 0) win a
  have hgram a := hGram β b S Y hs k (by dsimp [B₀] at hSk0; linarith) (T 0) (T 0) win a
  have htrace a := hRate β hs.beta_ge k hkN (S k) (hs.strength k hkN).2.1
    (by dsimp [B₀] at hSk0; linarith) (T 0) ht
    ((pow_dvd_pow L hmar.1.le).trans hmar.2.2.1) a
  have hcell a := cell_direction_bounds hn β (2*p) hβ (by linarith) ρ c S hSk a
    C₅ C₆ C₄ Ct Dc (by dsimp [Dc]; linarith) hC₅ hC₆ hC₄ hCt
    hsm.1 (fun g q => (hsm.2 q).2 g) (hdir a) (hmean a).2 (hgram a) (htrace a)
  have htow : ∀ i ≤ k, towerSide L (T k) k i = T i :=
    towerSide_of_chain L T k (fun i hi => (rectChain_sides φ L T T J hc i (hi.trans hkJ)).1)
  have hwin : MobRectWindow L s.N k (towerSide L (T k) k 0) (towerSide L (T k) k 0)
      (S k) Pper := by rw [htow 0 (Nat.zero_le _)]; exact win
  have hObs' := hObs β b S Y hs k hkN
    (by dsimp [B₀] at hSk0; linarith) (T k) (T k) hwin
  rw [hs.grid] at hObs'
  have hDc8 : C₈ ≤ Dc := by dsimp [Dc]; linarith
  have hObs'' z := (observed_bound hn (fun _ => ordinaryGrid φ L) b Ag β (2*p)
    (C₈/Real.sqrt (S k)) hkJ.le hc hreg' hc hObs' z).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hDc8
        (Real.sqrt_nonneg _)))
  exact ⟨mul_pos (pow_pos (by exact_mod_cast NeZero.pos L) _)
    (Real.rpow_pos_of_pos (by linarith) _), hsm.1, fun a => (hcell a).1,
    fun a => (hcell a).2, hObs''⟩

end SigmaModel.FieldLiftLocalAux
