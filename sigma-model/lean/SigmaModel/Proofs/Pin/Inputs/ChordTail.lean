module

public import SigmaModel.Proofs.Lift.ErrorApprox.Tail

/-! Chord tails with a fixed multiplicative threshold adjustment for L4621.
The history extension and weighted moment argument adapt Lift/ErrorApprox/Tail.lean
in this repository. -/

public section

namespace SigmaModel.PinInputs

open MeasureTheory LiftChordProof LiftErrorApproxProof
open scoped ENNReal

/-- Scaling the observable in a nonnegative weighted moment. -/
theorem locMoment_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℝ)
    (hp : 0 < p) (c : ℝ) (hc : 0 ≤ c) (W Y : Ω → ℝ) :
    locMoment μ p W (fun q => c*Y q) = ENNReal.ofReal c * locMoment μ p W Y := by
  unfold locMoment
  have he : (fun q => ENNReal.ofReal (W q) * ENNReal.ofReal |c*Y q| ^ p) =
      fun q => (ENNReal.ofReal c)^p * (ENNReal.ofReal (W q) * ENNReal.ofReal |Y q| ^ p) := by
    funext q
    rw [abs_mul, abs_of_nonneg hc, ENNReal.ofReal_mul hc,
      ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    ac_rfl
  rw [he, lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top),
    ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
    mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

theorem history_chord_tails_scaled (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ)
    (F : FormClass) (factor : ℝ) (hfactor : 1 ≤ factor) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (C_L : ℝ) (σpoly : ℕ → ℕ → ℝ),
      LocRegularRules K φ L Ag C_L σpoly →
    ∀ P Dlog H M₀ : ℝ, 1000 ≤ P → 2 ≤ H → 0 < M₀ →
    (∃ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ),
      (∀ k, IsForm F (κ k)) ∧ κ 0 = laplaceForm ∧ IsFreeTower K.grid κ Cf) →
    ∃ c C P₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < P₀ ∧
    ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ l, NeZero (t l)] [∀ l, NeZero (w l)],
      LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
      B₀ ≤ B m₀ →
      let X := rectChain t w
      let μ := X.locHistoryLaw (n := n) K.grid b β J
      ∀ (k : Fin J), k.val ≤ m₀ →
        b k ≤ t k ∧ b k ≤ w k ∧
        ∀ e : LocChord X k,
          μ {q | Real.log (b k) / (3*factor) < |locChord K.grid b k e q|} ≤
            ENNReal.ofReal (C * Real.exp (-c * Real.log (b k) ^ (3/2:ℝ))) := by
  obtain ⟨D, _, weighted⟩ := LocChords.proof.1
  obtain ⟨N, weighted⟩ := weighted n hn φ Ag F
  refine ⟨max 3 N, le_max_left .., ?_⟩
  intro L _ hLN hdy K C_L σpoly hr P Dlog H M₀ hP hH hM hfree
  have hL : 3 ≤ L := (le_max_left ..).trans hLN
  obtain ⟨κ,Cf,hform,hbase,htower⟩ := hfree
  let C₁ := 8 / Real.log 2 + 1
  have hC₁ : 8 / Real.log 2 < C₁ := by dsimp [C₁]; linarith
  have hC₁p : 0 < C₁ := by dsimp [C₁]; positivity
  obtain ⟨c,Kc,b₀,hc,hKc,hb₀,weighted⟩ := weighted L (by omega)
    ((le_max_right ..).trans hLN) hdy K C_L σpoly κ Cf hr hform hbase htower
    P Dlog M₀ hP hM.le C₁ hC₁
  obtain ⟨c',C',bA,hc',hC',hbA,tail,_⟩ := LocChords.proof.2 c (factor*Kc) hc
    (one_le_mul_of_one_le_of_one_le hfactor hKc)
  refine ⟨c',C',(D:ℝ)+6,hc',hC',by positivity,?_⟩
  intro Pper hPper
  obtain ⟨Bext,hBext,ext⟩ := extend_history hn hL hdy hr.2.1
    C_L P Dlog H M₀ hH hM.le D C₁ Pper hC₁p (by linarith)
  let u := max (Real.exp 2) (max b₀ bA)
  let B₀ := max Bext (M₀+u)
  refine ⟨B₀,hBext.trans_le (le_max_left ..),?_⟩
  intro s β b B Y J m₀ t w _ _ history hB X μ
  have hsc := history.1
  have had := history.2.1
  have hprefix := history.2.2.2.2.2.2
  obtain ⟨J',hlag,had',hside,hsame⟩ := ext s β b B Y J m₀ t w history
    ((le_max_left ..).trans hB)
  have hsteps (k : ℕ) (hk : k < s.N) : (K.grid k).IsRegular Ag ∧ 0 < b k := by
    refine ⟨by rw [hr.2.1]; exact hr.1, ?_⟩
    exact zero_lt_one.trans_le (Tools.one_le_strength
      (by simpa only [congrArg StepScales.L hsc.1] using
        Tools.stiffGamma_nonneg hn (show 1 ≤ L by omega))
      (by simpa only [congrArg StepScales.H hsc.1] using hH)
      (hsc.2.2.2 k hk.le).1)
  let : IsProbabilityMeasure μ := (LocHistoryMarginals.proof n hn K.grid Ag b β J X
    had.compatible (fun k hk => hsteps k (hk.trans_le had.le))).1
  intro k hk
  have hb : u ≤ b k := strength_lower hn (by omega : 2 ≤ L) hsc
    (show m₀ ≤ s.N from (Nat.le_of_lt history.2.2.2.2.1).trans had.le)
    hk ((le_max_right ..).trans hB)
  have hb₁ : b₀ ≤ b k := (le_max_left ..).trans ((le_max_right ..).trans hb)
  have hb₂ : bA ≤ b k := (le_max_right ..).trans ((le_max_right ..).trans hb)
  have hlog : 2 ≤ Real.log (b k) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ((le_max_left ..).trans hb))).mpr
      ((le_max_left ..).trans hb)
  have hwin : k.val + locLag C₁ (b k) < J' := by have := hlag k hk; omega
  have hsidek := hside k (by omega)
  have hsamek := hsame k (by omega)
  have hbpos : 1 ≤ b k := by linarith [hb₀]
  have hsideB : b k ≤ (b k) ^ (D+2) := by
    simpa using pow_le_pow_right₀ hbpos (show 1 ≤ D+2 by omega)
  refine ⟨hsideB.trans (by rw [hsamek.1]; exact hsidek.2.2.1),
    hsideB.trans (by rw [hsamek.2]; exact hsidek.2.2.2),?_⟩
  intro e
  have hfactor' : 0 < factor := zero_lt_one.trans_le hfactor
  have he : {q : X.LocHistory J n | Real.log (b k) / (3*factor) < |locChord K.grid b k e q|} =
      {q | Real.log (b k) / 3 < |factor*locChord K.grid b k e q|} := by
    ext q
    simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos hfactor', mul_comm factor]
    rw [div_mul_eq_div_div, div_lt_iff₀ hfactor']
  rw [he]
  apply tail (X.LocHistory J n) μ (b k) (fun q => factor*locChord K.grid b k e q) hb₂
    (measurable_const.mul (locChord_measurable K.grid b k e))
  intro p heven hp hplog
  let W : X.LocHistory J n → ℝ := fun _ => 1
  have hW : X.IsLocFuture (k.val+locLag C₁ (b k)) W := ⟨measurable_const,fun _ _ _ => rfl⟩
  have hWmem : MemLp W 2 μ := memLp_const 1
  have hmoment := window_on_history hn had had' hside hsame hsteps k
    (locLag C₁ (b k)) (k.val+locLag C₁ (b k)) hwin p
    (ENNReal.ofReal (Kc * Real.sqrt p))
    (ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b k)^8 / p))) (by
      intro N T U _ _ XN hadN hkN hlagN hsideN μN W' hW' hWmem' hWpos'
      exact weighted H hH s β b B Y N T U hsc hadN ((hprefix N hadN.le).2 _ hadN)
        ⟨k.val,hkN⟩ hb₁ (lag_pos hC₁p hlog) hlagN hsideN W' hW' hWmem' hWpos'
        p heven hp hplog) W hW hWmem (.of_forall fun _ => by norm_num [W]) e
  change locMoment μ p W (locChord K.grid b k e) ≤
    ENNReal.ofReal (Kc * Real.sqrt p) * locMoment μ p W (fun _ => 1) +
      ENNReal.ofReal (Kc * Real.exp (-c * Real.log (b k)^8 / p)) * eLpNorm W 2 μ ^ (p:ℝ)⁻¹
    at hmoment
  have hWnorm : eLpNorm W 2 μ = 1 := by
    rw [show W = fun _ => (1:ℝ) by rfl, eLpNorm_const _ (by norm_num) (NeZero.ne μ)]
    simp
  have hWmom : locMoment μ p W (fun _ => 1) = 1 := by simp [W,locMoment]
  rw [hWnorm,hWmom,ENNReal.one_rpow,mul_one,mul_one,
    ← ENNReal.ofReal_add (by positivity : 0 ≤ Kc * Real.sqrt p)
    (by positivity : 0 ≤ Kc * Real.exp (-c * Real.log (b k)^8 / p))] at hmoment
  have he' : locMoment μ (p:ℝ) (fun _ => 1)
      (fun q => factor*locChord K.grid b k e q) =
      ENNReal.ofReal factor * locMoment μ (p:ℝ) (fun _ => 1) (locChord K.grid b k e) := by
    exact locMoment_scale μ (p : ℝ) (by positivity) factor hfactor'.le _ _
  rw [he', show factor*Kc*Real.sqrt p + factor*Kc*Real.exp (-c*Real.log (b k)^8/p) =
    factor*(Kc*Real.sqrt p + Kc*Real.exp (-c*Real.log (b k)^8/p)) by ring,
    ENNReal.ofReal_mul hfactor'.le]
  exact mul_le_mul' le_rfl hmoment

end SigmaModel.PinInputs
