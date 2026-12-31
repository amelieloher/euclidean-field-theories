module

public import SigmaModel.Proofs.Lift.Chords.Window
public import SigmaModel.Proofs.Lift.Chords.Scales
public import SigmaModel.Proofs.Loc.Chords.Closed.LocChords
public import SigmaModel.Proofs.Cost.AngleChord.Extension
public import SigmaModel.Proofs.Tools.Chain.Setup
public import SigmaModel.Proofs.Lift.Chords.Cutoff
public import SigmaModel.Proofs.Loc.History.Marginals

/-! Chord tails on a history under the margin, L4058–L4063.
The extension and restriction arguments adapt Lift/Chords/Lag.lean in this repository. -/

public section

open MeasureTheory
open scoped ENNReal
namespace SigmaModel.LiftErrorApproxProof

open LiftChordProof

theorem extend_history {n L : ℕ} [NeZero L] (hn : 3 ≤ n) (hL : 3 ≤ L)
    (hdy : IsDyadic L) {φ : ℝ → ℝ} {K : StepRules}
    (hgrid : K.grid = fun _ => ordinaryGrid φ L)
    (C_L P Dlog H M₀ : ℝ) (hH : 2 ≤ H) (hM : 0 ≤ M₀)
    (D : ℕ) (C₁ Pper : ℝ) (hC₁ : 0 < C₁) (hPper : (D : ℝ) + 5 < Pper) :
    ∃ Bext : ℝ, 1 < Bext ∧
      ∀ (s : StepScales n) (β : ℝ) (b B : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
        (J m₀ : ℕ) (t w : ℕ → ℕ) [∀ l, NeZero (t l)] [∀ l, NeZero (w l)],
        LiftRegularHistory (L := L) K H P Dlog C_L M₀ β Pper s b B Y t w J m₀ →
        Bext ≤ B m₀ →
        let t' := CostAngleChord.extendSide (t 0) L
        let w' := CostAngleChord.extendSide (w 0) L
        ∃ J',
          (∀ k ≤ m₀, k + locLag C₁ (b k) + 2 ≤ J') ∧
          (rectChain t' w').IsAdmitted K.grid s C_L J' ∧
          (∀ k < J', LocDerivativeSides D (t' k) (w' k) (b k)) ∧
          ∀ k ≤ min J J', t k = t' k ∧ w k = w' k := by
  obtain ⟨Bext, hBext, ext⟩ := LocPrefixExtension.proof n L hn (by omega) (max C_L 3)
    (le_max_right ..) P Dlog M₀ H hM hH (D + 2 : ℕ) C₁ (by positivity) hC₁
    Pper (by push_cast; linarith)
  refine ⟨Bext, hBext, ?_⟩
  intro s β b B Y J m₀ t w _ _ history hB t' w'
  have hsc := history.1
  have had := history.2.1
  obtain ⟨j, _, margin⟩ := history.2.2.2.2.2.1
  have hsN : s.N = gridTop n L H β := congrArg StepScales.N hsc.1
  obtain ⟨J', hJ', hlag, hlong⟩ := ext β hsc.2.1 B b
    (fun k hk => (hsc.2.2.2 k (by omega)).2) m₀ j (t 0) (w 0)
    history.2.2.1 history.2.2.2.1 hB (by simpa only [hsN] using margin)
  obtain ⟨had', hside⟩ := CostAngleChord.extension_admitted hL hdy
    (NeZero.pos (t 0)) (NeZero.pos (w 0)) φ (hJ'.trans margin.2.1)
    (max C_L 3) (D + 2 : ℕ) D rfl hJ' margin.2.2.1 margin.2.2.2.1 b
    (by simpa only [← hsc.1] using hlong)
  have had'₀ : (rectChain t' w').IsAdmitted K.grid s C_L J' := by
    rw [hgrid]
    exact ⟨had'.le, had'.compatible, fun k hk => (had'.long k hk).mono
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))⟩
  have hsides := rectChain_sides φ L t w J (by rw [← hgrid]; exact had.compatible)
  refine ⟨J', hlag, had'₀, hside, ?_⟩
  intro k hk
  exact ⟨(CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).1)
      (by omega : k ≤ J)).symm,
    (CostAngleChord.extendSide_congr (by omega) (fun v hv => (hsides v hv).2)
      (by omega : k ≤ J)).symm⟩

/-- Strict chord tests may be used for the measurable good event, with room to spare
from the tail at one third of the logarithm. -/
theorem strict_good_open {n : ℕ} (X : TorusChain) (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S : Finset (X.Grp (i + 1))) (V : Config (X.Grp (i + 1)) n) :
    IsOpen {q : Config (X.Grp i) n |
      ∀ e, X.liftPatchChords g b b' i S q V e < Real.log b} := by
  let E := EdgeOf (X.Grp i) ⊕ EdgeOf (X.Grp (i+1)) ⊕ X.Grp i
  let d (e : E) (q : Config (X.Grp i) n) := X.liftPatchChords g b b' i S q V e
  have hd (e : E) : Continuous (d e) := by
    let pr (q : Config (X.Grp i) n) := (q,V)
    have hp : Continuous pr := continuous_id.prodMk continuous_const
    have hc := patchChord_continuous (n := n) X g b b' i S e
    have hcomp := hc.comp hp
    simpa only [d, pr, Function.comp_def] using hcomp
  change IsOpen {q | ∀ e : E, d e q < Real.log b}
  rw [show {q | ∀ e : E, d e q < Real.log b} =
      ⋂ e : E, {q | d e q < Real.log b} by ext; simp]
  exact isOpen_iInter_of_finite (fun e : E => isOpen_lt (hd e) continuous_const)

theorem strict_good_measurable {n : ℕ} (X : TorusChain) (g : StepGrid) (b b' : ℝ) (i : ℕ)
    (S : Finset (X.Grp (i + 1))) :
    MeasurableSet {p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n |
      ∀ e, X.liftPatchChords g b b' i S p.1 p.2 e < Real.log b} := by
  rw [show {p : Config (X.Grp i) n × Config (X.Grp (i + 1)) n |
      ∀ e, X.liftPatchChords g b b' i S p.1 p.2 e < Real.log b} =
      ⋂ e, {p | X.liftPatchChords g b b' i S p.1 p.2 e < Real.log b} by ext; simp]
  exact MeasurableSet.iInter fun e =>
    measurableSet_lt (patchChord_continuous X g b b' i S e).measurable measurable_const

/-- The single-chord tail on every input level up through the margin. The side
bound follows from the same extension, even if the original history is shorter. -/
theorem history_chord_tails (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (Ag : ℕ → ℝ)
    (F : FormClass) :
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
          μ {q | Real.log (b k) / 3 < |locChord K.grid b k e q|} ≤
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
  obtain ⟨c',C',bA,hc',hC',hbA,tail,_⟩ := LocChords.proof.2 c Kc hc hKc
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
  apply tail (X.LocHistory J n) μ (b k) (locChord K.grid b k e) hb₂
    (locChord_measurable K.grid b k e)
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
  exact hmoment

end SigmaModel.LiftErrorApproxProof
