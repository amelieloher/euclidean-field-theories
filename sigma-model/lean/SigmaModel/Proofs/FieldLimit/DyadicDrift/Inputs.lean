module

public import SigmaModel.Statements.FieldLimit.DriftPatch
public import SigmaModel.Statements.Drift.Setup
public import SigmaModel.Statements.Lift.Assembly
public import SigmaModel.Statements.Loc.Chain

/-! The hypotheses of `FieldDyadicDrift.Stmt` give its four main inputs at one choice of the
constants, in its own order (L7981–L8055).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Matrix

namespace SigmaModel.FieldDyadicDrift.Inputs

/-- The strength at the level of the cells is at least the strength at `r`. -/
theorem level_strength {n L : ℕ} (hn : 3 ≤ n) (hL : 4 ≤ L) {β r B S : ℝ} (hB1 : 1 ≤ B)
    (hrem : IsRemaining n β r B)
    (hSk : IsRemaining n β ((L : ℝ) ^ fieldLevel L r B) S) : B ≤ S := by
  refine ((logLength_strictMonoOn hn).le_iff_le hrem.2.2.1 hSk.2.2.1).1 ?_
  rw [hSk.2.2.2, hrem.2.2.2]
  have hLr : ((L : ℝ) ^ fieldLevel L r B) ≤ r := by
    have hr1 := hrem.1
    have hmin : 1 ≤ fieldMin r B := le_min hr1 (Real.one_le_rpow hB1 (by norm_num))
    have hminr : fieldMin r B ≤ r := min_le_left _ _
    have hL1 : (1 : ℝ) < L := by exact_mod_cast (by omega : 1 < L)
    have hlog : 0 < Real.log L := Real.log_pos hL1
    have h1 : (fieldLevel L r B : ℝ) ≤ Real.log (r / fieldMin r B) / Real.log L := by
      refine Nat.floor_le (div_nonneg (Real.log_nonneg ?_) hlog.le)
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : (fieldLevel L r B : ℝ) * Real.log L ≤ Real.log r := by
      rw [le_div_iff₀ hlog] at h1
      exact h1.trans (Real.log_le_log (by positivity) (div_le_self (by linarith) hmin))
    rw [← Real.log_le_log_iff (by positivity) (by linarith), Real.log_pow]
    exact h2
  have := Real.log_le_log (by positivity) hLr
  linarith

/-- A larger collar gives a smaller inner square. -/
theorem collar_mono {P s u v : ℕ} (a : Site P P) (h : u ≤ v) :
    square (a + ((v : ZMod P), (v : ZMod P))) (s - 2 * v) ⊆
      square (a + ((u : ZMod P), (u : ZMod P))) (s - 2 * u) := by
  intro x hx
  simp only [square, Finset.mem_image, Finset.mem_product, Finset.mem_range] at hx ⊢
  obtain ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩ := hx
  simp only at hi hj
  refine ⟨(v - u + i, v - u + j), ⟨by simp only; omega, by simp only; omega⟩, ?_⟩
  have e : ((v : ℕ) : ZMod P) = (u : ZMod P) + ((v - u : ℕ) : ZMod P) := by
    rw [← Nat.cast_add]; congr 1; omega
  ext
  · simp only [Prod.fst_add, Nat.cast_add, e]; ring
  · simp only [Prod.snd_add, Nat.cast_add, e]; ring

theorem long_congr {a a' : ℕ} [NeZero a] [NeZero a'] (h : a = a') {v : ℝ}
    (hl : (Periods.square a a).Long v) : (Periods.square a' a').Long v := by
  subst h; exact hl

theorem dyadic_inputs (hLift : FieldLiftLocal.Stmt) (hErr : LiftProductError.Stmt)
    (hScore : FieldKineticScore.Stmt) (hObs : FieldObservedAverage.Stmt) :
  ∀ n : ℕ, 3 ≤ n → ∀ φ : ℝ → ℝ, IsBump φ →
    ∀ (Ag : ℕ → ℝ) (F : FormClass) (cg cs Cst : ℝ), 0 < cg → 0 < cs → 0 < Cst →
    ∃ L₀ : ℕ, 4 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
    ∀ (K : StepRules) (A : ℝ) (σ : ℕ → ℕ → ℝ), 0 < A → LocRegularRules K φ L Ag A σ →
    ∀ (κ : ℕ → Lattice → ℝ) (Cf : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
    ∀ P Dlog M₀ : ℝ, 1000 ≤ P → 0 < M₀ → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H ≥ H₀,
    ∀ (d : ℕ → ℕ) (c₁ C₁ : ℝ), 0 < c₁ → c₁ ≤ C₁ →
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c ≥ c₀, ∀ (ρ : ℝ → ℝ) (ζ h : E2 → ℝ),
      IsMobMollifier ρ → IsFieldCutoff ζ → IsAnchorWeight h →
    ∀ p : ℝ, 2 < p → ∃ (Mscore : ℝ) (q : ℝ≥0) (Jmin : ℕ), 0 < Mscore ∧ 1 ≤ q ∧
    ∀ Jorder ≥ Jmin, ∀ (Cjet : ℕ → ℝ) (Cs : ℝ), 0 < Cs →
    ∃ C P₀ : ℝ, 0 < C ∧ 0 < P₀ ∧ ∀ Pper ≥ P₀, ∃ B₀ : ℝ, 1 < B₀ ∧
    ∀ (β r B : ℝ) (b S : ℕ → ℝ) (Y : ℕ → BulkPart ℝ n)
      (J : ℕ) (T : ℕ → ℕ) [∀ j, NeZero (T j)],
    let s : StepScales n := ⟨L, H, P, Dlog, gridTop n L H β⟩
    RegularSetup φ K s Ag F cg cs Cst A σ β M₀ b S Y κ Cf O ε →
    IsRemaining n β r B → B₀ ≤ B →
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let X := rectChain T T
    LiftRegularHistory (L := L) K H P Dlog A M₀ β Pper s b S Y T T J k →
    ∀ D : ℕ → LiftStepData n L,
      LiftProductFamily D K φ Ag F σ A d c₁ C₁ Jorder k Cjet b κ Cf →
      (∀ i < k, SpinScoreLe K X β b i (D i).localAction q (Cs * (b i) ^ (-Mscore))) →
    ∀ (o : Lattice) (a : Site (T 0) (T 0)) (j : ℕ), B₀ ≤ S j →
      LocMarginAt L s.N k j (T 0) (T 0) (S k) Pper →
    let pad : ℕ := L ^ k * (20 + ⌈C * Real.log (2 + S k) ^ 18⌉₊)
    (∀ z : Lattice, Bg.latticeRadius z ≤ 4 * m ^ 2 →
      square (fieldCorner (T 0) (T 0) (L ^ k) (o + z)) (L ^ k) ⊆
        square (a + ((pad : ZMod (T 0)), (pad : ZMod (T 0)))) (L ^ j - 2 * pad)) →
    -- the lifted rotation, from `FieldLiftLocal.Stmt`
    ((∀ (f : E2 → ℝ) (u : Amb n), ContDiff ℝ 4 f → fieldJet 4 f < (⊤ : ℝ≥0∞) → ‖u‖ = 1 →
      let Q := square a (L ^ j)
      let w := fieldWeight m⁻¹ (fieldLocalize ζ h m f)
      let R := X.fieldRotation (J := k) ⟨k, Nat.lt_succ_self k⟩ o w u
      let U := X.pointLifted K.grid b (fun q => X.pointLiftedArray D q 0 k (Nat.zero_le _)) R
      let shift := fieldCorner (T 0) (T 0) (L ^ k) o
      let G := fun q : Site (T 0) (T 0) → Amb n =>
        inner ℝ u (fieldSmoothAmbient (L := L) ρ c S k m ζ h f (fun x => q (shift + x)))
      (∀ z, w z ≠ 0 → Bg.latticeRadius z ≤ 4 * m ^ 2) →
      let μ := torusLaw β (T 0) (T 0) n
      (∀ q x, x ∉ Q → U q x = 0) ∧
      eLpNorm (fun η => ‖Real.sqrt (pointTime β r) • FormCalc.boxCls β Q (fieldGradient G) η -
        (m / ((L : ℝ) ^ k * Real.sqrt (S k / β))) •
          pointProjection β Q (fun q => FormCalc.oneArr fun x i => U q x i) η‖)
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C / m) * fieldJet 4 f) ∧
    -- the transport error at accuracy four, from `LiftProductError.Stmt`
    (∀ (i : Fin J) (l : ℕ) (_hil : i.val < l), l ≤ k → ∀ α : LiftLabel (X.Grp l) n,
      let v := fun z => X.liftHistoryProduct D (i.val + 1) (l - (i.val + 1)) z *ᵥ
        cast (congrArg (fun j => LiftLabel (X.Grp j) n → ℝ)
          (show l = i.val + 1 + (l - (i.val + 1)) by omega)) (Pi.single α 1)
      let e := X.liftHistoryError D K.grid b β i v
      let ν := X.locHistoryLaw (n := n) K.grid b β J
      MemLp e (ENNReal.ofReal p) ν ∧
        eLpNorm e (ENNReal.ofReal p) ν ≤ ENNReal.ofReal (C * (S i) ^ (-4 : ℝ))) ∧
    -- the tower of the same sides through level `k`
    (∀ i ≤ k, towerSide L (T k) k i = T i) ∧
    let T' := towerSide L (T k) k
    let X' := rectChain T' T'
    -- the score, from `FieldKineticScore.Stmt`
    (∀ (z : Lattice),
      let μ := X'.locMarginal (n := n) K.grid b β k
      eLpNorm (fun q => X'.fieldScore K.grid b β k ((X'.per k).proj z) q -
        S k • ∑' v, κ k v • (q ((X'.per k).proj (z + v)) : Amb n))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C) ∧
    -- the averaged observation, from `FieldObservedAverage.Stmt`
    (∀ (o : Lattice) (w : Lattice →₀ ℝ),
      Set.InjOn (fun z => (X'.per k).proj (o + z)) w.support →
      let V := X'.fieldObserved ⟨k, Nat.lt_succ_self k⟩ o
      let μ := X'.locHistoryLaw (n := n) K.grid b β k
      let y := fun q : X'.LocHistory k n => ∑ z ∈ w.support,
        w z • mobDirection (L := L) ρ c S k
          (ambient (mobCellSpins (s := L ^ k) (fieldCorner (T' 0) (T' 0) (L ^ k) (o + z)) (q 0)))
      eLpNorm (fun q => Real.sqrt (S k) • (y q -
        ∑ z ∈ w.support, w z • ∑' v, fieldAveragePred K.grid Cf L k v • V q (z + v)))
        (ENNReal.ofReal p) μ ≤ ENNReal.ofReal
          (C * (Real.sqrt (∑ z ∈ w.support, w z ^ 2) +
            (Real.sqrt (S k))⁻¹ * ∑ z ∈ w.support, |w z|)))) := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₁, hL₁, hLift⟩ := hLift n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₂, hErr⟩ := hErr n hn φ Ag F hφ
  obtain ⟨L₃, hL₃, hScore⟩ := hScore n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨L₄, hL₄, hObs⟩ := hObs n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  refine ⟨max (max L₁ L₂) (max L₃ L₄),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L _ hL hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  have l1 : L₁ ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have l2 : L₂ ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have l3 : L₃ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have l4 : L₄ ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL4 : 4 ≤ L := hL₁.trans l1
  obtain ⟨H₁, hH₁, hLift⟩ := hLift L l1 hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  obtain ⟨H₃, hH₃, hScore⟩ := hScore L l3 hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  obtain ⟨H₄, hH₄, hObs⟩ := hObs L l4 hd K A σ hA hr κ Cf O ε P Dlog M₀ hP hM
  refine ⟨max H₁ (max H₃ H₄), hH₁.trans (le_max_left _ _), fun H hH d c₁ C₁ hc₁ hcC => ?_⟩
  have h1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have h3 : H₃ ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have h4 : H₄ ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  obtain ⟨c₂, hc₂, hLift⟩ := hLift H h1 d c₁ C₁ hc₁ hcC
  obtain ⟨c₄, hc₄, hObs⟩ := hObs H h4
  refine ⟨max c₂ c₄, lt_max_of_lt_left hc₂, fun c hc ρ ζ h hρ hζ hh p hp => ?_⟩
  obtain ⟨J₁, hLift⟩ := hLift c ((le_max_left _ _).trans hc) ρ ζ h hρ hζ hh p hp
  obtain ⟨Ms, J₂, q, hMs, hq, hErr⟩ := hErr L (by omega) l2 hd K A σ d c₁ C₁ hr
    (fun x hx => (hr.2.2.2.2.2 0 x hx).1) hc₁ hcC P Dlog H M₀ hP (hH₁.trans h1) hM p 4 hp.le
    (by norm_num)
  obtain ⟨C₃, P₃, hC₃, hP₃, hScore⟩ := hScore H h3 p hp.le
  obtain ⟨C₄, P₄, hC₄, hP₄, hObs⟩ := hObs c ((le_max_right _ _).trans hc) ρ hρ p hp.le
  refine ⟨Ms, q, max J₁ J₂, hMs, hq, fun Jorder hJ Cjet Cs hCs => ?_⟩
  obtain ⟨Cl, P₁, hCl, hP₁, hLift⟩ := hLift Jorder ((le_max_left _ _).trans hJ) Cjet
  obtain ⟨Ke, P₂, hKe, hP₂, hErr⟩ := hErr Jorder ((le_max_right _ _).trans hJ) Cjet Cs hCs
  refine ⟨Cl + Ke + C₃ + C₄, max (max P₁ P₂) (max P₃ P₄), by positivity,
    lt_max_of_lt_left (lt_max_of_lt_left hP₁), fun Pper hPp => ?_⟩
  obtain ⟨B₁, hB₁, hLift⟩ := hLift Pper (((le_max_left _ _).trans (le_max_left _ _)).trans hPp)
  obtain ⟨B₂, hB₂, hErr⟩ := hErr Pper (((le_max_right _ _).trans (le_max_left _ _)).trans hPp)
  obtain ⟨B₃, hB₃, hScore⟩ := hScore Pper (((le_max_left _ _).trans (le_max_right _ _)).trans hPp)
  obtain ⟨B₄, hB₄, hObs⟩ := hObs Pper (((le_max_right _ _).trans (le_max_right _ _)).trans hPp)
  refine ⟨max (max B₁ B₂) (max B₃ B₄), lt_max_of_lt_left (lt_max_of_lt_left hB₁), ?_⟩
  intro β r B b S Y J T _ s hs hrem hB k m X hist D hfam hscore o a j hSj hmj pad hcells
  have b1 : B₁ ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB
  have b2 : B₂ ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB
  have b3 : B₃ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans hB
  have b4 : B₄ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans hB
  have hkN : k ≤ s.N := hmj.1.le.trans hmj.2.1
  have hkJ : k < J := hist.2.2.2.2.1
  have hBk : B ≤ S k := level_strength hn hL4 (hB₁.le.trans b1) hrem (hs.strength k hkN).2.1
  have hm : 0 < m := div_pos (by linarith [hrem.1])
    (pow_pos (by exact_mod_cast (by omega : 0 < L)) _)
  have hC1 : Cl ≤ Cl + Ke + C₃ + C₄ := by linarith
  have hC2 : Ke ≤ Cl + Ke + C₃ + C₄ := by linarith
  have hC3 : C₃ ≤ Cl + Ke + C₃ + C₄ := by linarith
  have hC4 : C₄ ≤ Cl + Ke + C₃ + C₄ := by linarith
  have hlog : 0 ≤ Real.log (2 + S k) ^ 18 := Even.pow_nonneg (by decide) _
  have hpad : L ^ k * (20 + ⌈Cl * Real.log (2 + S k) ^ 18⌉₊) ≤ pad :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right hC1 hlog)) _)
  have hcompat : (rectChain T T).IsCompatible (fun _ => ordinaryGrid φ L) J := by
    have h := hist.2.1.compatible
    rw [hs.grid] at h
    exact h
  have hside := rectChain_sides φ L T T J hcompat
  have htow : ∀ i ≤ k, towerSide L (T k) k i = T i :=
    towerSide_of_chain L T k fun i hi => (hside i (hi.trans hkJ)).1
  have hadm : (rectChain (towerSide L (T k) k) (towerSide L (T k) k)).IsAdmitted K.grid s A k := by
    refine ⟨hkN, ?_, fun i hi => long_congr (htow i hi).symm (hist.2.1.long i (hi.trans hkJ.le))⟩
    rw [hs.grid]
    exact rectChain_isCompatible φ L _ _ k (fun _ hi => towerSide_eq_mul L (T k) hi)
      fun _ hi => towerSide_eq_mul L (T k) hi
  have hmar : LocMargin L s.N k (towerSide L (T k) k 0) (towerSide L (T k) k 0) (S k) Pper :=
    ⟨j, by rw [htow 0 (Nat.zero_le _)]; exact hmj⟩
  refine ⟨?_, ?_, htow, ?_, ?_⟩
  · intro f u hf hjet hu Q w R U shift G hw μ
    have h := hLift β r B b S Y J T hs hrem b1 hist D hfam o a j
      ((le_max_left _ _).trans ((le_max_left _ _).trans hSj)) hmj f u hf hjet hu
      (fun z hz => (hcells z (hw z hz)).trans (collar_mono a hpad))
    refine ⟨h.1, h.2.trans (mul_le_mul_left ?_ _)⟩
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC1 hm.le)
  · intro i l hil hl α
    have h := hErr s β b S Y κ Cf J k T T hs.form hs.base hs.tower hist (b2.trans hBk) D hfam
      hscore i l hil hl α
    have hSi : 0 ≤ S i := by
      have h0 := (hs.strength i (i.2.le.trans hist.2.1.le)).2.1.2.2.1
      exact le_trans (by positivity) h0
    exact ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hSi _)))⟩
  · intro z
    exact (hScore β b S Y hs k (T k) hkN (b3.trans hBk) hadm hmar z).trans
      (ENNReal.ofReal_le_ofReal hC3)
  · intro o w hw
    refine (hObs β b S Y hs k (T k) hkN (b4.trans hBk) hadm hmar o w hw).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC4 ?_))
    have : 0 ≤ ∑ z ∈ w.support, |w z| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    positivity



end SigmaModel.FieldDyadicDrift.Inputs
