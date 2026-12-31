module

public import SigmaModel.Statements.Count.Runs
public import SigmaModel.Statements.Count.Kernels
public import SigmaModel.Statements.Count.FiniteDepth

/-! # Assembly of p.count.rotation/terminal (L7094–L7108) -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SigmaModel

private theorem atLevel_reindex {n : ℕ} {G : Type} [AddCommGroup G] (e : CountRemainder n G)
    (U : Periods G) (s : StepScales n) {i j : ℕ} (h : s.N - i = j) :
    e.atLevel U s i 7 32 = e.atLevel U ⟨s.L, s.H, s.P, s.D, j⟩ 0 7 32 := by
  simp [CountRemainder.atLevel, StepScales.M, StepScales.u, StepScales.δ, StepScales.ω, h]

private theorem countRun_close {n L : ℕ} {T V : CountTower} {Cl : StepClass}
    {all : CountUpdateAll n} {φ : ℝ → ℝ} {H P Dlog W Kc C₀ w : ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det ≠ 0) (hL : 0 < L)
    (hTs : T.formal.sym = turnCodes) (hVs : V.formal.sym = turnCodes)
    (hg : CountRunPeriods (n := n) φ L H C₀ D w)
    (hclose : CountAtFixedDepth all T V Cl φ L H P Dlog W Kc C₀)
    (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i₀ : ℕ, ∀ (N : ℕ), i₀ ≤ N - (j + 1) → j + 1 < N →
      ∀ (β : ℝ) (b b' : ℕ → ℝ) (p q : (k : ℕ) → CountRemainder n (CountRemaining L D k)),
        CountRunPair all T V Cl ⟨L, H, P, Dlog, N⟩ D hD hL β W Kc w b b' p q →
        countRemainingError H P Dlog (p j) (q j) ≤
          ENNReal.ofReal (1 / 2) * countRemainingError H P Dlog (p (j + 1)) (q (j + 1)) +
          ENNReal.ofReal ε := by
  let _ := remainingFintype L D hL hD (j + 1)
  let _ := remainingFintype L D hL hD j
  let U := remainingPeriods L D (j + 1)
  let U' := remainingPeriods L D j
  let w' := (L : ℝ) ^ j * w
  let w₁ := (L : ℝ) ^ (j + 1) * w
  have hw : (L : ℝ) * w' = w₁ := by simp [w', w₁, pow_succ]; ring
  obtain ⟨i₀, hc⟩ := hclose (j + 1) (Nat.succ_le_succ (Nat.zero_le _)) _ _ U U' w₁ w'
    (hg j).2.2 (hg (j + 1)).1 (hg j).1 hw.le (hg (j + 1)).2.1
    (by simpa using (hg j).2.1) ε hε
  refine ⟨i₀, fun N hN hj β b b' p q hpair => ?_⟩
  let i := N - (j + 1)
  let s : StepScales n := ⟨L, H, P, Dlog, N⟩
  let s' : StepScales n := ⟨L, H, P, Dlog, i + (j + 1)⟩
  have hi : 0 < i := by dsimp [i]; omega
  have hiN : i ≤ N := Nat.sub_le ..
  have hin : s.InRange i (b i) := (hpair.strength i hiN).1
  have hs : s.N = i + (j + 1) := by dsimp [s, i]; omega
  have heq : s = s' := congrArg (StepScales.mk L H P Dlog) hs
  have hp := hpair.plus.admitted (j + 1) hj
  have hq := hpair.minus.admitted (j + 1) hj
  change (p (j + 1)).Admitted U T.formal.sym s i 8 64 2 w₁ at hp
  change (q (j + 1)).Admitted U V.formal.sym s i 8 64 2 w₁ at hq
  rw [hTs, heq] at hp
  rw [hVs, heq] at hq
  rw [heq] at hin
  have h := hc i hN hi (b i) hin (p (j + 1)) (q (j + 1)) hp hq
  have hpstep := (hpair.plus.step j hj).1
  have hqstep := (hpair.minus.step j hj).1
  change p j = (all _ _ (T.stepData Cl s i (b i) W Kc) U U' (p (j + 1))).remainder at hpstep
  change q j = (all _ _ (V.stepData Cl s i (b' i) W Kc) U U' (q (j + 1))).remainder at hqstep
  rw [heq] at hpstep
  rw [← (hpair.strength i hiN).2, heq] at hqstep
  change ((all _ _ (T.stepData Cl s' i (b i) W Kc) U U' (p (j + 1))).remainder -
      (all _ _ (V.stepData Cl s' i (b i) W Kc) U U' (q (j + 1))).remainder).atLevel
      U' s' (i + 1) 7 32 ≤ _ at h
  rw [← hpstep, ← hqstep] at h
  have hout := atLevel_reindex (p j - q j) U' s' (i := i + 1) (j := j)
    (by dsimp [s']; omega)
  have hin' := atLevel_reindex (p (j + 1) - q (j + 1)) U s' (i := i) (j := j + 1)
    (by dsimp [s']; omega)
  change (p j - q j).atLevel U' s' (i + 1) 7 32 ≤ ENNReal.ofReal (1 / 2) *
    (p (j + 1) - q (j + 1)).atLevel U s' i 7 32 + ENNReal.ofReal ε at h
  rw [hout, hin'] at h
  exact h

private theorem countRun_errorLimit {n L : ℕ} {T V : CountTower} {Cl : StepClass}
    {all : CountUpdateAll n} {φ : ℝ → ℝ} {H P Dlog W Kc C₀ w : ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det ≠ 0) (hL : 0 < L)
    (hTs : T.formal.sym = turnCodes) (hVs : V.formal.sym = turnCodes)
    (hg : CountRunPeriods (n := n) φ L H C₀ D w)
    (hclose : CountAtFixedDepth all T V Cl φ L H P Dlog W Kc C₀)
    (b b' : ℝ → ℕ → ℝ)
    (p q : ℝ → (k : ℕ) → CountRemainder n (CountRemaining L D k))
    (hN : Tendsto (gridTop n L H) atTop atTop)
    (hr : ∀ᶠ β in atTop, CountRunPair all T V Cl
      ⟨L, H, P, Dlog, gridTop n L H β⟩ D hD hL β W Kc w (b β) (b' β) (p β) (q β)) :
    Tendsto (fun β => (countRemainingError H P Dlog (p β 0) (q β 0)).toReal) atTop (𝓝 0) := by
  let d (j : ℕ) (β : ℝ) := (countRemainingError H P Dlog (p β j) (q β j)).toReal
  have hb (j : ℕ) : ∀ᶠ β in atTop, countRemainingError H P Dlog (p β j) (q β j) ≤ 4 := by
    filter_upwards [hr, (tendsto_atTop.1 hN) (j + 1)] with β hβ hj
    exact hβ.bound j hj
  have hs (j : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ β in atTop, d j β ≤ d (j + 1) β / 2 + ε := by
    obtain ⟨i₀, hc⟩ := countRun_close hD hL hTs hVs hg hclose j ε hε
    filter_upwards [hr, (tendsto_atTop.1 hN) (i₀ + j + 2), hb (j + 1)] with β hβ hNj hfin
    have h := hc _ (by omega) (by omega) β (b β) (b' β) (p β) (q β) hβ
    have ht : countRemainingError H P Dlog (p β (j + 1)) (q β (j + 1)) ≠ ∞ :=
      ne_top_of_le_ne_top (by norm_num) hfin
    have hm : ENNReal.ofReal (1 / 2) *
        countRemainingError H P Dlog (p β (j + 1)) (q β (j + 1)) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht
    have hc := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hm, ENNReal.ofReal_ne_top⟩) h
    rw [ENNReal.toReal_add hm ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hε.le] at hc
    dsimp [d]
    linarith
  let e (j : ℕ) (β : ℝ) := max 0 (d j β - d (j + 1) β / 2)
  apply countFiniteDepth 4 d e (by norm_num)
  · intro j
    filter_upwards [hb j] with β h
    exact ⟨ENNReal.toReal_nonneg, by simpa [d] using ENNReal.toReal_mono (by norm_num) h⟩
  · intro j
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hs j (ε / 2) (by positivity)] with β h
    have he : 0 ≤ e j β := le_max_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg he]
    have he' : e j β ≤ ε / 2 := max_le (by positivity) (by linarith)
    exact he'.trans_lt (by linarith)
  · exact fun j => Eventually.of_forall fun β => by
      have := le_max_right 0 (d j β - d (j + 1) β / 2)
      linarith [show _ ≤ e j β from this]

private theorem countRun_logLimit {n L : ℕ} {T V : CountTower} {Cl : StepClass}
    {all : CountUpdateAll n} {H P Dlog W Kc w a C ρ : ℝ}
    {D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det ≠ 0) (hL : 0 < L) (hn : 3 ≤ n)
    (hCl : Cl.IsValid) (hH : 1 < H) (hw : 3 ≤ w)
    (hlong : (remainingPeriods L D 0).Long w)
    (hT : T.formal.IsRegular Cl T.form (fun i => (T.formal.ops i).cov) T.root)
    (hV : V.formal.IsRegular Cl V.form (fun i => (V.formal.ops i).cov) V.root)
    (hTs : T.formal.sym = turnCodes) (hVs : V.formal.sym = turnCodes)
    (σ : ℕ → ℕ → ℝ) (ha : 0 < a) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hcoef : ∀ i, CoefBound (T.formal.poly i) σ C ∧ CoefBound (V.formal.poly i) σ C)
    (hroot : ∀ i, 0 < i → (T.root i).DistLe (V.root i) a (C * ρ ^ i))
    (hpoly : ∀ i, 0 < i → CoefBound (T.formal.poly i - V.formal.poly i) σ (C * ρ ^ i))
    (b b' : ℝ → ℕ → ℝ)
    (p q : ℝ → (k : ℕ) → CountRemainder n (CountRemaining L D k))
    (hN : Tendsto (gridTop n L H) atTop atTop)
    (hr : ∀ᶠ β in atTop, CountRunPair all T V Cl
      ⟨L, H, P, Dlog, gridTop n L H β⟩ D hD hL β W Kc w (b β) (b' β) (p β) (q β))
    (hd : Tendsto (fun β => (countRemainingError H P Dlog (p β 0) (q β 0)).toReal)
      atTop (𝓝 0))
    (hIntegrands : CountTerminalIntegrands.Stmt) (hMass : CountTerminalMass.Stmt) :
    Tendsto (fun β => countInclinedLogDiff n L H β hL D hD) atTop (𝓝 0) := by
  let _ := remainingFintype L D hL hD 0
  let N := gridTop n L H
  let U := remainingPeriods L D 0
  let M := stepM n L H 0
  let u := stepU n L H P 0
  let δ := stepDelta n L H Dlog 0
  let ω := stepW n L H P 0
  let c := min a Cl.c
  let B := max C Cl.B
  have hH0 : stepH n L H 0 = H := by simp [stepH]
  have hlog : 0 < Real.log H := Real.log_pos hH
  have hMp : 0 < M := by
    dsimp [M, stepM]
    rw [hH0]
    exact Nat.ceil_pos.mpr (by positivity)
  have hPp : 0 < stepP n L H P 0 := by unfold stepP; rw [hH0]; positivity
  have hu : 0 < u := by
    dsimp [u, stepU]
    rw [hH0]
    positivity
  have hδ : 0 < δ := by
    dsimp [δ, stepDelta]
    rw [hH0]
    positivity
  have hω : 0 < ω := Real.exp_pos _
  have hc₀ : 0 < Cl.c₀ := by linarith [hCl.d_pos, hCl.d_lt]
  have hR : 0 < Cl.R := by
    by_contra! hR
    have h := mul_nonpos_of_nonneg_of_nonpos hCl.c_pos.le hR
    linarith [hCl.radius, Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)]
  have hc : 0 < c := lt_min ha hCl.c_pos
  have hB : 0 < B := hC.trans_le (le_max_left ..)
  obtain ⟨K, cap, hK, hcap, hInt⟩ := hIntegrands n hn _ U w hw hlong
    M u δ ω c B Cl.d Cl.R Cl.c₀ (H / 2) (2 * H) σ
    hMp hu hδ hω hc hB hCl.d_pos hR hc₀ (by linarith) (by linarith)
  let f (β : ℝ) := U.densityForm (StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R T.root) (N β)
    turnCodes (b β (N β)) u (T.formal.poly (N β)) 0 (p β 0).smooth (p β 0).cover
  let g (β : ℝ) := U.densityForm (StepGeometry.ofRoots Cl.c₀ Cl.d Cl.R V.root) (N β)
    turnCodes (b β (N β)) u (V.formal.poly (N β)) 0 (q β 0).smooth (q β 0).cover
  let t (β : ℝ) := C * ρ ^ N β
  let d (β : ℝ) := (countRemainingError H P Dlog (p β 0) (q β 0)).toReal
  have hIntAll : ∀ᶠ β in atTop,
      Integrable (fun x => (f β x).re) (productUnif _ n) ∧
      Integrable (fun x => (g β x).re) (productUnif _ n) ∧
      (∀ x, ‖f β x - g β x‖ ≤ K * (d β + t β)) ∧
      cap ≤ ∫ x, (f β x).re ∂productUnif _ n ∧ cap ≤ ∫ x, (g β x).re ∂productUnif _ n := by
    filter_upwards [hr, (tendsto_atTop.1 hN) 1] with β hβ hpos
    let s : StepScales n := ⟨L, H, P, Dlog, N β⟩
    have hsM : s.M (N β) = M := by simp [StepScales.M, s, M]
    have hsu : s.u (N β) = u := by simp [StepScales.u, s, u]
    have hsδ : s.δ (N β) = δ := by simp [StepScales.δ, s, δ]
    have hsω : s.ω (N β) = ω := by simp [StepScales.ω, s, ω]
    have hsr : s.h (N β) = H := by simpa [StepScales.h, s] using hH0
    have hrange : s.InRange (N β) (b β (N β)) := (hβ.strength _ le_rfl).1
    unfold StepScales.InRange at hrange
    rw [hsr] at hrange
    have hpa := hβ.plus.admitted 0 hpos
    have hqa := hβ.minus.admitted 0 hpos
    change (p β 0).Admitted U T.formal.sym s (N β - 0) 8 64 2 ((L : ℝ) ^ 0 * w) at hpa
    change (q β 0).Admitted U V.formal.sym s (N β - 0) 8 64 2 ((L : ℝ) ^ 0 * w) at hqa
    simp only [hTs, hVs, Nat.sub_zero, pow_zero, one_mul, CountRemainder.Admitted,
      hsM, hsu, hsδ, hsω] at hpa hqa
    have hfin : countRemainingError H P Dlog (p β 0) (q β 0) < ∞ :=
      lt_of_le_of_lt (hβ.bound 0 hpos) (by norm_num)
    have he : (p β 0 - q β 0).norm U 7 M u 32 δ ω < ∞ := hfin
    have hf := hβ.terminal.1
    change (⟨L, H, P, Dlog, N β⟩ : StepScales n).u (N β) = u at hsu
    rw [hsu] at hf
    simp only [CountRemainder.density, CountTower.rules, FormalTower.rules, hTs, hVs,
      hT.c₀_eq, hV.c₀_eq] at hf
    change ∀ x, (f β x).im = 0 ∧ (g β x).im = 0 ∧ 0 ≤ (f β x).re ∧ 0 ≤ (g β x).re at hf
    have rootT := edgeCoef_distLe_mono (min_le_right a Cl.c) (le_max_right C Cl.B)
      (hT.adapted (N β)).regular.root.bound
    have rootV := edgeCoef_distLe_mono (min_le_right a Cl.c) (le_max_right C Cl.B)
      (hV.adapted (N β)).regular.root.bound
    have rootDiff := edgeCoef_distLe_mono (min_le_left a Cl.c) le_rfl (hroot (N β) hpos)
    have coefT : CoefBound (T.formal.poly (N β)) σ B := fun p hp =>
      let h := (hcoef (N β)).1 p hp
      ⟨h.1, fun S => (h.2 S).trans (le_max_left C Cl.B)⟩
    have coefV : CoefBound (V.formal.poly (N β)) σ B := fun p hp =>
      let h := (hcoef (N β)).2 p hp
      ⟨h.1, fun S => (h.2 S).trans (le_max_left C Cl.B)⟩
    exact hInt _ hrange.1 hrange.2 (N β) T.root V.root
      (T.formal.poly (N β)) (V.formal.poly (N β)) (p β 0) (q β 0) (t β)
      (by dsimp [t]; positivity) rootT rootV rootDiff coefT coefV (hpoly (N β) hpos) hpa hqa he hf
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ.le hρ').comp hN)
  have hj : Tendsto (fun β => K * (d β + t β)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hd.add ht)
  have hlog := hMass n (fun β x => (f β x).re) (fun β x => (g β x).re) cap hcap
    (hIntAll.mono fun _ h => ⟨h.1, h.2.1⟩)
    (hIntAll.mono fun _ h => h.2.2.2.1) (hIntAll.mono fun _ h => h.2.2.2.2)
    (fun ε hε => by
      filter_upwards [hIntAll, (tendsto_order.1 hj).2 ε hε] with β hβ hεβ x
      exact (Complex.abs_re_le_norm (f β x - g β x)).trans
        ((hβ.2.2.1 x).trans hεβ.le))
  apply hlog.congr'
  filter_upwards [hr] with β hβ
  obtain ⟨c, hp, hq⟩ := hβ.terminal.2.2.2.2.2.2.2
  change _ = Real.log (countInclinedPartition .plus n β (L ^ N β) D (pow_pos hL _) hD) -
    Real.log (countInclinedPartition .minus n β (L ^ N β) D (pow_pos hL _) hD)
  have hs : (⟨L, H, P, Dlog, N β⟩ : StepScales n).u (N β) = u := by
    simp [StepScales.u, u]
  rw [hs] at hp hq
  simp only [CountRemainder.density, CountTower.rules, FormalTower.rules, hTs, hVs,
    hT.c₀_eq, hV.c₀_eq] at hp hq
  change _ = c + Real.log (∫ x, (f β x).re ∂productUnif _ n) at hp
  change _ = c + Real.log (∫ x, (g β x).re ∂productUnif _ n) at hq
  rw [hp, hq]
  ring

/-- The fixed-depth estimates apply to the actual observation runs. After the finite-depth
limit the terminal integrands have a common positive mass bound, and the volume cancels. -/
theorem countRotationTerminal (hCommon : CountCommon.Stmt) (hRuns : CountRuns.Stmt)
    (hContinuity : CountRotationContinuity.Stmt) (hIntegrands : CountTerminalIntegrands.Stmt)
    (hMass : CountTerminalMass.Stmt) : CountRotationTerminal.Stmt := by
  intro n hn φ hφ
  obtain ⟨Cl, L₁, hCl, hCommon⟩ := hCommon n hn φ hφ
  obtain ⟨L₂, D₂, hD₂, hContinuity⟩ := hContinuity hn φ hφ Cl hCl
  refine ⟨max L₁ L₂, fun L hL hLL hdy => ?_⟩
  have hev : Even L := by
    obtain ⟨k, rfl⟩ := hdy
    cases k with
    | zero => omega
    | succ k => exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
  have hLp : 0 < L := by omega
  obtain ⟨T, σ, a, C, ρ, P₁, D₁, ha, hC, hρ, hρ', hP₁, hD₁, hT, htdiff, hCommon⟩ :=
    hCommon L ((le_max_left _ _).trans hLL) hL hdy
  have hcoef : ∀ i, CoefBound ((T .plus).formal.poly i) σ C ∧
      CoefBound ((T .minus).formal.poly i) σ C := fun i => ⟨(hT _).2 i, (hT _).2 i⟩
  have hdiff := htdiff .plus .minus
  obtain ⟨W, _, hW⟩ := hContinuity L ((le_max_right _ _).trans hLL) hL hev _ _
    (hT _).1 (hT _).1 σ a C ρ ha (by linarith) hρ hρ' hcoef hdiff
  obtain ⟨Kc, _, hKc⟩ := hW W le_rfl
  obtain ⟨C₀, P₂, hC₀, hP₂, hCont⟩ := hKc Kc le_rfl
  refine ⟨max P₁ P₂, max D₁ D₂, hP₁.trans_le (le_max_left _ _),
    hD₁.trans_le (le_max_left _ _), fun P Dlog hP hD => ?_⟩
  have hPpos : 0 ≤ P := by linarith [hP₁.trans_le ((le_max_left P₁ P₂).trans hP)]
  have hD₁' : D₁ * P + 2 < Dlog := by
    have := mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) hPpos
    linarith
  have hD₂' : D₂ * P + 2 < Dlog := by
    have := mul_le_mul_of_nonneg_right (le_max_right D₁ D₂) hPpos
    linarith
  obtain ⟨H₁, hH₁, hCommon⟩ := hCommon P Dlog ((le_max_left _ _).trans hP) hD₁'
  obtain ⟨H₂, _, hCont⟩ := hCont C₀ le_rfl P Dlog ((le_max_right _ _).trans hP) hD₂'
  refine ⟨max H₁ H₂, hH₁.trans_le (le_max_left _ _), fun H hH => ?_⟩
  have hH1 : H₁ ≤ H := (le_max_left _ _).trans hH
  have hH2 : H₂ ≤ H := (le_max_right _ _).trans hH
  have hHpos := hH₁.trans_le hH1
  let e := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  let v := EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)
  have hframe : IsFrame e v := isFrame_basis (by omega)
  let all := countRule hframe
  have hRule : all.UsesRestoration hframe := countRule_usesRestoration hframe
  obtain ⟨hRestore, hClose⟩ := hCont H hH2 e v hframe
  obtain ⟨w, hw, hRuns⟩ := hRuns n hn φ hφ Cl hCl L hL hev _ _
    (hT _).1 (hT _).1 σ C hC hcoef all e v hframe hRule H P Dlog W Kc C₀ hHpos hC₀ hRestore
  refine ⟨w, hw, fun D hD hlong => ?_⟩
  obtain ⟨hg, hRuns⟩ := hRuns D hD hlong
  let N := gridTop n L H
  have hData (β : ℝ) : ∃ (b b' : ℕ → ℝ)
      (p q : (j : ℕ) → CountRemainder n (CountRemaining L D j)),
      H ≤ β ∧ 1 ≤ N β → CountRunPair all (T .plus) (T .minus) Cl
        ⟨L, H, P, Dlog, N β⟩ D hD hLp β W Kc w b b' p q := by
    by_cases h : H ≤ β ∧ 1 ≤ N β
    · obtain ⟨b, Y, hpre, hr⟩ := hCommon H β hH1 h.1
      obtain ⟨p, q, hpq⟩ := hRuns β h.1 h.2 (b .plus) (b .minus) (Y .plus) (Y .minus)
        (hpre _).1 (hpre _).1
        (fun i hi => ⟨(hr i hi).1 _, (hr i hi).2.1, (hr i hi).2.2.1⟩)
        (fun j hj => ⟨(hpre _).2 j hj, (hpre _).2 j hj⟩)
      exact ⟨b .plus, b .minus, p, q, fun _ => hpq⟩
    · exact ⟨0, 0, fun _ => ⟨0, 0, 0, 0, 0, 0⟩, fun _ => ⟨0, 0, 0, 0, 0, 0⟩,
        fun hh => (h hh).elim⟩
  choose b b' p q hData using hData
  have hN := countGridTop_tendsto hn hL H
  have hr : ∀ᶠ β in atTop, CountRunPair all (T .plus) (T .minus) Cl
      ⟨L, H, P, Dlog, N β⟩ D hD hLp β W Kc w (b β) (b' β) (p β) (q β) := by
    filter_upwards [eventually_ge_atTop H, (tendsto_atTop.1 hN) 1] with β hβ hdepth
    exact hData β ⟨hβ, hdepth⟩
  have hTs : (T .plus).formal.sym = turnCodes := (hT _).1.2.2.1
  have hVs : (T .minus).formal.sym = turnCodes := (hT _).1.2.2.1
  have hd := countRun_errorLimit hD hLp hTs hVs hg hClose b b' p q hN hr
  have hlong' : (remainingPeriods L D 0).Long w := by
    simpa using (hg 0).1
  exact countRun_logLimit hD hLp hn hCl hHpos hw hlong' (hT _).1.2.2.2 (hT _).1.2.2.2
    hTs hVs σ ha (by linarith) hρ hρ' hcoef (fun i hi => (hdiff i hi).1.root)
    (fun i hi => (hdiff i hi).2) b b' p q hN hr hd hIntegrands hMass

end SigmaModel
