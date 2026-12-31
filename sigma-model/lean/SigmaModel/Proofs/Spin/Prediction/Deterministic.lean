module

public import SigmaModel.Proofs.Spin.Prediction.Family
public import SigmaModel.Proofs.Spin.Prediction.UniformRows
public import SigmaModel.Proofs.Spin.Prediction.Scales
public import SigmaModel.Proofs.Spin.Prediction.FactorFloor
public import SigmaModel.Proofs.Spin.Contraction.HarmonicRowDerivative

/-!
# The deterministic prediction recursion
L3522–L3535 and L3542. All constants are selected independently of the
terminal level and moment.
-/

public section

namespace SigmaModel.SpinPredictionBounds

open Bg SpinContraction
open scoped ENNReal

theorem deterministic
    (hCon : SpinCentredContraction.Stmt) (hSrc : SpinContractionSource.Stmt)
    (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (Ag : ℕ → ℝ) (F : FormClass) (c₀ c Cst : ℝ) (_hc₀ : 0 < c₀)
    (hc : 0 < c) (hCst : 0 < Cst) :
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∀ (K : StepRules) (A : ℝ) (σpoly : ℕ → ℕ → ℝ), 0 < A →
      LocRegularRules K φ L Ag A σpoly →
    ∀ (M₀ A₀ : ℝ) (d l : ℕ), 0 < M₀ → 0 < A₀ → 1 ≤ l →
    ∃ (A' b₀ : ℝ) (K' : ℕ), 0 < A' ∧ 1 < b₀ ∧
    ∀ Bfloor ≥ b₀, ∀ (β : ℝ) (N : ℕ) (b B : ℕ → ℝ)
      (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
      (O : ℕ → StepOps Lattice Lattice) (ε : ℕ → EdgeCoef),
      (∀ i ≤ N, IsRemaining n β ((L : ℝ)^i) (B i) ∧ |b i - B i| ≤ M₀) →
      (∀ i, IsForm F (κ i)) → IsFreeTower K.grid κ C →
      (∀ i, (O i).IsRegularStep (K.grid i) Ag F c₀ c Cst (κ i) (C i) (ε i) (ε (i+1))) →
      ∀ R : ∀ i, (spinActionPatch (1+Real.log (B i)) 0 → Amb n) → ℝ,
      (∀ i ≤ N, Bfloor ≤ B i → ContDiff ℝ (⊤ : ℕ∞) (R i) ∧
        (∀ q : Config (spinActionPatch (1+Real.log (B i)) 0) n, ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n,
          R i (ambientConfig (rotConfig g q)) = R i (ambientConfig q)) ∧
        (∀ (v : LocWord (spinActionPatch (1+Real.log (B i)) 0) n)
          (q : Config (spinActionPatch (1+Real.log (B i)) 0) n), v.IsUnit → v.length ≤ 6 →
          spinNoise (b i)^v.length * |rotWord v (R i) (ambientConfig q)| ≤
            A₀ * spinNoise (b i)^6 * (1+Real.log (B i))^d)) →
      ∀ k ≤ N, ∃ data : SpinPredictionData n l K.grid b k,
        ∀ j, k ≤ j → j ≤ N → Bfloor ≤ B j →
          (∀ m < j-k, SpinNextTest C data (fun m => spinLevelLaw L K (k+m) (O (k+m))
            (κ (k+m)) (b (k+m)) (1+Real.log (B (k+m))) c₀ (R (k+m)) 1) m) ∧
          SpinPredictionTests C B j A' K' data := by
  classical
  obtain ⟨a, Bstar, Lr, ha, hBstar, hac, hCB, hrows⟩ := tower_rows Ag F c Cst hc hCst
  obtain ⟨Lc, hLc, hc⟩ := hCon n hn φ hφ Ag F a Bstar ha hBstar
  obtain ⟨Ls, hLs, hsrc⟩ := hSrc n hn φ hφ Ag F a Bstar ha hBstar
  obtain ⟨Lv, hvar⟩ := TraceVariance.proof φ hφ F
  let L₀ := max (max Lr Lv) (max Lc Ls)
  have hL₀ : 3 ≤ L₀ := hLc.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨L₀, hL₀, ?_⟩
  intro L _ hL K A σpoly hA hr M₀ A₀ d l hM₀ hA₀ hl
  have hL₂ : 2 ≤ L := by omega
  have hLr : Lr ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLv : Lv ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLsc : Ls ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hLcc : Lc ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  let Kb := 2 * stiffGamma n L + 2 * M₀
  have hKb : 0 < Kb := by dsimp [Kb]; linarith [gamma_pos hn hL₂]
  obtain ⟨J, hJ, hConL⟩ := hc L hLcc
  obtain ⟨Cc, bc, hCc, hbc, hConL⟩ := hConL σpoly A A₀ d hA hA₀ l Kb hl hKb
  obtain ⟨Cs, bs, hCs, hbs, hSrcL⟩ :=
    hsrc L hLsc σpoly A A₀ d hA hA₀ J Kb hJ hKb l hl
  obtain ⟨Hg, bg, hHg, hbg, hGd⟩ :=
    spinLinear_weighted_derivative n l hn hl a Bstar ha hBstar
  obtain ⟨C₀, C₁, T, hC₀, hC₁, hT, harith⟩ := induction_constants hCc hCs hHg
  obtain ⟨Acut, bcut, Kcut, hAcut, hbcut, hglobal⟩ :=
    test_global n l hn hl J C₀ C₁ a Bstar hJ hC₀ ha hBstar
  obtain ⟨V, hvar⟩ := hvar L hLv
  let Vabs := 2 * |V| + |Real.log L / (2 * Real.pi)|
  have hVabs : 0 ≤ Vabs := by dsimp [Vabs]; positivity
  have hlam : 0 ≤ spinEigenvalue n l := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    unfold spinEigenvalue
    exact mul_nonneg (by positivity) (by linarith)
  let U := spinEigenvalue n l / 2 * |V|
  obtain ⟨Amp, bamp, hAmp, hbamp, hamp⟩ :=
    relative_amplitude (l := l) hn hL₂ Kb U T hKb.le (by dsimp [U]; positivity) hT.le
  let A' := max (max C₀ C₁) (max T (max Amp (Acut * 2^Kcut)))
  have hA' : 0 < A' := hC₀.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨η,hη,hsmallness⟩ := smallness_constants hlam hVabs hT.le hCs hHg
  obtain ⟨bsmall, hbsmall, hsmall⟩ := noise_mul_log_pow_small 0 hη
  obtain ⟨bchart, hbchart, hchartsmall⟩ := noise_mul_log_pow_small 20 (ε := 1/4) (by norm_num)
  let floor := max (max bc bs) (max (max bg bcut) (max bsmall (max bchart (10*Kb))))
  let b₀ := max (2*M₀+4) (max bamp (M₀+floor))
  have hb₀ : 1 < b₀ := by dsimp [b₀]; linarith [le_max_left (2*M₀+4) (max bamp (M₀+floor))]
  refine ⟨A', b₀, Kcut, hA', hb₀, ?_⟩
  intro Bfloor hBfloor β N b B κ C O ε hsc hform ht hreg R hR k hk
  have hrow := hrows K.grid κ C (fun i => ⟨by rw [hr.2.1]; exact hr.1,
    by rw [hr.2.1]; exact hLr, hform i⟩) ht
  have htrace (m : ℕ) (x : Lattice) :
      |∑ i ∈ Finset.range m, predVar K.grid C k i x - m * Real.log L / (2 * Real.pi)| ≤ |V| := by
    have ht' := ht
    rw [hr.2.1] at ht'
    rw [hr.2.1]
    exact ((hvar κ C hform ht' k m).1 x).trans (le_abs_self _)
  let aux := fun m => spinLevelLaw L K (k+m) (O (k+m)) (κ (k+m)) (b (k+m))
    (1+Real.log (B (k+m))) c₀ (R (k+m)) 1
  have hanti {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : B j ≤ B i :=
    remaining_anti hn hL₂ (hsc i (hij.trans hj)).1 (hsc j hj).1 hij
  have hflo {i : ℕ} (hi : i ≤ N) (hBi : Bfloor ≤ B i) : floor ≤ b i := by
    have hh := (le_max_right bamp (M₀+floor)).trans
      ((le_max_right (2*M₀+4) _).trans (hBfloor.trans hBi))
    linarith [(abs_le.mp (hsc i hi).2).1]
  have hlog {i : ℕ} (hi : i ≤ N) (hBi : Bfloor ≤ B i) :=
    log_comparison hM₀.le ((le_max_left _ _).trans (hBfloor.trans hBi)) (hsc i hi).2
  have hdiff {i : ℕ} (hi : i+1 ≤ N) (hBi : Bfloor ≤ B (i+1)) : |b (i+1) - b i| ≤ Kb := by
    have hsp := remaining_spacing hn hL₂ (hsc i (by omega)).1 (hsc (i+1) hi).1
      (Nat.le_succ _) (by linarith [hb₀.trans_le (hBfloor.trans hBi)])
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, mul_one] at hsp
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hsc i (by omega)).2
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hsc (i+1) hi).2
    exact abs_le.mpr ⟨by dsimp [Kb]; linarith [hsp.2],
      by dsimp [Kb]; linarith [hsp.1, gamma_pos hn hL₂]⟩
  -- Choose the last eligible relative depth, including the case where the starting level
  -- itself is ineligible.
  by_cases hkB : Bfloor ≤ B k
  · let h := Nat.findGreatest (fun m => k+m ≤ N ∧ Bfloor ≤ B (k+m)) (N-k)
    have hh : k+h ≤ N ∧ Bfloor ≤ B (k+h) :=
      Nat.findGreatest_spec (P := fun m => k+m ≤ N ∧ Bfloor ≤ B (k+m))
        (Nat.zero_le _) (by simpa using And.intro hk hkB)
    have helig (m : ℕ) (hm : m ≤ h) : k+m ≤ N ∧ Bfloor ≤ B (k+m) :=
      ⟨by omega, hh.2.trans (hanti (by omega) hh.1)⟩
    have hnB (m : ℕ) (hm : m ≤ h) : 1 < b (k+m) :=
      ((hlog (helig m hm).1 (helig m hm).2).1)
    -- Construct the local continuation step on this entire initial segment.
    have hlocal (m : ℕ) (hm : m < h) (x : Lattice)
        (R₁ : Remainder (n := n) (l := l) (centre (g := K.grid) (b := b) k m x)
          (b (k+m)) J C₀ C₁) :
        ∃ (a : ℝ) (R₂ : Remainder (n := n) (l := l) (centre (g := K.grid) (b := b) k (m+1) x)
          (b (k+(m+1))) J C₀ C₁),
          let Y := centre (g := K.grid) (b := b) k (m+1) x
          let FF := cutoffTest (b (k+m)) (spinPredLinear l K.grid C b k m x (centre k m x)) R₁.val
          let Q := (aux m).predictOn (K.grid (k+m)) (ancestor K.grid k x m) Y FF
          (0 < a ∧ |a - (1 - spinEigenvalue n l * spinNoise (b (k+m))^2 *
            predVar K.grid C k m x/2)| ≤ T * spinNoise (b (k+m))^4) ∧
          (∀ e : Sph n, Q (fun _ => e) = a • harmonic l e) ∧
          ∀ V : Config (spinPredWindow K.grid b k (m+1) x) n, spinGood (b (k+(m+1))) 3 V →
            R₂.val (ambientConfig V) = a⁻¹ • Q V -
              spinPredLinear l K.grid C b k (m+1) x Y (ambientConfig V) := by
      -- The local chart, row and strength estimates are the hypotheses of local_step.
      have hi := helig m hm.le
      have hi' := helig (m+1) (by omega)
      have hf := hflo hi.1 hi.2
      have hf' := hflo hi'.1 hi'.2
      simp only [floor,max_le_iff] at hf hf'
      obtain ⟨⟨hfc,hfs⟩,⟨hfg,hfcut⟩,hfsmall,hfchart,hfkb⟩ := hf
      obtain ⟨⟨hfc',hfs'⟩,⟨hfg',hfcut'⟩,hfsmall',hfchart',hfkb'⟩ := hf'
      have hlogi := hlog hi.1 hi.2
      have hg : 0 < spinNoise (b (k+m)) := noise_pos (by linarith [hlogi.1])
      have hb' : 1 < b (k+(m+1)) := by simpa [Nat.add_assoc] using hnB (m+1) (by omega)
      have hg' : 0 < spinNoise (b (k+(m+1))) := noise_pos (zero_lt_one.trans hb')
      have hε := hsmall (b (k+m)) 1
        hfsmall (by norm_num)
        (by linarith [Real.log_nonneg (by linarith [hlogi.1] : 1 ≤ b (k+m))])
      simp only [pow_zero, mul_one] at hε
      obtain ⟨hs₀, hs₁, hs₂⟩ := hsmallness (spinNoise (b (k+m))) hg.le hε
      have hratio := noise_ratio (by linarith [hlogi.1]) (zero_lt_one.trans hb')
        hKb.le hfkb
        (hdiff (by simpa [Nat.add_assoc] using hi'.1) (by simpa [Nat.add_assoc] using hi'.2))
      have hvarpt := trace_point (abs_nonneg V) (fun j => by
        simpa [mul_div_assoc] using htrace j x) m
      have hfloor : 4/5 ≤ 1 - spinEigenvalue n l * spinNoise (b (k+m))^2 * predVar K.grid C k m x/2
        -
          T*spinNoise (b (k+m))^4 :=
        factor_floor hlam hVabs hT.le hg.le hs₀ ((le_abs_self _).trans hvarpt) hs₂
      have hRdata := hR (k+m) hi.1 hi.2
      have hchart : SpinStepChart φ Ag F a Bstar (b (k+m)) σpoly A A₀ d (aux m) (O (k+m)) := by
        refine ⟨rfl, rfl, hlogi.2.2.2.2.1, hlogi.2.2.2.2.2.1, K, (k+m), κ (k+m), C (k+m),
          ε (k+m), ε ((k+m)+1), congrFun hr.2.1 (k+m), hr.2.2.2.2.2 (k+m), ?_⟩
        exact spinLevelLaw_realization L K (k+m) (O (k+m)) (κ (k+m)) (C (k+m)) (ε (k+m))
          (ε ((k+m)+1))
          (b (k+m)) (1+Real.log (B (k+m))) Ag F c₀ a Bstar A₀ d (R (k+m)) 1
          (regular_weaken hac hCB (hreg (k+m))) hRdata.1 hRdata.2.1 hRdata.2.2
      -- Use the ordinary grid in the two input statements.
      have hc' := hConL (b (k+m)) (b (k+(m+1)))
        hfc hfc'
        (hdiff (by simpa [Nat.add_assoc] using hi'.1) (by simpa [Nat.add_assoc] using hi'.2))
        (aux m) (O (k+m)) hchart
      have hs' := hSrcL (b (k+m)) (b (k+(m+1)))
        hfs hfs'
        (hdiff (by simpa [Nat.add_assoc] using hi'.1) (by simpa [Nat.add_assoc] using hi'.2))
        (aux m) (O (k+m)) hchart
      have hgEq : K.grid (k+m) = ordinaryGrid φ L := congrFun hr.2.1 (k+m)
      -- The centre and next row are definitional after rewriting the grid.
      have hanc : ancestor K.grid k x (m+1) = (ordinaryGrid φ L).index (ancestor K.grid k x m) := by
        change (K.grid (k+m)).index (ancestor K.grid k x m) = _
        rw [hgEq]
      have hp' : (predChain K.grid C k (m+1) x) = 
          fun y => ∑' z, (predChain K.grid C k m x) z * (O (k+m)).pred z y := by
        have h := (hreg (k+m)).step.2.1
        rw [h]
        rfl
      have hv' := (hrow k m x).2.2
      have hcov := (hreg (k+m)).step.1
      -- These rewrites identify the two analytic input types with the lifted windows.
      rw [← hgEq] at hc' hs'
      have hnext : ancestor K.grid k x (m+1) = (K.grid (k+m)).index (ancestor K.grid k x m) := rfl
      have hcont := hc' (ancestor K.grid k x m) (centre k m x) (centre k (m+1) x) rfl rfl
        (predChain K.grid C k (m+1) x)
        (hrow k (m+1) x).1 (hrow k (m+1) x).2.1 R₁.val R₁.near R₁.equiv R₁.aligned
      have hsource := hs' (ancestor K.grid k x m) (centre k m x) (centre k (m+1) x) rfl rfl
        (predChain K.grid C k m x)
        (hrow k m x).1 (hrow k m x).2.1
        (by rw [← hp']; exact (hrow k (m+1) x).1)
        (by rw [← hp']; exact (hrow k (m+1) x).2.1)
      rw [← hp', hcov, ← hv'] at hsource
      obtain ⟨hcontcut, _⟩ := hglobal (b (k+m))
        hfcut
        (ancestor K.grid k x m) (predChain K.grid C k m x) (hrow k m x).1 (hrow k m x).2.1 
        (centre k m x) rfl R₁
      have hG : ContDiff ℝ 1 (spinPredLinear (n := n) l K.grid C b k m x (centre k m x)) :=
        spinLinear_smooth (by omega : 2 ≤ n) _
      obtain ⟨W, hW, hWdiff, hWmem⟩ := hcontcut
      have hcut : SpinCOne
          (fun q => spinChordCutoff (descendingCutoff 1 2) (b (k+m)) q • R₁.val q) := by
        refine ⟨W, hW, ?_, hWmem⟩
        have he : (fun q => spinChordCutoff (descendingCutoff 1 2) (b (k+m)) q • R₁.val q) =
            cutoffTest (b (k+m)) (spinPredLinear l K.grid C b k m x (centre k m x)) R₁.val -
              spinPredLinear l K.grid C b k m x (centre k m x) := by
          funext q; dsimp [cutoffTest]; abel
        rw [he]
        exact hWdiff.sub hG.contDiffOn
      have hσ : 0 < (aux m).σ := by
        change 0 < 1+Real.log (B (k+m))
        linarith [Real.log_nonneg (le_of_lt hlogi.2.1)]
      have hsmallD : spinNoise (aux m).b * (2*(aux m).σ^20) < 1 := by
        change spinNoise (b (k+m)) * (2*(1+Real.log (B (k+m)))^20) < 1
        have hh := hchartsmall (b (k+m)) (1+Real.log (B (k+m)))
          hfchart
          hσ.le hlogi.2.2.2.2.2.1
        linarith
      dsimp +instances only [spinPredLinear]
      exact local_step hn hlogi.1 hb' hC₀ hC₁ hCc hCs hHg
        ((harith (spinNoise (b (k+m))) (spinNoise (b (k+(m+1)))) 1 hg
          hratio.1 hratio.2 (by norm_num) hs₀ hs₁).2.2)
        (aux m) _ (ancestor K.grid k x m) (predChain K.grid C k m x) (predChain K.grid C k (m+1) x)
          (hrow k m x).2.1 (hrow k (m+1) x).2.1 _ hfloor
        (fun a ha => ⟨(harith _ _ a hg hratio.1 hratio.2 ha hs₀ hs₁).1,
          (harith _ _ a hg hratio.1 hratio.2 ha hs₀ hs₁).2.1⟩)
        hσ hg.le hsmallD (centre k m x) (centre k (m+1) x) R₁ hcut
        (hGd (b (k+(m+1)))
          hfg'
          (ancestor K.grid k x (m+1)) (predChain K.grid C k (m+1) x) (hrow k (m+1) x).1 (hrow k
            (m+1) x).2.1
          (centre k (m+1) x) rfl) hcont hsource
    choose r a hbase hstep using fun x => build_family aux x (fun m hm R => hlocal m hm x R)
    -- Bounds on the factors have already been closed and the trace product gives the amplitude.
    have hAmp' (m : ℕ) (hm : m ≤ h) (x : Lattice) :
        |(∏ i ∈ Finset.range m, a x i) / spinAmplitude n l (B k) (B (k+m)) - 1| ≤ A'/B (k+m) := by
      have hh := hamp β k m b B (fun i => predVar K.grid C k i x) (a x)
        ((le_max_left _ _).trans ((le_max_right _ _).trans (hBfloor.trans (helig m hm).2)))
        (fun i hi => by
          have h := Finset.mem_Icc.mp hi
          have hiN : i ≤ N := h.2.trans (helig m hm).1
          exact ⟨(hsc i hiN).1,
            by linarith [(hlog hiN ((helig m hm).2.trans (hanti h.2 (helig m hm).1))).1],
            (hsc i hiN).2.trans (by dsimp [Kb]; linarith [gamma_pos hn hL₂])⟩)
        (fun i hi => by
          have h := Finset.mem_Ico.mp hi
          exact hdiff (by omega) ((helig m hm).2.trans (hanti (by omega) (helig m hm).1)))
        (fun t ht => by
          rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ spinEigenvalue n l/2)]
          dsimp [U]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          simpa [Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_const, nsmul_eq_mul]
            using htrace t x)
        (fun t ht => by
          have hh := ((hstep x t (by omega)).1).2
          have hbpos : 0 < b (k+t) := zero_lt_one.trans (hnB t (by omega))
          have hpow : spinNoise (b (k+t))^4 = (b (k+t)^2)⁻¹ := by
            rw [show (4:ℕ) = 2*2 by decide, pow_mul, noise_sq hbpos, inv_pow]
          rw [hpow, noise_sq hbpos] at hh
          simpa only [div_eq_mul_inv] using hh)
      exact hh.trans (div_le_div_of_nonneg_right
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (zero_le_one.trans (hlog (helig m hm).1 (helig m hm).2).2.1.le))
    obtain ⟨D, hnext, htest⟩ := family_tests hn hJ hA'
      ((le_max_left _ _).trans (le_max_left _ _))
      ((le_max_right _ _).trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      hnB (fun m hm => (hlog (helig m hm).1 (helig m hm).2).2.1.trans' zero_lt_one)
      (fun m x => (hrow k m x).2.1) aux (fun m x => r x m) (fun m x => a x m)
      hbase (fun m hm x => hstep x m hm) hAmp' (fun m hm x => by
        have hf := hflo (helig m hm).1 (helig m hm).2
        obtain ⟨hc, hb⟩ := hglobal (b (k+m))
          ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hf)))
          (ancestor K.grid k x m) (predChain K.grid C k m x) (hrow k m x).1
          (hrow k m x).2.1 (centre k m x) rfl (r x m)
        have hCA : Acut * 2^Kcut ≤ A' :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hAcut' : Acut ≤ A' :=
          hCA.trans' (le_mul_of_one_le_right hAcut.le (one_le_pow₀ (by norm_num)))
        refine ⟨hc, fun q => ⟨(hb q).1.trans hAcut', fun y => ⟨?_, ?_⟩⟩⟩
        · exact ((hb q).2 y).1.trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hAcut' (by unfold spinDecay; positivity)))
        · apply ((hb q).2 y).2.trans
          apply ENNReal.ofReal_le_ofReal
          have hlog' := (hlog (helig m hm).1 (helig m hm).2).2.2.2.2.2.2
          have hblog : 0 ≤ Real.log (B (k+m)) :=
            Real.log_nonneg (le_of_lt (hlog (helig m hm).1 (helig m hm).2).2.1)
          have hblog' : 0 ≤ Real.log (b (k+m)) := Real.log_nonneg (le_of_lt (hnB m hm))
          calc
            _ ≤ Acut * spinNoise (b (k+m))^2 * (2*(1+Real.log (B (k+m))))^Kcut := by gcongr
            _ = Acut * 2^Kcut * spinNoise (b (k+m))^2 * (1+Real.log (B (k+m)))^Kcut := by
              rw [mul_pow]
              ring
            _ ≤ _ := by gcongr)
    refine ⟨D, fun j hkj hjN hBj => ?_⟩
    have hj : j-k ≤ h := Nat.le_findGreatest (P := fun m => k+m≤N ∧ Bfloor ≤ B (k+m))
      (by omega) (by rw [Nat.add_sub_of_le hkj]; exact ⟨hjN,hBj⟩)
    exact ⟨fun m hm => hnext m (by omega), SpinPredictionTests.mono (by omega) htest⟩
  · refine ⟨⟨fun _ _ => 0, fun _ _ => 1⟩, fun j hkj hj hBj => ?_⟩
    exact (hkB (hBj.trans (hanti hkj hj))).elim

end SigmaModel.SpinPredictionBounds
