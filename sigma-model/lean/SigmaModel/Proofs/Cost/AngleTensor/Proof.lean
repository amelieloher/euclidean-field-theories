module

public import SigmaModel.Proofs.Cost.AngleTensor.Apply
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Spin.Contraction.HarmonicBounds

/-!
# CostAngleTensor.Stmt

The degree-two assertion of the changes-of-direction lemma (L4999).
The geometric truncation and the projected prediction are from L5020–L5032.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SigmaModel

open CostAngleTensor

noncomputable section

private theorem regular_history {n L : ℕ} {s : StepScales n} (hn : 3 ≤ n)
    (hL : 3 ≤ L) (hs : s.L = L) (hH : 2 ≤ s.H)
    {g : ℕ → StepGrid} {φ : ℝ → ℝ} {Ag : ℕ → ℝ} (hg : g = fun _ => ordinaryGrid φ L)
    (hr : (ordinaryGrid φ L).IsRegular Ag) {b : ℕ → ℝ}
    (hb : ∀ i ≤ s.N, s.InRange i (b i)) (J : ℕ) (hJ : J ≤ s.N) :
    ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i := by
  have hγ : 0 ≤ stiffGamma n s.L := by rw [hs]; exact
    (SpinPredictionBounds.gamma_pos hn (by omega)).le
  intro i hi
  refine ⟨by rw [hg]; exact hr, ?_⟩
  have hh : 0 < s.h i := by
    unfold StepScales.h stepH
    linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (s.N - i))]
  exact lt_of_lt_of_le (by linarith) (hb i (by omega)).1

/-- The second harmonic controls the projected second moment of descendants. -/
theorem CostAngleTensor.proof_of (pred : SpinPrediction.Stmt)
    (fields : SpinErrorFields.Stmt) (grouped : SpinGroupedErrors.Stmt)
    (chords : CostAngleChord.Stmt) : CostAngleTensor.Stmt := by
  intro n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨c, hc, hmat⟩ := harmonic_matrix n (by omega)
  obtain ⟨Cproj, hCproj, hproj⟩ := selected_projection n (by omega) hc hmat
  obtain ⟨Clip, hClip, hLip, _⟩ := SpinContraction.harmonic_bounds n 2 (by omega)
  obtain ⟨Lp, hLp, hPred⟩ := pred n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  obtain ⟨Lf, hLf, hFields⟩ := fields n hn φ hφ F
  obtain ⟨Lg, hLg, hGroup⟩ := grouped n hn φ hφ F
  obtain ⟨Lc, hLc, hChord⟩ := chords n hn φ hφ Ag F cg cs Cst hcg hcs hCst
  let L₀ := max (max Lp Lf) (max Lg Lc)
  refine ⟨L₀, hLp.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L _ hL hdy K A σpoly hA hr κ Cfree O ε P D M₀ hP hM₀
  have hpL : Lp ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hfL : Lf ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hgL : Lg ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hcL : Lc ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hL3 : 3 ≤ L := hLp.trans hpL
  obtain ⟨H₀, hH₀, hChord⟩ := hChord L hcL hdy K A σpoly hA hr κ Cfree O ε P D M₀ hP hM₀
  refine ⟨H₀, hH₀, ?_⟩
  intro H hH q hq
  let p : ℝ≥0 := q.toNNReal
  have hpval : (p : ℝ) = q := Real.coe_toNNReal _ (by linarith)
  have hp : 2 ≤ p := by exact_mod_cast (show (2 : ℝ) ≤ (p : ℝ) by rw [hpval]; exact hq)
  have hp₁ : 1 ≤ p := one_le_two.trans hp
  have hp₂ : 1 ≤ 2 * p := one_le_mul_of_one_le_of_one_le (by norm_num) hp₁
  have hν : 1 + spinNu n 2 < 5 := by linarith [(nu_two_bounds hn).2]
  obtain ⟨A', A₀, Pp, K', d, Cscore, Cmom, hA', hA₀, hPp, hMom, hpred⟩ :=
    hPred L hpL hdy K A σpoly hA hr P D H M₀ hP (hH₀.trans hH) hM₀ 2 5 (by omega) hν
  let Af := max A' (Cmom p)
  obtain ⟨Cf, Pf, hCf, hPf, hf⟩ :=
    hFields L hfL hdy K σpoly A P D H M₀ Af hA 2 p 5 K' (by omega) hp₁ hν
  let Aa := max Af Cf
  obtain ⟨Cg, Pg, hCg, hPg, hg⟩ :=
    hGroup L hgL hdy K σpoly A P D H M₀ Aa hA 2 p 5 K' (by omega) hp hν
  obtain ⟨Cch, Pc, hCch, hPc, hch⟩ := hChord H hH (2 * q) (by linarith)
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hγ := SpinPredictionBounds.gamma_pos hn (show 2 ≤ L by omega)
  have hAa : 0 ≤ Aa := (le_of_lt hA').trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMom2pos := (hMom (2 * p) hp₂).2
  have hlogInv : 0 ≤ (Real.log L)⁻¹ := inv_nonneg.mpr hlog.le
  let U := 1 + Aa + Cg + Cmom (2 * p) + Cch + Cproj + Clip +
    stiffGamma n L + (1 + (Real.log L)⁻¹)
  have hU : 1 ≤ U := by dsimp only [U]; linarith
  have hUa : Aa ≤ U := by dsimp only [U]; linarith
  have hUg : Cg ≤ U := by dsimp only [U]; linarith
  have hUm : Cmom (2 * p) ≤ U := by dsimp only [U]; linarith
  have hUc : Cch ≤ U := by dsimp only [U]; linarith
  have hUproj : Cproj ≤ U := by dsimp only [U]; linarith
  have hUlip : Clip ≤ U := by dsimp only [U]; linarith
  have hUγ : stiffGamma n L ≤ U := by dsimp only [U]; linarith
  have hUlog : 1 + (Real.log L)⁻¹ ≤ U := by dsimp only [U]; linarith
  let W := 10 * U + U ^ 2 * (U + 1)
  let Aest := ‖tensorMatrixCLM n‖ * (8 * U) + U * (W ^ 2 + 10 * U)
  let Q := c⁻¹ * (‖tensorMatrixCLM n‖ * (132 * U ^ 2) + 2 * U * Aest +
    c * (U + 6 * U ^ 2))
  let Pmin := max (max Pp Pf) (max Pg Pc)
  refine ⟨Q, Pmin, by dsimp [Q, Aest, W]; positivity,
    hPp.trans_le ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro Pper hPper
  have hpper : Pp ≤ Pper := (le_max_left _ _).trans ((le_max_left _ _).trans hPper)
  have hfper : Pf ≤ Pper := (le_max_right _ _).trans ((le_max_left _ _).trans hPper)
  have hgper : Pg ≤ Pper := (le_max_left _ _).trans ((le_max_right _ _).trans hPper)
  have hcper : Pc ≤ Pper := (le_max_right _ _).trans ((le_max_right _ _).trans hPper)
  obtain ⟨bp, Bmom, hbp, hBmom, hpred⟩ := hpred Pper hpper
  obtain ⟨bf, hbf, hf⟩ := hf Pper hfper
  obtain ⟨bg, hbg, hg⟩ := hg Pper hgper
  obtain ⟨bc, hbc, hch⟩ := hch Pper hcper
  let Bmin := max (max (max (Bmom p) (Bmom (2 * p))) bf)
    (max (max bg bc) (2 * M₀ + 2))
  have hbp' : bp ≤ Bmin := (hBmom p hp₁).trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨Bmin, hbp.trans_le hbp', ?_⟩
  intro β b B Y s setup J t w _ _ ht hw X hX l h hk hBmin hmargin hlag y
  let j := l + h
  have hB1 : 1 ≤ B j := (hbp.trans_le (hbp'.trans hBmin)).le
  have hBi i (hi : i ≤ j) : B j ≤ B i :=
    SpinPredictionBounds.remaining_anti hn (show 2 ≤ L by omega)
      (setup.strength i (hi.trans (hk.trans hX.le))).2.1
      (setup.strength j (hk.trans hX.le)).2.1 hi
  have hBpos i (hi : i ≤ j) : 0 < B i := (by linarith : 0 < B j).trans_le (hBi i hi)
  have hBlarge i (hi : i ≤ j) : 1 ≤ B i := hB1.trans (hBi i hi)
  have hbmin : 2 * M₀ + 2 ≤ B j :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hBmin)
  have hb i (hi : i ≤ j) : B j / 2 ≤ b i := by
    have hh := abs_le.mp (setup.strength i (hi.trans (hk.trans hX.le))).2.2
    have := hBi i hi
    linarith
  have hbpos i (hi : i ≤ j) : 0 ≤ b i := (by linarith : 0 ≤ B j / 2).trans (hb i hi)
  let t' := towerSide L (t j) j
  let w' := towerSide L (w j) j
  let X' := rectChain t' w'
  have hgrid : K.grid = fun _ => ordinaryGrid φ L := setup.grid
  have hXordinary : X.IsAdmitted (fun _ => ordinaryGrid φ L) s A J := by
    rwa [hgrid] at hX
  obtain ⟨hsides, hX'⟩ := tower_prefix hXordinary hk
  have hX'K : X'.IsAdmitted K.grid s A j := by rw [hgrid]; exact hX'
  have hs0 : t' 0 = t 0 ∧ w' 0 = w 0 := hsides 0 (Nat.zero_le j)
  have hmargin' : LocMargin L s.N j (t' 0) (w' 0) (B j) Pper := by
    rw [hs0.1, hs0.2]
    exact hmargin
  have ht' : 3 ≤ t' 0 := by rw [hs0.1]; exact ht
  have hw' : 3 ≤ w' 0 := by rw [hs0.2]; exact hw
  have hreg := regular_history hn hL3 rfl setup.h_large hgrid hr.1
    (fun i hi => (setup.strength i hi).1) J hX.le
  have hreg' i (hi : i < j) := hreg i (hi.trans_le hk)
  have hsetup := SpinMeanSetup.ofRegular setup
  have hsc : LocChordScales s L P D H M₀ β b B :=
    ⟨rfl, setup.beta_ge, setup.strength_zero, setup.strength⟩
  obtain ⟨R, hR, hD⟩ := hpred β s.N b B Y κ Cfree O ε hsetup.2.1
    setup.form setup.tower setup.step hsc
  obtain ⟨predD, hD⟩ := hD l ((Nat.le_add_right l h).trans (hk.trans hX.le))
  obtain ⟨_, htest, hmoment⟩ := hD j (by omega) (hk.trans hX.le) (hbp'.trans hBmin)
  have hmom := hmoment t' w' hX'K hmargin' p hp₁
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hBmin)))
  have hmom2 := hmoment t' w' hX'K hmargin' (2 * p) hp₂
    ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hBmin)))
  have htf : SpinPredictionTests Cfree B j Af K' predD :=
    htest.mono_budget (le_max_left _ _) hBpos (by omega) hBlarge
  have hmf : SpinPredictionMoments Cfree B j β p 5 Af X' predD :=
    hmom.mono_budget (le_max_right _ _) (by omega) hbpos (fun i hi => (hBpos i hi).le)
  have hta : SpinPredictionTests Cfree B j Aa K' predD :=
    htf.mono_budget (le_max_left _ _) hBpos (by omega) hBlarge
  have hfields := hf s.N β b B Y κ Cfree hsetup l j (by omega)
    (hk.trans hX.le) ((le_max_right _ _).trans (le_max_left _ _) |>.trans hBmin)
    (t j) (w j) hX'K hmargin' predD htf hmf
  have hgroup := hg s.N β b B Y κ Cfree hsetup l j (by omega)
    (hk.trans hX.le)
    ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hBmin)))
    (t j) (w j) hX'K hmargin' predD hta
  have hchords := hch β b B Y setup j t' w' ht' hw' hX'K
  have htestU := hta.mono_budget hUa hBpos (by omega) hBlarge
  have hmomU := hmf.mono_budget ((le_max_left _ _).trans hUa) (by omega) hbpos
    (fun i hi => (hBpos i hi).le)
  have hmom2U := hmom2.mono_budget hUm (by omega) hbpos (fun i hi => (hBpos i hi).le)
  let μ := X'.locHistoryLaw (n := n) K.grid b β j
  have hgroupU (m : ℕ) (hm : m < h) (c : Lattice →₀ ℝ) :
      SpinLpLe μ p (fun q => c.sum fun x a =>
        a • predD.defect X' m x (q ⟨l + m, by omega⟩) (q ⟨l + m + 1, by omega⟩))
        (U * (spinNoise (b (l + m)) *
          Real.sqrt (∑ y, spinAncestorMass (X'.per (l + m)) K.grid l m c y ^ 2) +
          (b (l + m)) ^ (-5 : ℝ) * c.sum (fun _ t => |t|))) := by
    have hf' x : SpinLocalErrors predD β X' m x p 5 Aa :=
      (hfields m (by omega) x).mono_budget (le_max_right _ _) (hbpos _ (by omega))
    have hh := (hgroup m (by omega) hf' c).1
    have hb0 := hbpos (l + m) (by omega)
    exact hh.mono (mul_le_mul_of_nonneg_right hUg (by
      unfold spinNoise Finsupp.sum
      positivity))
  have hchordU (m : ℕ) (hm : m ≤ h) (x : Lattice) (z : X'.Grp j)
      (hz : (X'.per j).proj (ancestor K.grid l x h) = z) :
      SpinLpLe μ (2 * p) (fun q =>
        (q ⟨l + m, by omega⟩ ((X'.per (l + m)).proj (ancestor K.grid l x m)) : Amb n) -
           q ⟨j, by omega⟩ z) (U * Real.sqrt (((h - m : ℕ) : ℝ) / B j)) := by
    let r := h - m
    have hjr : l + m + r = j := by omega
    have hBc : bc ≤ B (l + m + r) := by
      rw [hjr]
      exact (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hBmin))
    have hmar : LocMargin L s.N (l + m + r) (t' 0) (w' 0) (B (l + m + r)) Pper := by
      rwa [hjr]
    have hlag' : (r : ℝ) ≤ 2 * B (l + m + r) ^ (2 / 3 : ℝ) := by
      rw [hjr]
      exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hlag
    let u := (X'.per (l + m)).proj (ancestor K.grid l x m)
    have hAnc := terminal_ancestor K.grid hgrid (show 0 < L by omega)
      hX'K.compatible hm x z hz
    have hc' := hchords (l + m) r (by omega) hBc hmar hlag' u
    have hnorm := chord_reindex hjr le_rfl u z hAnc hc'
    refine ⟨by fun_prop, ?_⟩
    have hq' : ENNReal.ofReal (2 * q) = ((2 * p : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, hpval]
      norm_num
    rw [hq', hjr] at hnorm
    exact hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hUc (Real.sqrt_nonneg _)))
  have hprojU e z v a ha ha' := (hproj e z v a ha ha').trans
    (mul_le_mul_of_nonneg_right hUproj (by positivity))
  have hLipU e v := (hLip e v).trans (mul_le_mul_of_nonneg_right hUlip (norm_nonneg _))
  have hfinal := apply_tensor (X := X') (B := B) (C := Cfree) (β := β) (p := p)
    (K := U) K.grid hgrid predD hn hL3 hp hU hX'K.compatible ⟨Ag, hreg'⟩
    (fun i hi => (setup.strength i (hi.trans (hk.trans hX.le))).2.1) ⟨hB1, hb⟩ hlag
    hUγ hUlog htestU hmomU hmom2U hgroupU hchordU c hc hmat hprojU hLipU
  have hresult := tensorTest_transport hk hsides hn hX.compatible hreg _ _ _ hfinal y
  unfold tensorTest tangentMatrix at hresult
  convert hresult using 1
  congr 1
  funext v
  dsimp only [X]
  congr

end

end SigmaModel

