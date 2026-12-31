module

public import SigmaModel.Statements.Point.Heat
public import SigmaModel.Proofs.Point.HeatCompare.PredictionBound
public import SigmaModel.Proofs.Point.HeatCompare.Filters
public import SigmaModel.Proofs.Point.Square.Square
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupOne
public import SigmaModel.Statements.Spin.Setup
public import SigmaModel.Proofs.Excess.Slope.Bump

/-! PointHeatComparisons, L7680–L7709. The cell mean has the full stiffness normalization;
the point prediction uses the cell stiffness and is rescaled by their amplitude ratio. -/

public section

open MeasureTheory
open scoped ENNReal NNReal
open SigmaModel.PointHeatCompare

namespace SigmaModel

private theorem avg_eq {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Finset V) (S : ℝ) (h : V → E) :
    (((A.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, ((S⁻¹ : ℝ) : ℂ) • h v =
      ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A, h v := by
  rw [← Finset.smul_sum, smul_smul, ← Complex.ofReal_mul, mul_inv]

private theorem rescaled_filter {V I E : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (A : Finset V) (v : V) (S S' : ℝ)
    (hS : 0 < S) (hS' : 0 < S') (hSS' : S' ≤ S)
    (h : V → I → E) (T : E →L[ℂ] E) (K : ℝ)
    (hb : (∑ i, ‖T (((S'⁻¹ : ℝ) : ℂ) • h v i -
      ((((A.card : ℝ) * S')⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, h w i)‖ ^ 2) ≤ K) :
    (∑ i, ‖T (((S⁻¹ : ℝ) : ℂ) • h v i -
      ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, h w i)‖ ^ 2) ≤ K := by
  have h1 : (S' / S) * S'⁻¹ = S⁻¹ := by field_simp
  have h2 : (S' / S) * ((A.card : ℝ) * S')⁻¹ = ((A.card : ℝ) * S)⁻¹ := by
    rw [mul_inv, mul_left_comm, h1, mul_inv]
  have hr (i : I) :
      ((S⁻¹ : ℝ) : ℂ) • h v i - ((((A.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, h w i =
      ((S' / S : ℝ) : ℂ) • (((S'⁻¹ : ℝ) : ℂ) • h v i -
        ((((A.card : ℝ) * S')⁻¹ : ℝ) : ℂ) • ∑ w ∈ A, h w i) := by
    rw [smul_sub, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h1, h2]
  have ha : ‖((S' / S : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one hS).mpr hSS'
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hb
  rw [hr, map_smul, norm_smul]
  apply pow_le_pow_left₀ (by positivity)
  exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _)

private theorem cell_stiffness_le {n : ℕ} (hn : 3 ≤ n) {β r B ell B' : ℝ}
    (h : IsRemaining n β r B) (h' : IsRemaining n β ell B') (hr : r ≤ ell) :
    B' ≤ B := by
  have hlog := Real.log_le_log (by linarith [h.1]) hr
  have hΦ : logLength n B' ≤ logLength n B := by
    rw [h'.2.2.2, h.2.2.2]
    linarith
  exact (logLength_strictMonoOn hn).le_iff_le h'.2.2.1 h.2.2.1 |>.mp hΦ

private theorem prediction_budget {Cp Cm B Bc ell r L : ℝ}
    (hCp : 0 ≤ Cp) (hB : 0 < B) (hBc : B / 2 ≤ Bc) (hell : 0 ≤ ell)
    (hr : 0 < r) (hL : ell ≤ 4 * L * r) :
    2 * (Cp * (ell / r + 1) / Bc.sqrt) ^ 2 + 2 * (Cm / Bc.sqrt) ^ 2 ≤
      (4 * (Cp * (4 * L + 1)) ^ 2 + 4 * Cm ^ 2) / B := by
  have hBcpos : 0 < Bc := by linarith
  have hratio : ell / r + 1 ≤ 4 * L + 1 :=
    add_le_add_left ((div_le_iff₀ hr).mpr hL) 1
  have h1 : 0 ≤ Cp * (ell / r + 1) := by positivity
  have hco := pow_le_pow_left₀ h1 (mul_le_mul_of_nonneg_left hratio hCp) 2
  rw [div_pow, div_pow, Real.sq_sqrt hBcpos.le]
  calc
    _ = (2 * (Cp * (ell / r + 1)) ^ 2 + 2 * Cm ^ 2) / Bc := by ring
    _ ≤ (2 * (Cp * (4 * L + 1)) ^ 2 + 2 * Cm ^ 2) / Bc := by
      apply div_le_div_of_nonneg_right _ hBcpos.le
      linarith only [hco]
    _ ≤ (2 * (Cp * (4 * L + 1)) ^ 2 + 2 * Cm ^ 2) / (B / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hBc
    _ = _ := by ring

theorem PointHeatComparisons.proof_of (hCells : PointHeatCellMoments.Stmt)
    (hPredict : PointPredict.Stmt) (hMean : PointPredictionMean.Stmt) :
    PointHeatComparisons.Stmt := by
  intro n hn a ha l hl
  obtain ⟨φ, hφ⟩ := exists_isBump
  obtain ⟨Ag, F, c₀, c, Cst, L₁, _, _, _, hL₁, hsetup⟩ :=
    RegularSetupOne.proof n hn φ hφ
  obtain ⟨L₂, hL₂, hcells⟩ := hCells n hn a ha l hl
  obtain ⟨L₃, hL₃, hpredict⟩ := hPredict n hn φ Ag F hφ
  obtain ⟨L₄, hL₄, hmean⟩ := hMean n hn φ Ag F hφ
  let k := max (max L₁ L₂) (max L₃ L₄)
  let L := 2 ^ k
  have hk : k ≤ L := (Nat.lt_two_pow_self (n := k)).le
  have h1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have h2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have h3 : L₃ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have h4 : L₄ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  have hL : 4 ≤ L := hL₂.trans h2
  have hdy : IsDyadic L := ⟨k, rfl⟩
  let : NeZero L := ⟨by omega⟩
  obtain ⟨K, σ, κ, G, O, ε, Pcut, _, hs⟩ := hsetup L h1 hdy
  obtain ⟨Dlog, _, hs⟩ := hs Pcut le_rfl
  obtain ⟨A, H, hA, hH, hRules, hs⟩ := hs Dlog le_rfl
  obtain ⟨Cc, Bc₀, hCc, hBc₀, hcell⟩ := hcells L h2 hdy
  obtain ⟨Cp, Cpred, P₁, Kpred, hCp, hCpred, hP₁, hp⟩ :=
    hpredict L h3 hdy K σ A Pcut Dlog H A (by linarith) (by linarith) hRules
      a ha l 2 (1 / 2) hl le_rfl (by norm_num)
  obtain ⟨Cm, P₂, hCm, hP₂, hm⟩ :=
    hmean L h4 hdy K σ A Pcut Dlog H A (by linarith) (by linarith) hRules
      a ha l Kpred 2 (1 / 2) Cpred hl le_rfl (by norm_num) hCpred
  let Pper := max P₁ P₂
  have hPper : 0 < Pper := hP₁.trans_le (le_max_left _ _)
  obtain ⟨Bp₀, hBp₀, hp⟩ := hp Pper (le_max_left _ _)
  obtain ⟨Bm₀, hBm₀, hm⟩ := hm Pper (le_max_right _ _)
  obtain ⟨Bs₀, hBs₀, hsq⟩ := PointSquare.proof n L hn (by omega) H a Pper hH ha hPper
  let B₀ := max Bc₀ (2 * (Cc + H + Bp₀ + Bm₀ + Bs₀ + 1))
  let C := 4 * Cc + 4 * (Cp * (4 * (L : ℝ) + 1)) ^ 2 + 4 * Cm ^ 2 + 1
  refine ⟨C, B₀, by dsimp [C]; positivity, hBc₀.trans (le_max_left _ _), ?_⟩
  intro β r B hrem hB R _ hR hRa x y hxy μ τ S P hP
  have hBpos : 0 < B := by linarith only [hBc₀.trans ((le_max_left _ _).trans hB)]
  have hβ : 0 < β := hBpos.trans_le (hrem.le hn)
  have hr : 0 < r := by linarith only [hrem.1]
  have hτ : 0 < pointTime β r := by unfold pointTime; positivity
  have hbig : 2 * (Cc + H + Bp₀ + Bm₀ + Bs₀ + 1) ≤ B :=
    (le_max_right _ _).trans hB
  obtain ⟨o, j, Bcell, hremc, hclose, hx, hy, hello, helhi, Y, g, dg, hg,
    hU, hUg, hdg⟩ := hcell β r B hrem ((le_max_left _ _).trans hB) R hR hRa x y hxy
  have hc_lo := (abs_le.mp hclose).1
  have hBc : B / 2 ≤ Bcell := by linarith only [hbig, hc_lo, hH, hBp₀, hBm₀, hBs₀]
  have hBcpos : 0 < Bcell := by linarith only [hBc, hBpos]
  have hHc : H ≤ Bcell := by linarith only [hbig, hBc, hCc, hBp₀, hBm₀, hBs₀]
  have hHβ : H ≤ β := hHc.trans (hremc.le hn)
  have hremc' : IsRemaining n β ((L : ℝ) ^ j) Bcell := by
    simpa only [Nat.cast_pow] using hremc
  have hj := grid_index_le hn (by omega : 2 ≤ L) hH hHc hremc'
  obtain ⟨b, Bseq, Yseq, hsβ⟩ := hs H le_rfl β hHβ
  have hsc := hsβ.scales
  have hsm := SpinMeanSetup.ofRegular hsβ
  have hBj : Bseq j = Bcell :=
    isRemaining_unique hn (hsβ.strength j hj).2.1 hremc'
  subst Bcell
  let Bcell := Bseq j
  have hBp : Bp₀ ≤ Bseq j := by linarith only [hbig, hBc, hCc, hH, hBm₀, hBs₀]
  have hBm : Bm₀ ≤ Bseq j := by linarith only [hbig, hBc, hCc, hH, hBp₀, hBs₀]
  have hBs : Bs₀ ≤ Bcell := by linarith only [hbig, hBc, hCc, hH, hBp₀, hBm₀]
  let J := pointTop L j Pper Bcell
  obtain ⟨hjJ, hJN, _, hJR, _⟩ := hsq β hHβ j hj Bcell hremc' hBs
  have hEllR : L ^ j ≤ R := by
    have hn' : (L : ℝ) ^ j ≤ (L : ℝ) ^ J :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ L by omega)) hjJ.le
    exact_mod_cast (show (L : ℝ) ^ j ≤ (R : ℝ) by
      linarith only [hn', hJR, hRa, show 0 ≤ (R : ℝ) by positivity])
  obtain ⟨z, hz⟩ := cell_middle hL hdy hjJ
  let ell := L ^ j
  let side := L ^ J
  let cell := square (ell • z) ell
  let origin := o - toTorus R (ell • z)
  let f := fun v : Site 0 0 => origin + toTorus R v
  let A' := square o ell
  obtain ⟨himage, hinj⟩ := lifted_cell_image hEllR (ell • z) o
  change cell.image f = A' at himage
  change Set.InjOn f (cell : Set (Site 0 0)) at hinj
  obtain ⟨D, Pred, ht, hPred, hMom, hBound⟩ :=
    hp β b Bseq Yseq κ G hsm hsc j hj hBp
  have hgibbs := Bg.TorusDisintegration.proof n (by omega) β R R
  let : IsProbabilityMeasure μ := hgibbs.1
  have hMean' := hm β b Bseq Yseq κ G hsm j hj hBm D Pred ht hPred hMom
    R (torusLaw β R R n) (IsModelLaw.torus R hR hRa) origin z
  have hBound' := hBound R (torusLaw β R R n) (IsModelLaw.torus R hR hRa) origin
  let S' := spinAmplitude n l β Bcell
  have hfilter := prediction_filter (μ := μ) (by omega : 0 < n) hβ hr hBcpos
    hCp.le hCm.le hgibbs origin cell hz hinj Pred hPred hBound' (hMean' hz) P hP
  rw [himage] at hfilter
  have hBcell_le := cell_stiffness_le hn hrem hremc' (by
    push_cast at hello
    linarith only [hello, hr])
  obtain ⟨hS', hS, hSS'⟩ := amplitude_le (l := l) hn hβ hBcpos hBcell_le
  refine ⟨A', hx, hy, ?_⟩
  dsimp only
  simp_rw [avg_eq]
  simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at hU hUg
  have hCdiv : Cc / B ≤ C / B := by
    apply div_le_div_of_nonneg_right _ hBpos.le
    dsimp [C]
    nlinarith only [hCc, sq_nonneg (Cp * (4 * (L : ℝ) + 1)), sq_nonneg Cm]
  refine ⟨hU.trans hCdiv, ?_, ?_⟩
  · intro v hv
    have hb := rescaled_filter A' v S S' hS hS' hSS'
      (fun v i => harmonicL2 μ l v i) _ _ (hfilter v hv)
    refine hb.trans ?_
    have hbudget := prediction_budget (Cm := Cm) hCp.le hBpos hBc
      (Nat.cast_nonneg ell) hr helhi.le
    refine hbudget.trans ?_
    apply div_le_div_of_nonneg_right _ hBpos.le
    dsimp [C]
    linarith only [hCc]
  · have he := lowFilter_comparison hP hτ
      (fun i => ((((A'.card : ℝ) * S)⁻¹ : ℝ) : ℂ) • ∑ v ∈ A', harmonicL2 μ l v i)
      g dg (fun i => (hg i).2.2)
    refine he.trans ?_
    have hC4 : 4 * Cc ≤ C := by
      dsimp [C]
      nlinarith [sq_nonneg (Cp * (4 * (L : ℝ) + 1)), sq_nonneg Cm]
    calc
      _ ≤ 2 * (Cc / B) + 2 * (Cc / B) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hUg (by norm_num))
          (mul_le_mul_of_nonneg_left hdg (by norm_num))
      _ = 4 * Cc / B := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hC4 hBpos.le


end SigmaModel


