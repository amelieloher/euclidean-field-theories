module

public import SigmaModel.Proofs.Spin.Contraction.ReadyPoint
public import SigmaModel.Proofs.Spin.Contraction.ChartTailApplication
public import SigmaModel.Proofs.Spin.Contraction.PolynomialError
public import SigmaModel.Proofs.Spin.Auxiliary.PotentialScales

/-!
# Uniform chart estimates for the contraction
L3439–L3459 and L3470. Choose the side before the size constant J and
choose both before the polynomial orders of the source and potential.
-/

public section

namespace SigmaModel.SpinContraction

open Bg MeasureTheory DriftHighPrediction
open scoped ENNReal

/-- The chart estimates needed for the source apply uniformly under the
order of constants of the contraction statement. -/
theorem uniform_ready_points (hPred : Prediction.Stmt) (hCov : Covariance.Stmt)
    (hIso : Isometry.Stmt) (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (A : ℕ → ℝ) (Fc : FormClass) (c C : ℝ) (hc : 0 < c) :
    ∃ (B : ℝ) (L₀ : ℕ), 0 < B ∧ 3 ≤ L₀ ∧ 8 * (2 : ℝ) ^ 10 * B ≤ L₀ ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ J T H Cv : ℝ, 1 ≤ J ∧ 0 < T ∧ 0 ≤ H ∧ 0 < Cv ∧
    ∀ (σpoly : ℕ → ℕ → ℝ) (C_L A₀ : ℝ) (d : ℕ), 0 < C_L → 0 < A₀ →
    ∀ (K E : ℝ) (k : ℕ), 0 < K → 0 ≤ E →
    ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ b b' : ℝ, b₀ ≤ b → b₀ ≤ b' → |b' - b| ≤ K →
    ∀ (D : SpinAuxiliary L (spinRadius 1 b) n) (O : StepOps Lattice Lattice),
    SpinStepChart φ A Fc c C b σpoly C_L A₀ d D O →
    0 < spinNoise b ∧ spinNoise b' ≤ 2 * spinNoise b ∧
    |spinNoise b| * (2 * D.σ ^ 20) ≤ 1 / 2 ∧
    Cv * (spinNoise b * D.σ ^ 38) ≤ 1 ∧
    ∀ (o : Lattice) (x : spinWindow o (spinRadius 1 b)), x.1 = o →
    ∀ (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
    Y.1 = (ordinaryGrid φ L).index o →
    ∃ (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')),
      ∀ (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n),
      spinGood b' 3 V →
      (stepPoint b b' J D φ o x Y hS V).Ready
        (2 * B / L + Cv * (spinNoise b * D.σ ^ 38)) (2 * B + 1) T H E k := by
  obtain ⟨B₁, L₁, hB₁, _, hwin⟩ := window_prediction_rows hPred n φ A Fc
  obtain ⟨B₂, L₂, hB₂, _, hrow⟩ := realized_quadratic_rows hPred n φ A Fc
  obtain ⟨Babs, L₃, hBabs, habs⟩ := realized_abs_row hPred φ A Fc
  obtain ⟨L₄, hmass⟩ := realized_prediction_mass hPred φ A Fc
  obtain ⟨L₅, _, hpot⟩ := realized_score_jet hIso hn hφ A Fc c C hc
  obtain ⟨L₆, _, hgeo⟩ := SpinAuxWindows.proof φ hφ
  obtain ⟨C₀, hC₀, hchart⟩ := chart_chord_le (n := n)
  let B := max B₁ B₂
  have hB : 0 < B := hB₁.trans_le (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (8 * (2 : ℝ) ^ 10 * B + 432 * B + 2 * B * (C₀ + 1))
  let L₀ := 3 + L₁ + L₂ + L₃ + L₄ + L₅ + L₆ + M
  have hML : (M : ℝ) ≤ L₀ := by exact_mod_cast (show M ≤ L₀ by dsimp [L₀]; omega)
  have hML₀ : 8 * (2 : ℝ) ^ 10 * B ≤ L₀ := by
    nlinarith only [hM, hML, hB, hC₀, mul_nonneg hB.le hC₀]
  refine ⟨B, L₀, hB, by dsimp [L₀]; omega, hML₀, ?_⟩
  intro L _ hL
  have hL₁ : L₁ ≤ L := by dsimp [L₀] at hL; omega
  have hL₂ : L₂ ≤ L := by dsimp [L₀] at hL; omega
  have hL₃ : L₃ ≤ L := by dsimp [L₀] at hL; omega
  have hL₄ : L₄ ≤ L := by dsimp [L₀] at hL; omega
  have hL₅ : L₅ ≤ L := by dsimp [L₀] at hL; omega
  have hL₆ : L₆ ≤ L := by dsimp [L₀] at hL; omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have hML' : (M : ℝ) ≤ L := hML.trans (by exact_mod_cast hL)
  have hMean : 2 * B / L ≤ 1 / (C₀ + 1) := by
    rw [div_le_div_iff₀ hLpos (by positivity : 0 < C₀ + 1)]
    nlinarith only [hM, hML', hB]
  have hBond : 432 * B ≤ L := by
    nlinarith only [hM, hML', hB, mul_nonneg hB.le hC₀]
  obtain ⟨Kcov, hKcov, hcov⟩ := realized_covariance_bounds hCov n φ A Fc L
  obtain ⟨J, T, hJ, hT, hmom⟩ := point_moment_constants n L hKcov.le hB.le hC₀ hMean hchart
  obtain ⟨Csite, hCsite, hsite⟩ := SpinAuxPotential.site_card_bound 1 L le_rfl
  obtain ⟨Vconst, hVconst, hvel⟩ := site_velocity_bound n
  let H := Vconst * Babs * (32 * 4 ^ 20)
  let Cv := 4 * (Babs * (32 * 4 ^ 20)) + 24 * (2 * B + 1)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hCv : 0 < Cv := by dsimp only [Cv]; positivity
  let Ktail := 1 + Kcov + Csite + Babs * (48 * 4 ^ 12)
  have hKtail : 0 < Ktail := by dsimp only [Ktail]; positivity
  obtain ⟨Ctail, ctail, bt, hCt, hct, hbt, htail⟩ := realized_chart_tail n hn Ktail hKtail
  refine ⟨J, T, H, Cv, hJ, hT, hH, hCv, ?_⟩
  intro σpoly C_L A₀ d hCL hA₀ K E k hK hE
  obtain ⟨Bjet, bp, h, hBj, hbp, hjet⟩ :=
    hpot L hL₅ σpoly C_L A₀ (1 + 48 * 4 ^ 12) d hCL hA₀ (by positivity)
  obtain ⟨bg, hbg, hgeom⟩ := hgeo L hL₆ 1 K le_rfl hK
  obtain ⟨br, hbr, hratio⟩ := adjacent_noise_ratio hK
  obtain ⟨bc, hbc, hclip⟩ := noise_mul_log_pow_small 20 (ε := 1 / 4) (by norm_num)
  obtain ⟨bw, hbw, hw⟩ := noise_mul_log_pow_small 12 (ε := (48 * 4 ^ 12)⁻¹) (by positivity)
  obtain ⟨bv, hbv, hv⟩ := noise_mul_log_pow_small 38 (ε := Cv⁻¹) (by positivity)
  obtain ⟨bs, hbs, hs⟩ := noise_mul_log_pow_small (h + 20)
    (ε := (Bjet * ((1 + Babs) * (32 * 4 ^ 20)))⁻¹) (by positivity)
  obtain ⟨be, hbe, he⟩ := noise_mul_log_pow_small h (ε := (2 * Bjet)⁻¹) (by positivity)
  obtain ⟨bf, hbf, hfast⟩ := tail_noise_small (k + 20) 1 hct (mul_nonneg hE hCt.le)
    (ε := 1) (by norm_num)
  let bl := Real.exp (2 * (L + (48 * 4 ^ 12 : ℝ) + 1))
  have hbl : 1 < bl := Real.one_lt_exp_iff.2 (by positivity)
  let b₀ := bt + bp + bg + br + bc + bw + bv + bs + be + bf + bl
  have hb₀ : 1 < b₀ := by
    dsimp only [b₀]
    linarith only [hbt,hbp,hbg,hbr,hbc,hbw,hbv,hbs,hbe,hbf,hbl]
  obtain ⟨hbt',hbp',hbg',hbr',hbc',hbw',hbv',hbs',hbe',hbf',hbl'⟩ :
      bt ≤ b₀ ∧ bp ≤ b₀ ∧ bg ≤ b₀ ∧ br ≤ b₀ ∧ bc ≤ b₀ ∧ bw ≤ b₀ ∧ bv ≤ b₀ ∧ bs ≤ b₀ ∧
        be ≤ b₀ ∧ bf ≤ b₀ ∧ bl ≤ b₀ := by
    dsimp only [b₀]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      linarith only [hbt,hbp,hbg,hbr,hbc,hbw,hbv,hbs,hbe,hbf,hbl]
  clear_value b₀
  refine ⟨b₀, hb₀, ?_⟩
  intro b b' hb hb' hdiff D O hD
  have hDb := hD.1
  have hb1 := hb₀.trans_le hb
  have hb1' := hb₀.trans_le hb'
  have hσlow := hD.2.2.1
  have hσhigh := hD.2.2.2.1
  have hσ : 1 < D.σ := by linarith only [Real.log_pos hb1,hσlow]
  have hlog : Real.log b ≤ 2 * D.σ := by linarith only [hσlow]
  have hLogLarge : 2 * (L + (48 * 4 ^ 12 : ℝ) + 1) ≤ Real.log b :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hb1)).2
      (hbl'.trans hb)
  have hLogLarge' : 2 * (L + (48 * 4 ^ 12 : ℝ) + 1) ≤ Real.log b' :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hb1')).2
      (hbl'.trans hb')
  have hlog' : 1 ≤ Real.log b' := by linarith only [hLogLarge',Nat.cast_nonneg (α := ℝ) L]
  have hr : L ≤ spinRadius 1 b := by
    have hlog1 : 1 ≤ Real.log b := by
      linarith only [hLogLarge,Nat.cast_nonneg (α := ℝ) L]
    have hl : (L : ℝ) ≤ Real.log b := by
      linarith only [hLogLarge,Nat.cast_nonneg (α := ℝ) L]
    have hp : Real.log b ≤ Real.log b ^ 10 := le_self_pow₀ hlog1 (by decide)
    have H : (L : ℝ) ≤ (⌈Real.log b ^ 10⌉₊ : ℝ) := (hl.trans hp).trans (Nat.le_ceil _)
    simpa only [spinRadius, one_mul, Nat.ceil_natCast] using
      (Nat.cast_le.mp H : L ≤ ⌈Real.log b ^ 10⌉₊)
  have hlarge : (48 * 4 ^ 12 : ℝ) * D.σ ^ 12 < D.σ ^ 20 := by
    have hσlarge : (48 * 4 ^ 12 : ℝ) < D.σ := by
      linarith only [hlog,hLogLarge,Nat.cast_nonneg (α := ℝ) L]
    have hpow : D.σ ≤ D.σ ^ 8 := le_self_pow₀ hσ.le (by decide)
    have H := mul_lt_mul_of_pos_right (hσlarge.trans_le hpow) (pow_pos (zero_lt_one.trans hσ) 12)
    rwa [show D.σ ^ 8 * D.σ ^ 12 = D.σ ^ 20 by ring] at H
  obtain ⟨hg, hg', hrat, _, hlogratio⟩ := hratio b b'
    (hbr'.trans hb) (hbr'.trans hb') hdiff
  have hratio' : spinNoise b' ≤ 2 * spinNoise b := (div_le_iff₀ hg).mp hrat
  have hnoise₁ : spinNoise b ≤ 1 := by
    unfold spinNoise
    exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith only [hb1] : (1 : ℝ)^2 ≤ b))
  have hσ₀ := zero_le_one.trans hσ.le
  have hclip' : |spinNoise b| * (2 * D.σ ^ 20) ≤ 1 / 2 := by
    rw [abs_of_nonneg hg.le]
    have hh := hclip b D.σ (hbc'.trans hb) hσ₀ hσhigh
    nlinarith only [hh]
  have hwsmall : spinNoise b * ((48 * 4 ^ 12 : ℝ) * D.σ ^ 12) ≤ 1 := by
    have hh := hw b D.σ (hbw'.trans hb) hσ₀ hσhigh
    have H := (le_div_iff₀ (show 0 < (48 * 4 ^ 12 : ℝ) by positivity)).mp
      (show spinNoise b * D.σ ^ 12 ≤ 1 / (48 * 4 ^ 12) by simpa only [one_div] using hh)
    nlinarith only [H]
  have hvsmall : Cv * (spinNoise b * D.σ ^ 38) ≤ 1 := by
    have hh := hv b D.σ (hbv'.trans hb) hσ₀ hσhigh
    rw [mul_comm]
    exact (le_div_iff₀ hCv).mp (by simpa only [one_div] using hh)
  have hssmall : Bjet * ((1 + Babs) * (32 * 4 ^ 20)) *
      (spinNoise b * D.σ ^ (h + 20)) ≤ 1 := by
    have hh := hs b D.σ (hbs'.trans hb) hσ₀ hσhigh
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < Bjet * ((1 + Babs) * (32 * 4 ^ 20)))).mp
      (by simpa only [one_div] using hh)
  have heSmall : Bjet * spinNoise b ^ 2 * D.σ ^ h ≤ 1 / 2 := by
    have hh := he b D.σ (hbe'.trans hb) hσ₀ hσhigh
    have H := (le_div_iff₀ (by positivity : 0 < 2 * Bjet)).mp
      (show spinNoise b * D.σ ^ h ≤ 1 / (2 * Bjet) by simpa only [one_div] using hh)
    have H' := mul_le_mul_of_nonneg_left hnoise₁
      (show 0 ≤ Bjet * spinNoise b * D.σ ^ h by positivity)
    nlinarith only [H, H']
  have ⟨hP, hdiag⟩ := hcov b c C σpoly C_L A₀ d D O hc hD
  have hcard := (hsite b D.σ hb1.le hσ.le hlog).1
  have hAbs := habs L hL₃ n b c C σpoly C_L A₀ d D O hD
  have hMass := hmass L hL₄ n b c C σpoly C_L A₀ d D O hD
  have hm₀ : 0 ≤ Babs * (48 * 4 ^ 12) := by positivity
  have hKc : Kcov ≤ Ktail := by dsimp only [Ktail]; linarith only [hCsite, hm₀]
  have hKC : Csite ≤ Ktail := by dsimp only [Ktail]; linarith only [hKcov, hm₀]
  have hKm : Babs * (48 * 4 ^ 12) ≤ Ktail := by
    dsimp only [Ktail]
    linarith only [hKcov,hCsite]
  have hDcopy := hD
  obtain ⟨_, _, _, _, Kr, i, κ, C₀', ε, ε', hgEq, _, hreal⟩ := hDcopy
  have hreg := hreal.1.grid
  rw [hgEq] at hreg
  obtain ⟨U, hU, hUa⟩ := realized_action_continuation D hreal
  refine ⟨hg, hratio', hclip', hvsmall, ?_⟩
  intro o x hx Y hY
  have hS := (hgeom b b' (hbg'.trans hb) (hbg'.trans hb') hdiff o).1
  have hOut : spinOutputRadius 1 b' = spinRadius 1 b' := by
    have hceil : ⌈(2 : ℝ)⁻¹⌉₊ = 1 := by
      apply le_antisymm (Nat.ceil_le.mpr (by norm_num))
      by_contra h
      have hzero : ⌈(2 : ℝ)⁻¹⌉₊ = 0 := by omega
      have H := Nat.ceil_eq_zero.mp hzero
      norm_num at H
    simp [spinOutputRadius, hceil]
  rw [hOut] at hS
  refine ⟨hS, ?_⟩
  intro V hV
  let P := stepPoint b b' J D φ o x Y hS V
  have hPb : P.D.b = b := hDb
  have hPs : P.D.σ = D.σ := rfl
  change P.Ready (2 * B / L + Cv * (spinNoise b * D.σ ^ 38)) (2 * B + 1) T H E k
  have hwindow (w : (spinAux L (spinRadius 1 b)).Grp 1 → Amb n)
      (hw : ∀ y, ‖w y‖ ≤ euclNorm (((spinAux L (spinRadius 1 b)).per 1).lift y) ^ 2) :=
    hwin L hL₁ b c C σpoly C_L A₀ d D O hD o w hw
  have hwin' (w : (spinAux L (spinRadius 1 b)).Grp 1 → Amb n)
      (hw : ∀ y, ‖w y‖ ≤ euclNorm (((spinAux L (spinRadius 1 b)).per 1).lift y) ^ 2) :
      let v := fun x : Lattice => ∑ y, D.ops.pred (inputLabel (ordinaryGrid φ L) o x) y • w y
      ‖v o‖ ≤ B ∧ ∀ z, ‖v z - v o‖ ≤ B / L * euclNorm (z - o) ^ 2 := by
    obtain ⟨H₁, H₂⟩ := hwindow w hw
    exact ⟨H₁.trans (le_max_left _ _), fun z => (H₂ z).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hLpos.le)
        (sq_nonneg _))⟩
  have hrat' : spinNoise b' / spinNoise D.b ≤ 2 := by rw [hDb]; exact hrat
  have hgg : 0 < spinNoise D.b := by rw [hDb]; exact hg
  have hclipD : |spinNoise D.b| * (2 * D.σ ^ 20) ≤ 1 / 2 := by rw [hDb]; exact hclip'
  have hrows := point_row_bounds D φ o x hx Y hY hS V hV hb1' hJ hlog'
    (hlogratio.trans (by linarith only [hlog])) hσ.le hgg hrat' hB.le hwin' hAbs
  obtain ⟨hA, hA', hhem, _, hws, hroom⟩ := point_output_geometry D φ o x Y hY hS V hV
    hb1' hJ hlog' (hlogratio.trans (by linarith only [hlog])) hσ.le hgg hrat'
    (by rw [hDb]; exact hwsmall) hlarge
  have hW : ContDiff ℝ 1 P.potential :=
    reducedPotential_smooth D (ordinaryGrid φ L) (by omega : 2 ≤ n) hreg
      (by rw [hDb]; exact zero_lt_one.trans hb1) P.pole (zero_lt_one.trans hσ)
      (hclipD.trans_lt (by norm_num)) U hU hUa
  have hJet : ∀ z v, ‖v‖ ≤ (1 + 48 * 4 ^ 12) * D.σ ^ 12 →
      |P.potential (z,v)| + ‖fderiv ℝ P.potential (z,v)‖ ≤ Bjet * spinNoise b ^ 2 * D.σ ^ h :=
    fun z v hv => hjet b (hbp'.trans hb) D O hD P.pole v hv z
  have hWsmall (z : Src L (spinRadius 1 b) n) : |P.potential (z, P.coords)| ≤ 1 / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (hJet z _ hroom.le)).trans heSmall
  have hnear (x x' : (spinAux L (spinRadius 1 b)).Grp 0)
      (w : (spinAux L (spinRadius 1 b)).Grp 1 → Amb n)
      (hw : ∀ y, ‖w y‖ ≤ ((spinAux L (spinRadius 1 b)).per 1).dist
        (((spinAux L (spinRadius 1 b)).per 0).blockOf (ordinaryGrid φ L)
          ((spinAux L (spinRadius 1 b)).per 1) x) y ^ 2)
      (hd : ((spinAux L (spinRadius 1 b)).per 0).dist x x' ≤ L) :
      ‖(∑ y, D.ops.pred x' y • w y) - ∑ y, D.ops.pred x y • w y‖ ≤
        B / L * ((spinAux L (spinRadius 1 b)).per 0).dist x x' :=
    ((hrow L hL₂ b c C σpoly C_L A₀ d D O hD x w hw).2.1 x' hd).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hLpos.le)
        (dist_nonneg _ _ _))
  have hmb := mean_internal_bonds D φ hr hreg.lawful o hb1' hgg hrat' Y hY hS V hV
    hB.le hMass hnear
  have hmb' (d : _ × _) (hd : d ∈ spinBonds (spinWindow o (spinRadius 1 b))) :
      ‖(WithLp.toLp 2 fun j : Fin n => P.mean (P.inLabel d.2,j) -
        P.mean (P.inLabel d.1,j) : Amb n)‖ ≤ Real.log b ^ 2 / 3 := by
    refine (hmb d hd).trans ?_
    have hlo := Real.log_nonneg hb1'.le
    have hll : Real.log b' ^ 2 ≤ 4 * Real.log b ^ 2 := by
      have H := pow_le_pow_left₀ hlo hlogratio 2
      nlinarith only [H]
    have hBdiv : B / L ≤ 1 / 432 := (div_le_iff₀ hLpos).2 (by linarith only [hBond])
    calc
      _ ≤ 36 * (4 * Real.log b ^ 2) * (1 / 432) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hll (by norm_num1)) hBdiv
          (div_nonneg hB.le hLpos.le)
          (mul_nonneg (by norm_num1) (mul_nonneg (by norm_num1) (sq_nonneg _)))
      _ = _ := by ring
  have hdiag' (x : (spinAux L (spinRadius 1 b)).Grp 0) (j : Fin n) :
      P.covariance (x,j) (x,j) ≤ Ktail ∧ |P.mean (x,j)| ≤ Ktail * D.σ ^ 12 := by
    refine ⟨(hdiag (x,j)).trans hKc, ?_⟩
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (P.meanAt x) j).trans
      ((hrows.meanSup x).trans (mul_le_mul_of_nonneg_right hKm (by positivity)))
  have hWm : Measurable (fun z => P.potential (z, P.coords)) :=
    (hW.continuous.comp (continuous_id.prodMk continuous_const)).measurable
  obtain ⟨hprob, hdom, hbad, htailbd⟩ := htail b D.σ
    (hbt'.trans hb) hσlow hσhigh o P.inLabel P.pole P.covariance
    P.mean (fun z => P.potential (z,P.coords)) (hcard.trans
      (mul_le_mul_of_nonneg_right hKC (by positivity))) hP hdiag' hmb' hWm hWsmall
  have hprob' : IsProbabilityMeasure P.law := hprob
  have hdom' : P.law ≤ ENNReal.ofReal (Real.exp 2) • gaussianCoords P.mean P.covariance := hdom
  have hbad' : MeasurableSet P.bad := by
    unfold PredictionPoint.bad PredictionPoint.q
    rw [show P.D.b = b from hDb]
    exact hbad
  have htail' : P.law P.bad ≤ ENNReal.ofReal (Ctail * Real.exp (-ctail * D.σ ^ 4)) := by
    unfold PredictionPoint.bad PredictionPoint.q
    rw [show P.D.b = b from hDb]
    exact htailbd
  have htailReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail'
  rw [ENNReal.toReal_ofReal (by positivity)] at htailReal
  have htailFinal : E * D.σ ^ (k + 20) * (P.law P.bad).toReal ≤ spinNoise b := by
    have H := hfast b D.σ (hbf'.trans hb) hσlow
    refine (mul_le_mul_of_nonneg_left htailReal (by positivity)).trans ?_
    calc
      _ = E * Ctail * D.σ ^ (k + 20) * Real.exp (-ctail * D.σ ^ 4) := by ring
      _ ≤ _ := by simpa only [one_mul, pow_one] using H
  have hMom := hmom P rfl hgg (zero_lt_one.trans hσ) hclipD hA hrows hP hdiag hprob' hdom'
  refine ⟨hσ, by rw [hPb]; exact hb1, hgg, by rw [hPb]; exact hnoise₁, hclipD,
    hA, hA', hhem, hws, hroom,
    hW, ⟨_, hJet⟩, hP, hprob', hMom, hbad', by rw [hPb]; exact htailFinal, ?_, ?_, ?_⟩
  · apply P.point_score_bound (k := h) (Bjet := Bjet) hrows hBabs.le hBj.le
      (zero_lt_one.trans hσ) hgg
    · intro z
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hJet z _ hroom.le) |>.trans_eq
        (by rw [hPb, hPs])
    · rw [hPb]
      exact hssmall
  · have HV := P.point_velocity hrows hB hBabs.le hσ hgg hclipD
      (by rw [hPb]; exact hlog) (by rw [hPb]; exact hb1) (le_refl Cv)
      (by rw [hPb]; exact hvsmall)
    simpa only [hPb, hPs] using HV
  · exact P.point_global_velocity hrows hBabs.le hVconst hvel (zero_lt_one.trans hσ) hgg hclipD

end SigmaModel.SpinContraction



