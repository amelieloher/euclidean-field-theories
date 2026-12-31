module

public import YMFlow.M456.Statements.Restrict
public import YMFlow.M456.Statements.Local
public import YMFlow.M2.Statements.Linear
public import YMFlow.M1.Statements.Basics
public import YMFlow.M456.Proofs.SeparatedTest.Assembly
public import YMFlow.M456.Proofs.SeparatedTest.SUBound
public import YMFlow.Lib.Gaussian.PK1
public import YMFlow.Lib.Misc.Misc10
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Taylor.Taylor25

/-!
# l.separatedtest (Lemma 13.6, 13:378-434)

The last step of the proof of Lemma 13.6: the Gaussian field with covariance `C_m` exists, since `C_m` is the
covariance kernel of a good symbol by l.km (i) (`Lib.Gaussian.goodSym_transInv`, `Lib.Gaussian.kernPsd_cov`,
`Lib.SUChart.exists_lieField`); its fourth moments are given by Wick's formula (`Lib.Gaussian.coord_mul4_field`);
then `level` (`SeparatedTest/Assembly.lean`) is applied at each level with one choice of the constants.

The constants: `c = d/(32π⁴K₁⁸)` with `K₁ = 1/ε_* + R_* + 2`, `d = N² - 1`; `C` the largest of the thresholds.
-/

public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.SeparatedTest

open YMFlow

theorem exitLevels_and {N : ℕ} {ε : ℝ} {K : Construction N ε} {θ Cx βss : ℝ}
    {P Q : (Fl : Flow K) → (m : ℕ) → Fl.Def m → Prop} (hP : M456.ExitLevels K θ Cx βss P)
    (hQ : M456.ExitLevels K θ Cx βss Q) : M456.ExitLevels K θ Cx βss fun Fl m hm => P Fl m hm ∧ Q Fl m hm := by
  intro δ j βbar h1 β h2 M h3 Fl h4 m h5
  obtain ⟨hm, hp⟩ := hP δ j βbar h1 β h2 M h3 Fl h4 m h5
  obtain ⟨_, hq⟩ := hQ δ j βbar h1 β h2 M h3 Fl h4 m h5
  exact ⟨hm, hp, hq⟩

theorem dN_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Lib.Taylor.nC N := by
  unfold Lib.Taylor.nC
  rw [Fintype.card_fin, Lib.SUChart.finrank_lie]
  have : 1 < N ^ 2 := by nlinarith
  exact_mod_cast Nat.sub_pos_of_lt this

/-- The side of the torus beats `4α^{θ₀}` at large `α` (s.side). -/
theorem side_beats {N : ℕ} {ε : ℝ} {K : Construction N ε} (hSide : Side.Stmt N ε K) :
    ∃ A0 : ℝ, 1 ≤ A0 ∧ ∀ (Fl : Flow K) (m : ℕ), Fl.Def m → A0 ≤ Fl.βs m →
      4 * Fl.βs m ^ theta0 < (((Fl.side m : ℕ+) : ℕ) : ℝ) := by
  have hκ : 0 < kappa N := by
    have : (0 : ℝ) < N := by have := K.two_le_N; positivity
    unfold kappa
    positivity
  obtain ⟨A0, hA0, hexp⟩ := exp_beats hκ (K.βstar + kappa N * Real.log K.b)
  refine ⟨A0, hA0, fun Fl m hm hα => ?_⟩
  obtain ⟨-, h1, h2⟩ := hSide Fl m hm
  have hα1 : 1 ≤ Fl.βs m := hA0.trans hα
  have hθ : Fl.βs m ^ theta0 ≤ Fl.βs m := by
    calc Fl.βs m ^ theta0 ≤ Fl.βs m ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hα1 (by unfold theta0; norm_num)
      _ = Fl.βs m := Real.rpow_one _
  have h3 := hexp _ hα
  rw [← sub_sub] at h3
  linarith

/-- The thresholds: one `C` above all of them. -/
theorem exists_C (A0 x1 x2 x3 x4 x5 x6 : ℝ) (hA0 : 1 ≤ A0) : ∃ C : ℝ, 1 ≤ C ∧ A0 ≤ C ∧ x1 ≤ C ∧ x2 ≤ C ∧
    x3 ≤ C ∧ x4 ≤ C ∧ x5 ≤ C ∧ x6 ≤ C := by
  refine ⟨A0 + |x1| + |x2| + |x3| + |x4| + |x5| + |x6|, ?_⟩
  have := abs_nonneg x1; have := abs_nonneg x2; have := abs_nonneg x3
  have := abs_nonneg x4; have := abs_nonneg x5; have := abs_nonneg x6
  refine ⟨by linarith, by linarith, by linarith [le_abs_self x1], by linarith [le_abs_self x2],
    by linarith [le_abs_self x3], by linarith [le_abs_self x4], by linarith [le_abs_self x5],
    by linarith [le_abs_self x6]⟩

/-- **l.separatedtest** (Lemma 13.6, 13:378-434). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M456.MovingMoments.Stmt N ε K) → (_root_.YMFlow.M456.Sixth.Stmt N ε K) →
    (_root_.YMFlow.M2.MaxwellCone.Stmt N ε K) → (_root_.YMFlow.M2.KmAll.Stmt N ε K) →
    (_root_.YMFlow.Side.Stmt N ε K) → (_root_.YMFlow.Facts.SU.Stmt N) →
    _root_.YMFlow.M456.SeparatedTest.Stmt N ε K := by
  intro N ε K hMM hS hMC hKm hSide hSU θ hθ Cx hCx
  obtain ⟨CMM, hCMM, hMMl⟩ := hMM θ hθ Cx hCx
  obtain ⟨hT, hSb⟩ := hS
  obtain ⟨C6, hC6, h6l⟩ := hSb θ hθ Cx hCx
  obtain ⟨-, -, ⟨εs, Rs, hεs, hεs8, hRs, hcone⟩, -⟩ := hMC
  obtain ⟨-, -, c, ν, CK, hc, -, -, hCK, hbody, -⟩ := hKm
  obtain ⟨Cρ, -, hρ⟩ := rho_sub_half_le hSU K.two_le_N
  obtain ⟨A0, hA0, hside⟩ := side_beats hSide
  obtain ⟨C, hC, hC0, hC1, hC2, hC3, hC4, hC5, hC6'⟩ := exists_C A0 ((3 * K1 εs Rs) ^ 8 * CMM)
    (Lib.Taylor.nC N ^ 2 * (2 + 2 * CK) * ((3 * K1 εs Rs) ^ 8 * CMM)) ((Cρ ^ 2 * C6 ^ 6 + Vb N CK) / 2) (Vb N CK)
    (K1 εs Rs + 1) CMM hA0
  have hK : 0 < K1 εs Rs := by unfold K1; positivity
  have hd := dN_pos K.two_le_N
  refine ⟨Lib.Taylor.nC N / (32 * Real.pi ^ 4 * K1 εs Rs ^ 8), C, by positivity, by linarith, fun βss => ?_⟩
  intro δ j βbar h1 β h2 M h3 Fl h4 m h5
  obtain ⟨hm, hMMm, h6m⟩ := exitLevels_and (hMMl βss) (h6l βss) δ j βbar h1 β h2 M h3 Fl h4 m h5
  refine ⟨hm, fun hCα R hR hR8 => ?_⟩
  haveI := Lib.Misc.isProbabilityMeasure_law Fl m hm
  have hGS := Lib.Gaussian.goodSym_transInv hc hCK (hbody m 0).1
  obtain ⟨X, hX⟩ := Lib.SUChart.exists_lieField (N := N) (Lib.Gaussian.kernPsd_cov hGS)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hR8' : (0 : ℝ) ≤ (R : ℝ) ^ 8 := by positivity
  have hRR : (R : ℝ) ≤ (R : ℝ) ^ 8 := le_self_pow₀ hR1 (by norm_num)
  have r1 := mul_le_mul_of_nonneg_right hC1 hR8'
  have r2 := mul_le_mul_of_nonneg_right hC5 hR8'
  have r3 := mul_le_mul_of_nonneg_left hRR (by linarith : (0 : ℝ) ≤ K1 εs Rs + 1)
  obtain ⟨w, s, hdisj, Ft, hdep, hck, hgi, hvar, hcov⟩ := level hT (by linarith) hC6.le hCK.le hCMM.le hεs
    hεs8 hRs (h6m.1 (plaq0 _)) (fun V => (hρ V).1) hGS (hcone m) hX (Lib.Gaussian.coord_mul4_field Lib.Misc.momentStmt hX)
    (fun z => (hMMm (by linarith) z _ _ _ X inferInstance hX).1) hR (r1.trans hR8) (by nlinarith)
    (hside Fl m hm (by linarith))
  refine ⟨w, s, hdisj, Ft, hdep, hck, hgi, hvar.trans hC4, ?_⟩
  have hα0 : 0 < Fl.βs m := by linarith
  have e1 := mul_le_mul_of_nonneg_right hC2
    (mul_nonneg hR8' (Real.rpow_pos_of_pos hα0 (-theta0)).le)
  have e2 := mul_le_mul_of_nonneg_right hC3 (Real.rpow_pos_of_pos hα0 (-(1 / 2 : ℝ))).le
  linarith

end YMFlow.M456.Proofs.SeparatedTest
