module

public import SigmaModel.Proofs.Drift.Schur.AliasAnalytic
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Drift.Schur.PredictionFourier
public import SigmaModel.Proofs.Drift.Schur.RealAlias

/-!
# Identification of the analytic Schur and prediction formulas

The covariance and its prediction provide analytic Fourier series. The real
alias formula identifies these series with the pole-cleared quotients
throughout the box used in L2317–L2334.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

theorem schurIdentification {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B b h : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    (hh : 0 < h) (hb : 0 < b) (hb' : b ≤ r / 4)
    (hbL : b / (L : ℝ) ≤ h)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|))
    (hκh : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (he : ∀ x, κ (-x) = κ x)
    (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hCb : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (hd : ∀ l ∈ (ordinaryGrid φ L).block.erase 0, ∀ p ∈ aliasBox (7 / 2) b,
      aliasDispersion (ordinaryGrid φ L) κ p l ≠ 0)
    (hD₀ : ∀ p ∈ aliasBox (7 / 2) b, aliasDenominator (ordinaryGrid φ L) κ p ≠ 0) :
    let g := ordinaryGrid φ L
    (∀ x, Set.EqOn (waveSymbol (g.pred C x)) (predictionAlias g κ x) (aliasBox (7 / 2) b)) ∧
      Set.EqOn (waveSymbol (g.nextForm C)) (coarseAlias g κ) (aliasBox (7 / 2) b) := by
  intro g
  have hL := hg.lawful.side_pos
  have hblock := ordinaryBlockDigits φ hg.lawful
  have hD : Bg.IsDigitSet g.matᵀ g.block := by
    change Bg.IsDigitSet (ordinaryGrid φ L).matᵀ g.block
    rw [ordinaryMat_transpose]
    exact hblock
  have hzero : (0 : Lattice) ∈ g.block :=
    (ObsGrid.ordinary_mem_block φ (L := L) hL _).mpr fun i => by
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < L
      exact ⟨le_rfl, by exact_mod_cast hL⟩
  have hdet : g.mat.det ≠ 0 := by
    change (ordinaryGrid φ L).mat.det ≠ 0
    rw [ordinaryMat_det]
    exact pow_ne_zero 2 (by exact_mod_cast hL.ne')
  have hCs (x : Lattice) : Summable (fun y => |C x y|) := by
    simpa only [Real.norm_eq_abs] using (ObsFold.cov_abs hC).row x
  obtain ⟨M, _, _, _, hK⟩ := precision_abs_of_summable hg hκ
  have hKr (x : Lattice) : Summable (fun y => |g.precision κ x y|) ∧
      (∑' y, |g.precision κ x y|) ≤ M := by
    simpa only [zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs] using hK.1 x
  obtain ⟨_, hstrip, _, _⟩ := stripKernel hh hκh he
  have hAd (l : Lattice) := aliasDispersion_differentiable (φ := φ) (L := L)
    (r := 7 / 2) hL hbL hstrip.2.1 l
  have hDf := aliasDenominator_differentiable (L := L) hL hAd hd
  have hbox (p : Fin 2 → ℝ) (hp : ∀ i, |p i| < 7 / 2) :
      realMomentum p ∈ aliasBox (7 / 2) b := by
    exact ⟨by simpa [realMomentum] using hp, fun i => by simpa [realMomentum] using hb⟩
  have him (p : Fin 2 → ℝ) (l : Lattice) (i : Fin 2) :
      (Bg.aliasMomentum g.mat (realMomentum p) l i).im = 0 := by
    change (Bg.aliasMomentum (ordinaryGrid φ L).mat (realMomentum p) l i).im = 0
    rw [ordinaryAlias_apply φ (L := L) hL]
    simp [momentumPeriod, realMomentum, Complex.mul_im, ← Complex.ofReal_natCast,
      Complex.div_ofReal_im]
  have hreal (p : Fin 2 → ℝ) (hp : ∀ i, |p i| < 7 / 2) :
      (∀ x, waveSymbol (g.pred C x) (realMomentum p) = predictionAlias g κ x (realMomentum p)) ∧
      waveSymbol (g.nextForm C) (realMomentum p) = coarseAlias g κ (realMomentum p) :=
    predictionAliasReal hg hκ hC hCs (fun x => (hKr x).1) (fun x => (hKr x).2)
      hdet hblock hD hzero p (fun l _ i => him p l i)
      (fun l hl => hd l hl _ (hbox p hp)) (hD₀ _ (hbox p hp))
  have hsub : aliasBox (7 / 2) b ⊆ Bg.momentumStrip (r / 4) :=
    fun _ hp i => (hp.2 i).trans_le hb'
  have hpos : (0 : ℝ) < 7 / 2 := by norm_num
  constructor
  · intro x
    obtain ⟨_, hx, _⟩ := predictionStrip hg hr hB hCb x
    exact aliasBox_identity hpos hb (hx.2.1.mono hsub)
      (predictionAlias_differentiable hL hAd hd hDf hD₀ x) (fun p hp => (hreal p hp).1 x)
  · obtain ⟨_, hS⟩ := nextFormStrip hg hr hB hCb
    have hcoarse : DifferentiableOn ℂ (coarseAlias g κ) (aliasBox (7 / 2) b) := by
      change DifferentiableOn ℂ (fun p => aliasDispersion (ordinaryGrid φ L) κ p 0 /
        aliasDenominator (ordinaryGrid φ L) κ p) (aliasBox (7 / 2) b)
      simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def] using
        (hAd 0).mul (hDf.inv hD₀)
    exact aliasBox_identity hpos hb (hS.2.1.mono hsub) hcoarse (fun p hp => (hreal p hp).2)

end SigmaModel.DriftSchur

