module

public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.AnalyticBox
public import SigmaModel.Proofs.Drift.Schur.CovarianceStructure
public import SigmaModel.Proofs.Drift.Schur.PredictionFourier
public import SigmaModel.Proofs.Bg.Kernels.Strip.ContourShift

/-!
# Contour shift for prediction and its first differences

The uniform bounds in L2334 on the coarse transform give the pointwise
decay in L2338. Translation changes a coarse output site to its offset
from the fine site's block.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem strip_restrict {a b B : ℝ} {f : (Fin 2 → ℂ) → ℂ}
    (h : Bg.StripSymbol a B f) (hba : b ≤ a) :
    Bg.StripSymbol b B f :=
  ⟨h.1, h.2.1.mono fun _ hp i => (hp i).trans_le hba,
    fun p hp => h.2.2 p fun i => (hp i).trans_le hba⟩

private theorem normBound_of_centred {b M : ℝ} (f : (Fin 2 → ℂ) → ℂ)
    (hp : ∀ q n, f (q + momentumPeriod n) = f q)
    (hbound : ∀ p ∈ aliasBox (7 / 2) b, ‖f p‖ ≤ M) :
    ∀ p ∈ Bg.momentumStrip b, ‖f p‖ ≤ M := by
  intro p hps
  obtain ⟨q, n, hq, he⟩ := momentum_center p
  have hqi : ∀ i, |(q i).im| < b := by
    rw [he] at hps
    intro i
    have h := hps i
    simpa only [Pi.add_apply, Complex.add_im, momentumPeriod, Complex.mul_im,
      Complex.ofReal_im, Complex.intCast_im, zero_mul, mul_zero, add_zero] using h
  rw [he, hp]
  exact hbound q ⟨fun i => (hq i).trans_lt (by linarith [Real.pi_lt_d2]), hqi⟩

private theorem predDecayAtDigit {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B b M : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    (hb : 0 < b) (hbr : b ≤ r / 4) (hM : 0 ≤ M)
    {C : Lattice → Lattice → ℝ}
    (hCb : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (x : Lattice)
    (hrow : ∀ p ∈ aliasBox (7 / 2) b, ‖waveSymbol ((ordinaryGrid φ L).pred C x) p‖ ≤ M)
    (hdiff : ∀ i p, p ∈ aliasBox (7 / 2) b →
      (L : ℝ) * ‖waveSymbol ((ordinaryGrid φ L).pred C (x + unitStep i)) p -
        waveSymbol ((ordinaryGrid φ L).pred C x) p‖ ≤ M) (Y : Lattice) :
    |(ordinaryGrid φ L).pred C x Y| +
      L * (∑ i, |(ordinaryGrid φ L).pred C (x + unitStep i) Y -
        (ordinaryGrid φ L).pred C x Y|) ≤ 3 * M * Real.exp (-(b / 2) * euclNorm Y) := by
  let g := ordinaryGrid φ L
  let T := Real.exp (-(b / 2) * euclNorm Y)
  have hL : (0 : ℝ) < L := by exact_mod_cast hg.lawful.side_pos
  obtain ⟨_, _, hc⟩ := Bg.StripCoefficientDecay.proof b 0 le_rfl hb
  have hExp : Real.exp (-(b / 2) * latticeSize Y) ≤ T :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (euclNorm_le_latticeSize Y) (by linarith))
  have hp₀ : |g.pred C x Y| ≤ M * T := by
    obtain ⟨_, hx, hcx⟩ := predictionStrip hg hr hB hCb x
    have hbound := normBound_of_centred (waveSymbol (g.pred C x))
      (waveSymbol_periodic_shift _) hrow
    have hstrip : Bg.StripSymbol b M (waveSymbol (g.pred C x)) :=
      ⟨hx.1, (strip_restrict hx hbr).2.1, hbound⟩
    have hx := (hc M hM _ hstrip).1 Y (b / 2) (by positivity) (by linarith)
    rw [hcx, Complex.norm_real, Real.norm_eq_abs] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hExp hM)
  have hδ (i : Fin 2) : |g.pred C (x + unitStep i) Y - g.pred C x Y| ≤ M / L * T := by
    let f p := waveSymbol (g.pred C (x + unitStep i)) p - waveSymbol (g.pred C x) p
    obtain ⟨_, hx, hcx⟩ := predictionDifferenceStrip hg hr hB hCb x (x + unitStep i)
    have hnorm : ∀ p ∈ aliasBox (7 / 2) b, ‖f p‖ ≤ M / L := fun p hp =>
      (le_div_iff₀ hL).mpr (by
        rw [mul_comm]
        exact hdiff i p hp)
    have hper q n : f (q + momentumPeriod n) = f q := by
      simp only [f, waveSymbol_periodic_shift]
    have hstrip : Bg.StripSymbol b (M / L) f :=
      ⟨hx.1, (strip_restrict hx hbr).2.1, normBound_of_centred f hper hnorm⟩
    have hx := (hc _ (div_nonneg hM hL.le) _ hstrip).1 Y (b / 2) (by positivity) (by linarith)
    rw [hcx, Complex.norm_real, Real.norm_eq_abs] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left hExp (div_nonneg hM hL.le))
  calc
    _ ≤ M * T + L * ∑ _ : Fin 2, M / L * T := add_le_add hp₀
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hδ i) hL.le)
    _ = _ := by
      change _ = 3 * M * T
      simp only [Fin.sum_univ_two]
      field_simp
      ring

theorem predictionDecay {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B b M : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    (hb : 0 < b) (hbr : b ≤ r / 4) (hM : 0 ≤ M)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C)
    (hP : ObsFold.AbsBound ((ordinaryGrid φ L).precision κ))
    (hCb : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (hrow : ∀ x ∈ (ordinaryGrid φ L).block, ∀ p ∈ aliasBox (7 / 2) b,
      ‖waveSymbol ((ordinaryGrid φ L).pred C x) p‖ ≤ M)
    (hdiff : ∀ x ∈ (ordinaryGrid φ L).block, ∀ i p, p ∈ aliasBox (7 / 2) b →
      (L : ℝ) * ‖waveSymbol ((ordinaryGrid φ L).pred C (x + unitStep i)) p -
        waveSymbol ((ordinaryGrid φ L).pred C x) p‖ ≤ M) :
    let g := ordinaryGrid φ L
    ∀ x Y, |g.pred C x Y| +
      L * (∑ i, |g.pred C (x + unitStep i) Y - g.pred C x Y|) ≤
        3 * M * Real.exp (-(b / 2) * euclNorm (g.index x - Y)) := by
  intro g x Y
  obtain ⟨⟨z, X⟩, rfl⟩ := (ordinaryBlockDigits φ hg.lawful).surjective x
  have hidx := movedDigit_index hg.lawful X z
  change g.index (g.mat *ᵥ X + z.val) = X at hidx
  have hp (z : Lattice) :
      g.pred C (g.mat *ᵥ X + z) Y = g.pred C z (Y - X) := by
    have h := prediction_translate (g := g) hg.lawful hP hC X z (Y - X)
    simpa only [sub_add_cancel, add_comm z (g.mat *ᵥ X)] using h
  have hd (i : Fin 2) :
      g.pred C (g.mat *ᵥ X + z.val + unitStep i) Y =
        g.pred C (z.val + unitStep i) (Y - X) := by
    rw [add_assoc, hp]
  change |g.pred C (g.mat *ᵥ X + z.val) Y| +
    L * (∑ i, |g.pred C (g.mat *ᵥ X + z.val + unitStep i) Y -
      g.pred C (g.mat *ᵥ X + z.val) Y|) ≤
      3 * M * Real.exp (-(b / 2) * euclNorm (g.index (g.mat *ᵥ X + z.val) - Y))
  rw [hp, hidx, show X - Y = -(Y - X) by abel, ObsEnergy.euclNorm_neg]
  simp only [hd]
  exact predDecayAtDigit hg hr hB hb hbr hM hCb z (hrow z z.property) (hdiff z z.property) (Y - X)

end SigmaModel.DriftSchur
