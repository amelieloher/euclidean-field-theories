module

public import SigmaModel.Proofs.Drift.Schur.Grid
public import SigmaModel.Proofs.Drift.Schur.Resolvent
public import SigmaModel.Proofs.Obs.Energy.Geometry
public import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# The coarse Fourier transform of the prediction

The covariance bound at L2339 gives the initial analyticity of each row of
prediction. The alias estimate at L2334 is used subsequently to get a bound
uniform in the side and to include the fine differences.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem euclNorm_ordinaryMat (φ : ℝ → ℝ) (L : ℕ) (Y : Lattice) :
    euclNorm ((ordinaryGrid φ L).mat *ᵥ Y) = (L : ℝ) * euclNorm Y := by
  simp only [euclNorm, ordinaryMat_apply, Int.cast_mul, Int.cast_natCast, mul_pow,
    ← mul_add, Real.sqrt_mul (sq_nonneg (L : ℝ))]
  rw [Real.sqrt_sq (Nat.cast_nonneg _)]

private theorem ordinaryDigit_norm_le {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {k : Lattice} (hk : k ∈ (ordinaryGrid φ L).block) :
    euclNorm k ≤ 2 * (L : ℝ) := by
  have hk' := (ObsGrid.ordinary_mem_block φ hL k).mp hk
  have hc (i : Fin 2) : |(k i : ℝ)| ≤ L := by
    have h0 : (0 : ℝ) ≤ k i := by exact_mod_cast (hk' i).1
    rw [abs_of_nonneg h0]
    exact le_of_lt (by exact_mod_cast (hk' i).2)
  refine (euclNorm_le_latticeSize k).trans ?_
  rw [latticeSize, Fin.sum_univ_two, two_mul]
  exact add_le_add (hc 0) (hc 1)

private theorem predInitialPointwise {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (x Y : Lattice) :
    |(ordinaryGrid φ L).pred C x Y| ≤
      (B * (L : ℝ) ^ 2 * Real.exp (r * (euclNorm x / L + 2))) *
        Real.exp (-r * euclNorm Y) := by
  let g := ordinaryGrid φ L
  let w := B * (L : ℝ) ^ 2 * Real.exp (r * (euclNorm x / L + 2)) *
    Real.exp (-r * euclNorm Y)
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.lawful.side_pos
  have hpoint (k : Lattice) (hk : k ∈ g.block) : |C x (g.mat *ᵥ Y + k)| ≤ w := by
    have hd := ObsEnergy.euclNorm_add_le (-(x - (g.mat *ᵥ Y + k))) (x - k)
    rw [show -(x - (g.mat *ᵥ Y + k)) + (x - k) = g.mat *ᵥ Y by abel,
      ObsEnergy.euclNorm_neg, euclNorm_ordinaryMat] at hd
    have hk' := ordinaryDigit_norm_le hg.lawful.side_pos hk
    have hsub := ObsEnergy.euclNorm_add_le x (-k)
    rw [← sub_eq_add_neg, ObsEnergy.euclNorm_neg] at hsub
    have he : -r * euclNorm (x - (g.mat *ᵥ Y + k)) / L ≤
        r * (euclNorm x / L + 2) + -r * euclNorm Y := by
      rw [div_le_iff₀ hL]
      field_simp
      change euclNorm k ≤ 2 * (L : ℝ) at hk'
      linarith only [hd, hsub, hk']
    refine (hC x (g.mat *ᵥ Y + k)).trans ?_
    unfold w
    rw [mul_assoc (B * (L : ℝ) ^ 2), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
  unfold StepGrid.pred
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ g.block, w * g.weight k := by
      apply Finset.sum_le_sum
      intro k hk
      have hw := ObsEnergy.grid_weight_nonneg hg k
      rw [abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_right (hpoint k hk) hw
    _ = w := by
      rw [← Finset.mul_sum, ← Finset.sum_coe_sort g.block g.weight,
        ObsEnergy.grid_weight_sum hg, mul_one]

theorem predWeightedSummable {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (x : Lattice) :
    Summable (fun Y => Real.exp (r / 4 * latticeSize Y) * |(ordinaryGrid φ L).pred C x Y|) := by
  let M := B * (L : ℝ) ^ 2 * Real.exp (r * (euclNorm x / L + 2))
  refine ((latticeExpSummable (r / 2) (half_pos hr)).mul_left M).of_nonneg_of_le
    (fun _ => by positivity) fun Y => ?_
  refine (mul_le_mul_of_nonneg_left (predInitialPointwise hg hr hB hC x Y)
    (Real.exp_pos _).le).trans ?_
  calc
    _ = M * Real.exp (r / 4 * latticeSize Y + -r * euclNorm Y) := by
      rw [Real.exp_add]
      dsimp [M]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by dsimp [M]; positivity)
      have hl := mul_le_mul_of_nonneg_left (latticeSize_le_twice_euclNorm Y) hr.le
      linarith only [hl]

theorem predictionStrip {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (x : Lattice) :
    ∃ M : ℝ, Bg.StripSymbol (r / 4) M (waveSymbol ((ordinaryGrid φ L).pred C x)) ∧
      Bg.planeCoeff (fun p => waveSymbol ((ordinaryGrid φ L).pred C x) (realMomentum p)) =
        fun y => ((ordinaryGrid φ L).pred C x y : ℂ) := by
  have hsum := predWeightedSummable hg hr hB hC x
  have hs : Summable (fun y => Real.exp (r / 4 * latticeSize y) *
      ‖((ordinaryGrid φ L).pred C x y : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsum
  obtain ⟨hw, _, hc⟩ := Bg.KernelSymbol.proof (r / 4) _ (by positivity)
    (fun y => ((ordinaryGrid φ L).pred C x y : ℂ)) hs le_rfl
  exact ⟨_, hw, hc⟩

theorem nextFormWeightedSummable {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L)) :
    Summable (fun Z => Real.exp (r / 4 * latticeSize Z) * |(ordinaryGrid φ L).nextForm C Z|) := by
  let g := ordinaryGrid φ L
  let W (Z : Lattice) := Real.exp (r / 4 * latticeSize Z)
  let δ (Z : Lattice) := if Z = 0 then (1 : ℝ) else 0
  have hδ : Summable δ := summable_of_ne_finset_zero (s := {0}) (by
    intro Z hZ
    simp [δ, show Z ≠ 0 from by simpa using hZ])
  let f (k Z : Lattice) := g.weight k * (W Z * |g.pred C k Z|)
  have hf (k : Lattice) : Summable (f k) :=
    (predWeightedSummable hg hr hB hC k).mul_left _
  have hF : Summable (fun Z => ∑ k ∈ g.block, f k Z) := summable_sum (fun k _ => hf k)
  refine (hδ.add hF).of_nonneg_of_le (fun _ => by positivity) fun Z => ?_
  have h0 : W Z * |δ Z| = δ Z := by
    by_cases h : Z = 0 <;> simp [δ, W, h, latticeSize]
  change W Z * |δ Z - ∑ k ∈ g.block, g.weight k * g.pred C k Z| ≤
    δ Z + ∑ k ∈ g.block, f k Z
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add, h0]
  apply add_le_add_right
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    unfold f
    rw [abs_mul, abs_of_nonneg (ObsEnergy.grid_weight_nonneg hg k)]
    ring

theorem nextFormStrip {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L)) :
    ∃ M : ℝ, Bg.StripSymbol (r / 4) M (waveSymbol ((ordinaryGrid φ L).nextForm C)) := by
  have hsum := nextFormWeightedSummable hg hr hB hC
  have hs : Summable (fun y => Real.exp (r / 4 * latticeSize y) *
      ‖((ordinaryGrid φ L).nextForm C y : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hsum
  obtain ⟨hw, _, _⟩ := Bg.KernelSymbol.proof (r / 4) _ (by positivity)
    (fun y => ((ordinaryGrid φ L).nextForm C y : ℂ)) hs le_rfl
  exact ⟨_, hw⟩

theorem predictionDifferenceStrip {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ} {r B : ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hr : 0 < r) (hB : 0 ≤ B)
    {C : Lattice → Lattice → ℝ}
    (hC : ∀ x y, |C x y| ≤ B * (L : ℝ) ^ 2 * Real.exp (-r * euclNorm (x - y) / L))
    (x y : Lattice) :
    let g := ordinaryGrid φ L
    let f := fun p => waveSymbol (g.pred C y) p - waveSymbol (g.pred C x) p
    ∃ M : ℝ, Bg.StripSymbol (r / 4) M f ∧
      Bg.planeCoeff (fun p => f (realMomentum p)) =
        fun z => ((g.pred C y z - g.pred C x z : ℝ) : ℂ) := by
  intro g f
  have H (w : Lattice) : Summable (fun z => Real.exp (r / 4 * latticeSize z) *
      ‖(g.pred C w z : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using predWeightedSummable hg hr hB hC w
  let d z := g.pred C y z - g.pred C x z
  have hd : Summable (fun z => Real.exp (r / 4 * latticeSize z) * ‖(d z : ℂ)‖) := by
    refine ((H y).add (H x)).of_nonneg_of_le (fun _ => by positivity) fun z => ?_
    simp only [d, Complex.ofReal_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le
  have h : 0 < r / 4 := by positivity
  obtain ⟨hD, _, hcoef⟩ := Bg.KernelSymbol.proof (r / 4) _ h (fun z => (d z : ℂ)) hd le_rfl
  have hf (p : Fin 2 → ℂ) (hp : p ∈ Bg.momentumStrip (r / 4)) : waveSymbol d p = f p := by
    have hy := (Bg.KernelSymbol.proof (r / 4) _ h (fun z => (g.pred C y z : ℂ))
      (H y) le_rfl).2.1 p hp
    have hx := (Bg.KernelSymbol.proof (r / 4) _ h (fun z => (g.pred C x z : ℂ))
      (H x) le_rfl).2.1 p hp
    simp only [waveSymbol, d, f, Complex.ofReal_sub, sub_mul]
    exact hy.of_norm.tsum_sub hx.of_norm
  let M := ∑' z, Real.exp (r / 4 * latticeSize z) * ‖(d z : ℂ)‖
  have he : Set.EqOn (waveSymbol d) f (Bg.momentumStrip (r / 4)) := fun p hp => hf p hp
  have hperiod : Bg.MomentumPeriodic f := by
    obtain ⟨_, hy, _⟩ := predictionStrip hg hr hB hC y
    obtain ⟨_, hx, _⟩ := predictionStrip hg hr hB hC x
    intro i p
    have hy' : Bg.MomentumPeriodic (waveSymbol (g.pred C y)) := hy.1
    have hx' : Bg.MomentumPeriodic (waveSymbol (g.pred C x)) := hx.1
    exact congrArg₂ (· - ·) (hy' i p) (hx' i p)
  refine ⟨M, ⟨hperiod, hD.2.1.congr he.symm, fun p hp => ?_⟩, ?_⟩
  · rw [← hf p hp]
    exact hD.2.2 p hp
  · have hf₀ (p : Fin 2 → ℝ) : realMomentum p ∈ Bg.momentumStrip (r / 4) := fun i =>
      by simpa only [realMomentum, Complex.ofReal_im, abs_zero] using h
    have he₀ : (fun p => f (realMomentum p)) = fun p => waveSymbol d (realMomentum p) :=
      funext fun p => (hf _ (hf₀ p)).symm
    rw [he₀]
    exact hcoef

end SigmaModel.DriftSchur
