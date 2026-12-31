module

public import SigmaModel.Proofs.Drift.Schur.AliasAction
public import SigmaModel.Proofs.Drift.Schur.AliasDifference
public import SigmaModel.Proofs.Drift.Schur.TwistedAction
public import SigmaModel.Proofs.Bg.Kernels.Fourier.BlockFourier
import Mathlib.Tactic.FieldSimp

/-!
# Ordinary counting adjoint and the pole-cleared prediction

The alias trial is a solution of the normal equation at real momenta, including
at zero momentum. Averaging the trial gives the Schur symbol at L2317–L2320.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem realMomentum_of_im_zero (q : Fin 2 → ℂ) (hq : ∀ i, (q i).im = 0) :
    realMomentum (fun i => (q i).re) = q := by
  funext i
  exact Complex.ext rfl (hq i).symm

private theorem waveMean_finiteSum {ι : Type} (g : StepGrid) (s : Finset ι)
    (f : ι → Lattice → ℂ) (c : ι → ℂ) (Y : Lattice) :
    waveMean g (fun x => ∑ i ∈ s, c i * f i x) Y =
      ∑ i ∈ s, c i * waveMean g (f i) Y := by
  simp only [waveMean, Finset.mul_sum, mul_left_comm (c _)]
  rw [Finset.sum_comm]

private theorem inverseCovarianceAction {g : StepGrid} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hC : g.IsCovariance κ C)
    (hCs : ∀ x, Summable (fun y => |C x y|)) (D : ℝ)
    (hKs : ∀ x, Summable (fun y => |g.precision κ x y|))
    (hKb : ∀ x, (∑' y, |g.precision κ x y|) ≤ D)
    {u : Lattice → ℂ} {M : ℝ} (hM : 0 ≤ M) (hu : ∀ x, ‖u x‖ ≤ M) :
    ∀ x, waveAction C (waveAction (g.precision κ) u) x = u x := by
  classical
  have hCK (x z : Lattice) :
      (∑' y, (C x y : ℂ) * (g.precision κ y z : ℂ)) = if x = z then 1 else 0 := by
    have hprod : Summable (fun y => C x y * g.precision κ y z) := by
      apply Summable.of_norm
      refine ((hCs x).mul_right D).of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (((hKs y).le_tsum z
        (fun _ _ => abs_nonneg _)).trans (hKb y)) (abs_nonneg _)
    have hl := congrFun (congrFun hC.left x) z
    have ht := Complex.ofRealCLM.map_tsum hprod
    change (∑' y, C x y * g.precision κ y z) = _ at hl
    rw [hl] at ht
    by_cases hx : x = z
    · simpa [kerOne, Complex.ofRealCLM_apply, Complex.ofReal_mul, hx] using ht.symm
    · simpa [kerOne, Complex.ofRealCLM_apply, Complex.ofReal_mul, hx] using ht.symm
  exact inverseActsOnBounded (fun x y => (C x y : ℂ)) (fun x y => (g.precision κ x y : ℂ)) D
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hCs x)
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hKs x)
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hKb x)
    hCK u M hM hu

private theorem nextForm_waveSymbol {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (hblock : Bg.IsDigitSet g.mat g.block) {C : Lattice → Lattice → ℝ}
    (hCs : ∀ x, Summable (fun y => |C x y|)) (p : Fin 2 → ℝ) :
    waveSymbol (g.nextForm C) (realMomentum p) =
      1 - waveMean g (fun x => ∑' Y, (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y) 0 := by
  classical
  let f (x Y : Lattice) := (g.weight x : ℂ) *
    ((g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y)
  have hf (x : Lattice) : Summable (f x) :=
    (pred_waveAction hg.lawful hblock x (hCs x) hg p).1.mul_left _
  let δ (Y : Lattice) : ℂ := if Y = 0 then 1 else 0
  have hδ : Summable δ := summable_of_ne_finset_zero (s := {0}) (by
    intro Y hY
    simp [δ, show Y ≠ 0 from by simpa using hY])
  have hδsum : (∑' Y, δ Y) = 1 := by
    rw [tsum_eq_single 0]
    · simp [δ]
    · intro Y hY
      simp [δ, hY]
  let F (Y : Lattice) := ∑ x ∈ g.block, f x Y
  have hF : Summable F := summable_sum (fun x _ => hf x)
  have he (Y : Lattice) : (g.nextForm C Y : ℂ) * Bg.latticeWave (realMomentum p) Y =
      δ Y - F Y := by
    have hzero : (↑(if Y = 0 then (1 : ℝ) else 0) : ℂ) *
        Bg.latticeWave (realMomentum p) Y = δ Y := by
      by_cases hY : Y = 0 <;> simp [δ, hY, Bg.latticeWave]
    simp only [F, f, StepGrid.nextForm, Complex.ofReal_sub, Complex.ofReal_sum,
      Complex.ofReal_mul, sub_mul, Finset.sum_mul, mul_assoc, hzero]
  rw [waveSymbol, tsum_congr he, hδ.tsum_sub hF, hδsum]
  congr 1
  rw [show (∑' Y, F Y) = ∑' Y, ∑ x ∈ g.block, f x Y from rfl,
    Summable.tsum_finsetSum (fun x _ => hf x)]
  simp only [waveMean, f, Matrix.mulVec_zero, zero_add, tsum_mul_left]

theorem predictionAliasReal {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hs : Summable (fun x => |κ x|)) (hC : g.IsCovariance κ C)
    (hCs : ∀ x, Summable (fun y => |C x y|)) {M : ℝ}
    (hKs : ∀ x, Summable (fun y => |g.precision κ x y|))
    (hKb : ∀ x, (∑' y, |g.precision κ x y|) ≤ M)
    (hdet : g.mat.det ≠ 0) (hblock : Bg.IsDigitSet g.mat g.block)
    {D : Finset Lattice} (hD : Bg.IsDigitSet g.matᵀ D) (hzero : 0 ∈ D)
    (p : Fin 2 → ℝ) :
    let k := Bg.aliasMomentum g.mat (realMomentum p)
    let b l := Bg.blockAmplitude g.block (fun x => g.weight x) (k l)
    let a l := Bg.blockAmplitude g.block (fun x => g.weight x) (-k l)
    let d l := (g.block.card : ℂ) * waveSymbol κ (k l)
    let Δ := schurDenominator (D.erase 0) (b 0 * a 0) (d 0) (fun l => b l * a l) d
    (∀ l ∈ D, ∀ i, (k l i).im = 0) →
    (∀ l ∈ D.erase 0, d l ≠ 0) → Δ ≠ 0 →
    (∀ x, (∑' Y, (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y) =
      ∑ l ∈ D, schurTrial (D.erase 0) 0 d b a l * Bg.latticeWave (k l) x) ∧
    waveSymbol (g.nextForm C) (realMomentum p) = d 0 / Δ := by
  classical
  intro k b a d Δ hk hden hΔ
  let τ := schurTrial (D.erase 0) 0 d b a
  let f l : Lattice → ℂ := Bg.latticeWave (k l)
  let u x := ∑ l ∈ D, τ l * f l x
  have hk' (l : Lattice) (hl : l ∈ D) : realMomentum (fun i => (k l i).re) = k l :=
    realMomentum_of_im_zero _ (hk l hl)
  have hfn (l : Lattice) (hl : l ∈ D) (x : Lattice) : ‖f l x‖ = 1 := by
    unfold f
    rw [← hk' l hl, wave_real_norm]
  have hbound (y : Lattice) : ‖u y‖ ≤ ∑ l ∈ D, ‖τ l‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    rw [norm_mul, hfn l hl, mul_one]
  obtain ⟨hcard, _, hB⟩ := Bg.BlockFourier.proof g.mat g.block D hdet hblock hD
  have hcard' : (g.block.card : ℂ) ≠ 0 := by exact_mod_cast hcard.ne'
  obtain ⟨hforward, hadjoint⟩ := (hB (realMomentum p)).2.2.2 (fun x => g.weight x)
  have hforward' (l : Lattice) (hl : l ∈ D) (Y : Lattice) :
      waveMean g (f l) Y = b l * Bg.latticeWave (realMomentum p) Y := by
    rw [waveMean, ← Finset.sum_coe_sort g.block
      (fun x => (g.weight x : ℂ) * f l (g.mat *ᵥ Y + x))]
    exact hforward ⟨l, hl⟩ Y
  have havg : (∑ l ∈ D, b l * τ l) = 1 - d 0 / Δ := by
    rw [← Finset.insert_erase hzero]
    exact schurTrial_average (D.erase 0) 0 d b a (Finset.notMem_erase _ _) hΔ
  have hMean (Y : Lattice) : waveMean g u Y =
      (1 - d 0 / Δ) * Bg.latticeWave (realMomentum p) Y := by
    rw [show u = fun y => ∑ l ∈ D, τ l * f l y from rfl, waveMean_finiteSum]
    rw [← havg, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl => by rw [hforward' l hl, ← mul_assoc, mul_comm (τ l)]
  have hconv (y : Lattice) :
      waveAction (convKer κ) u y = d 0 / Δ * waveAdjoint g p y := by
    have hκ : Summable (fun z => |convKer κ y z|) := (Equiv.subRight y).summable_iff.mpr hs
    rw [show u = fun z => ∑ l ∈ D, τ l * f l z from rfl, waveAction_sum _ _ _ _ hκ
      (fun l hl => ⟨1, fun z => (hfn l hl z).le⟩)]
    have hEig (l : Lattice) (hl : l ∈ D) :
        waveAction (convKer κ) (f l) y = waveSymbol κ (k l) * f l y := by
      unfold f
      rw [← hk' l hl]
      exact waveAction_eigen hs _ y
    have hcoef (l : Lattice) (hl : l ∈ D) :
        τ l * waveSymbol κ (k l) = (d 0 / Δ) * (g.block.card : ℂ)⁻¹ * a l := by
      have h := schurTrial_dispatch (D.erase 0) 0 d b a l
        (fun hl' => hden l (Finset.mem_erase.mpr ⟨hl', hl⟩))
      change d l * τ l = (d 0 / Δ) * a l at h
      change ((g.block.card : ℂ) * waveSymbol κ (k l)) * τ l = _ at h
      apply (mul_left_cancel₀ hcard')
      rw [show (g.block.card : ℂ) * (τ l * waveSymbol κ (k l)) =
        ((g.block.card : ℂ) * waveSymbol κ (k l)) * τ l by ring, h]
      field_simp
    obtain ⟨⟨z, Y⟩, rfl⟩ := hblock.surjective y
    rw [waveAdjoint_on_block hg.lawful, hadjoint Y z]
    simp only [Finset.mul_sum]
    rw [Finset.sum_coe_sort D (fun l => d 0 / Δ *
      ((g.block.card : ℂ)⁻¹ * (a l * f l (g.mat *ᵥ Y + z.val))))]
    exact Finset.sum_congr rfl fun l hl => by
      rw [hEig l hl, ← mul_assoc, hcoef l hl]
      ring
  have hprec : waveAction (g.precision κ) u = waveAdjoint g p := by
    funext y
    rw [waveAction_precision hg.lawful hs u hbound, hconv, hMean, waveAdjoint]
    ring
  have hpred (x : Lattice) :
      (∑' Y, (g.pred C x Y : ℂ) * Bg.latticeWave (realMomentum p) Y) = u x := by
    refine (pred_waveAction hg.lawful hblock x (hCs x) hg p).2.symm.trans ?_
    rw [← hprec]
    exact inverseCovarianceAction hC hCs M hKs hKb
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hbound x
  refine ⟨hpred, ?_⟩
  rw [nextForm_waveSymbol hg hblock hCs, funext hpred, hMean 0]
  simp [Bg.latticeWave]

end SigmaModel.DriftSchur
