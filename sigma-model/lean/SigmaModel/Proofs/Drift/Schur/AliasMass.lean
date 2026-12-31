module

public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.WaveAmplitude
public import Mathlib.Analysis.PSeries

/-!
# Uniform absolute sums of the sampled aliases

Centred representatives are distinct, so fourth-order amplitude decay
gives the sum bounds in L2324 and L2334 uniformly in the block side.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

private noncomputable def coordinateWeight (z : ℤ) : ℝ := ((1 + |(z : ℝ)|) ^ 2)⁻¹

private theorem coordinateWeight_summable : Summable coordinateWeight := by
  have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have ht : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (summable_nat_add_iff 1).mpr h
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;>
    simpa [coordinateWeight, Nat.cast_add, add_comm (1 : ℝ)] using ht

private noncomputable def latticeWeight (z : Lattice) : ℝ :=
  coordinateWeight (z 0) * coordinateWeight (z 1)

private theorem latticeWeight_summable : Summable latticeWeight := by
  have h : Summable fun x : ℤ × ℤ => coordinateWeight x.1 * coordinateWeight x.2 :=
    coordinateWeight_summable.mul_of_nonneg coordinateWeight_summable
      (fun x => by unfold coordinateWeight; positivity)
      (fun x => by unfold coordinateWeight; positivity)
  exact (finTwoArrowEquiv ℤ).summable_iff.mpr h

private theorem latticeWeight_lower (z : Lattice) {w : ℝ} (hw : 0 ≤ w)
    (hz : ∀ i, |(z i : ℝ)| ≤ 1 + w) :
    ((1 + w) ^ 4)⁻¹ ≤ 16 * latticeWeight z := by
  unfold latticeWeight coordinateWeight
  have hp (i : Fin 2) : 0 < (1 + |(z i : ℝ)|) ^ 2 := by positivity
  have hw₀ : 0 < 1 + w := by positivity
  have hsq (i : Fin 2) : (1 + |(z i : ℝ)|) ^ 2 ≤ (2 * (1 + w)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hz i, hw]) 2
  have hh := mul_le_mul (hsq 0) (hsq 1) (hp 1).le (sq_nonneg _)
  have hprod : (1 + |(z 0 : ℝ)|) ^ 2 * (1 + |(z 1 : ℝ)|) ^ 2 ≤ 16 * (1 + w) ^ 4 :=
    hh.trans_eq (by ring)
  rw [← mul_inv, ← div_eq_mul_inv, ← one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hprod)

theorem ordinaryAliasAmplitudeSum (A : ℕ → ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {φ : ℝ → ℝ} {L : ℕ} (_hg : (ordinaryGrid φ L).IsRegular A)
      {p : Fin 2 → ℂ}, (∀ i, |(p i).re| ≤ 4) → (∀ i, |(p i).im| ≤ 1) →
      let k := Bg.aliasMomentum (ordinaryGrid φ L).mat p
      let amp := Bg.blockAmplitude (ordinaryGrid φ L).block (fun x => (ordinaryGrid φ L).weight x)
      (∑ l : (ordinaryGrid φ L).block, ‖amp (k l)‖) ≤ U ∧
        (∑ l : (ordinaryGrid φ L).block, ‖amp (-k l)‖) ≤ U := by
  obtain ⟨B, hB, hA⟩ := ordinaryAmplitude_decay A
  let U := 1 + (16 * B) * (∑' z, latticeWeight z)
  have hnon (z : Lattice) : 0 ≤ latticeWeight z := by
    dsimp [latticeWeight, coordinateWeight]
    positivity
  have hU : 0 < U := by
    have hsum : 0 ≤ ∑' z, latticeWeight z := tsum_nonneg hnon
    dsimp [U]
    positivity
  refine ⟨U, hU, ?_⟩
  intro φ L hg p hp him k amp
  let g := ordinaryGrid φ L
  have hL := hg.lawful.side_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  choose q n hq hk hre using fun l : g.block => centredAlias (φ := φ) (L := L) hL p l.val
  let u (l : g.block) := l.val - g.mat *ᵥ n l
  have hu : Function.Injective u := centredAlias_index_injective (ordinaryBlockDigits φ hg.lawful) n
  let w (l : g.block) := (L : ℝ) * ‖fun i => (q l i).re‖
  have hwu (l : g.block) (i : Fin 2) : |(u l i : ℝ)| ≤ 1 + w l := by
    have hr : (L : ℝ) * (q l i).re = (p i).re + 2 * Real.pi * (u l i : ℝ) := by
      simpa only [u, g, Pi.sub_apply, ordinaryMat_apply] using (hre l i).1
    have ht : 2 * Real.pi * |(u l i : ℝ)| ≤ w l + 4 := by
      have he : 2 * Real.pi * (u l i : ℝ) = (L : ℝ) * (q l i).re - (p i).re := by linarith only [hr]
      rw [← abs_of_nonneg Real.two_pi_pos.le, ← abs_mul, he]
      refine (abs_sub _ _).trans (add_le_add ?_ (hp i))
      rw [abs_mul, abs_of_pos hLr]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun j => (q l j).re) i) hLr.le
    have hw : 0 ≤ w l := by dsimp [w]; positivity
    have h4 : 4 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    apply le_of_mul_le_mul_left _ Real.two_pi_pos
    exact ht.trans (by nlinarith [mul_nonneg hw (sub_nonneg.mpr h4.le)])
  have him' (l : g.block) (i : Fin 2) : |(q l i).im| ≤ (L : ℝ)⁻¹ := by
    rw [(hre l i).2, abs_div, abs_of_pos hLr, ← one_div]
    exact div_le_div_of_nonneg_right (him i) hLr.le
  have ham (l : g.block) : ‖amp (k l)‖ ≤ 16 * B * latticeWeight (u l) := by
    have he (x : Lattice) : Bg.latticeWave (k l) x = Bg.latticeWave (q l) x := by
      change Bg.latticeWave (Bg.aliasMomentum g.mat p l.val) x = _
      rw [hk l, wave_periodic_shift]
    have ht := hA hg (him' l) (hq l)
    change ‖amp (q l)‖ ≤ B / (1 + w l) ^ 4 at ht
    have ha := latticeWeight_lower (u l) (show 0 ≤ w l by dsimp [w]; positivity) (hwu l)
    unfold amp Bg.blockAmplitude
    simp only [he]
    change ‖amp (q l)‖ ≤ _
    rw [div_eq_mul_inv] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left ha hB.le).trans_eq (by ring))
  have ham' (l : g.block) : ‖amp (-k l)‖ ≤ 16 * B * latticeWeight (u l) := by
    have hneg : -k l = -q l + momentumPeriod (-n l) := by
      change -Bg.aliasMomentum g.mat p l.val = _
      rw [hk l, neg_add]
      ext i
      simp [momentumPeriod]
    have he (x : Lattice) : Bg.latticeWave (-k l) x = Bg.latticeWave (-q l) x := by
      rw [hneg, wave_periodic_shift]
    have ht := hA hg (p := -q l)
      (fun i => by simpa only [Pi.neg_apply, Complex.neg_im, abs_neg] using him' l i)
      (fun i => by simpa only [Pi.neg_apply, Complex.neg_re, abs_neg] using hq l i)
    rw [show (fun i => ((-q l) i).re) = -(fun i => (q l i).re) by
      funext i; exact Complex.neg_re _ , norm_neg] at ht
    change ‖amp (-q l)‖ ≤ B / (1 + w l) ^ 4 at ht
    have ha := latticeWeight_lower (u l) (show 0 ≤ w l by dsimp [w]; positivity) (hwu l)
    unfold amp Bg.blockAmplitude
    simp only [he]
    change ‖amp (-q l)‖ ≤ _
    rw [div_eq_mul_inv] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left ha hB.le).trans_eq (by ring))
  have hsum : (∑ l : g.block, 16 * B * latticeWeight (u l)) ≤ U := by
    have he : (∑ l : g.block, 16 * B * latticeWeight (u l)) =
        ∑ z ∈ Finset.univ.image u, 16 * B * latticeWeight z :=
      (Finset.sum_image (s := Finset.univ) (f := fun z => 16 * B * latticeWeight z)
        (fun a _ b _ h => hu h)).symm
    rw [he, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (latticeWeight_summable.sum_le_tsum _ (fun z _ => hnon z))
      (by positivity)).trans (le_add_of_nonneg_left zero_le_one)
  exact ⟨(Finset.sum_le_sum fun l _ => ham l).trans hsum,
    (Finset.sum_le_sum fun l _ => ham' l).trans hsum⟩

end SigmaModel.DriftSchur

