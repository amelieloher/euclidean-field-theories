module

public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
import SigmaModel.Proofs.Drift.Schur.Input
import SigmaModel.Proofs.Pred.ShortestLift.Bounds
import SigmaModel.Proofs.Obs.Loads.Distance

/-!
# Weighted kernels on the plane and their folds

Part of `ReferenceJetStep` (P2:L2985–3014). A plane kernel is controlled at a
strip width `h` when it is weighted absolutely summable there and its strip norm
is bounded. The class is closed under linear operations.
-/

public section

open scoped ENNReal

namespace SigmaModel.ReferenceJetStep

open SigmaModel.Pred SigmaModel.Pred.ShortestLift

/-- The total exponential weight of the lattice at a positive rate. -/
@[expose] noncomputable def latticeMass (a : ℝ) : ℝ :=
  ∑' z : Lattice, Real.exp (-a * stepNorm z)

theorem latticeMass_nonneg (a : ℝ) : 0 ≤ latticeMass a :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

theorem summable_latticeMass {a : ℝ} (ha : 0 < a) :
    Summable (fun z : Lattice => Real.exp (-a * stepNorm z)) :=
  Pred.ShortestLift.summable_stepNorm_exp ha

theorem latticeSize_eq (x : Lattice) : FreeStep.latticeSize x = (stepNorm x : ℝ) := by
  simp [FreeStep.latticeSize, stepNorm, Fin.sum_univ_two, Nat.cast_natAbs]

theorem sum_abs_eq (x : Lattice) : (∑ i, |(x i : ℝ)|) = (stepNorm x : ℝ) := by
  simp [stepNorm, Fin.sum_univ_two, Nat.cast_natAbs]

/-- Weighted summability and a strip bound at width `h`. -/
structure StripLe (h : ℝ) (f : Lattice → ℝ) (M : ℝ) : Prop where
  summable : Summable (fun x => |f x| * Real.exp (h * stepNorm x))
  nonneg : 0 ≤ M
  norm : driftStripNorm f h ≤ ENNReal.ofReal M

namespace StripLe

variable {h M N : ℝ} {f g : Lattice → ℝ}

theorem mono (hf : StripLe h f M) (hMN : M ≤ N) : StripLe h f N :=
  ⟨hf.summable, hf.nonneg.trans hMN, hf.norm.trans (ENNReal.ofReal_le_ofReal hMN)⟩

private theorem term_bound (p : Fin 2 → ℂ) (hp : ∀ a, |(p a).im| < h) (z : Lattice) (c : ℝ) :
    ‖(c : ℂ) * Complex.cos (∑ a, p a * (z a : ℂ))‖ ≤ |c| * Real.exp (h * stepNorm z) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  set w := ∑ a, p a * (z a : ℂ) with hw
  have him : |w.im| ≤ h * stepNorm z := by
    rw [hw, Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_abs_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [Complex.mul_im, Complex.intCast_im, Complex.intCast_re, mul_zero, zero_add,
      abs_mul]
    exact mul_le_mul_of_nonneg_right (hp a).le (abs_nonneg _)
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp (h * stepNorm z) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    exact (neg_le_abs _).trans him
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp (h * stepNorm z) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub,
      Complex.neg_im, neg_neg]
    exact (le_abs_self _).trans him
  rw [Complex.cos, norm_div]
  have h3 := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  have h4 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h4]
  linarith

theorem summable_symbol (hf : Summable (fun x => |f x| * Real.exp (h * stepNorm x)))
    (p : Fin 2 → ℂ) (hp : ∀ a, |(p a).im| < h) :
    Summable (fun z => (f z : ℂ) * Complex.cos (∑ a, p a * (z a : ℂ))) :=
  Summable.of_norm_bounded hf fun z => term_bound p hp z (f z)

theorem add (hf : StripLe h f M) (hg : StripLe h g N) : StripLe h (f + g) (M + N) := by
  refine ⟨?_, add_nonneg hf.nonneg hg.nonneg, ?_⟩
  · refine (hf.summable.add hg.summable).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  · unfold driftStripNorm
    refine iSup₂_le fun p hp => ?_
    have hs : driftStripSymbol (f + g) p = driftStripSymbol f p + driftStripSymbol g p := by
      unfold driftStripSymbol
      rw [← (summable_symbol hf.summable p hp).tsum_add (summable_symbol hg.summable p hp)]
      exact tsum_congr fun z => by simp [add_mul]
    have hb (u : Lattice → ℝ) (C : ℝ) (hu : StripLe h u C) : ‖driftStripSymbol u p‖ ≤ C := by
      rw [← ENNReal.ofReal_le_ofReal_iff hu.nonneg]
      exact (le_iSup₂_of_le p hp le_rfl).trans hu.norm
    rw [hs]
    exact ENNReal.ofReal_le_ofReal
      ((norm_add_le _ _).trans (add_le_add (hb f M hf) (hb g N hg)))

theorem smul (hf : StripLe h f M) (c : ℝ) : StripLe h (fun x => c * f x) (|c| * M) := by
  refine ⟨?_, mul_nonneg (abs_nonneg _) hf.nonneg, ?_⟩
  · refine (hf.summable.mul_left |c|).congr fun x => ?_
    rw [abs_mul, mul_assoc]
  · unfold driftStripNorm
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
    have hs : driftStripSymbol (fun x => c * f x) p = (c : ℂ) * driftStripSymbol f p := by
      unfold driftStripSymbol
      rw [← tsum_mul_left]
      exact tsum_congr fun z => by push_cast; ring
    have hb : ‖driftStripSymbol f p‖ ≤ M := by
      rw [← ENNReal.ofReal_le_ofReal_iff hf.nonneg]
      exact (le_iSup₂_of_le p hp le_rfl).trans hf.norm
    rw [hs, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem neg (hf : StripLe h f M) : StripLe h (-f) M := by
  have := hf.smul (-1)
  simp only [neg_mul, one_mul, abs_neg, abs_one] at this
  exact this

theorem sub (hf : StripLe h f M) (hg : StripLe h g N) : StripLe h (f - g) (M + N) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

end StripLe

theorem stripLe_of_norm {h M : ℝ} {f : Lattice → ℝ}
    (hs : Summable (fun x => |f x| * Real.exp (h * stepNorm x))) (hM : 0 ≤ M)
    (hn : driftStripNorm f h ≤ ENNReal.ofReal M) : StripLe h f M := ⟨hs, hM, hn⟩

/-- The strip norm only decreases on a smaller strip. -/
theorem driftStripNorm_mono {h h' : ℝ} (hh : h ≤ h') (f : Lattice → ℝ) :
    driftStripNorm f h ≤ driftStripNorm f h' := by
  unfold driftStripNorm
  exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun a => (hp a).trans_le hh) le_rfl

/-- Exponential entries at a faster rate give strip control. -/
theorem stripLe_of_entries {h r B : ℝ} {f : Lattice → ℝ} (hr : h < r) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B * Real.exp (-r * stepNorm x)) :
    StripLe h f (B * latticeMass (r - h)) := by
  have hd (x : Lattice) : |f x| * Real.exp (h * stepNorm x) ≤
      B * Real.exp (-(r - h) * stepNorm x) := by
    refine (mul_le_mul_of_nonneg_right (hf x) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hm := (summable_latticeMass (sub_pos.mpr hr)).mul_left B
  have hs := hm.of_nonneg_of_le (fun _ => by positivity) hd
  refine ⟨hs, mul_nonneg hB (latticeMass_nonneg _), ?_⟩
  refine stripNorm_le_weighted_sum hs ((hs.tsum_le_tsum hd hm).trans_eq ?_)
  rw [tsum_mul_left]
  rfl

/-- Entries of an even kernel decay at half the strip width. -/
theorem StripLe.entry {h M : ℝ} {f : Lattice → ℝ} (hf : StripLe h f M) (hh : 0 < h)
    (he : ∀ x, f (-x) = f x) (x : Lattice) :
    |f x| ≤ M * Real.exp (-(h / 2) * stepNorm x) := by
  have := DriftSchur.stripKernelDecay hh hf.nonneg
    (by simpa only [latticeSize_eq] using hf.summable) he hf.norm x
  rwa [latticeSize_eq] at this

/-- The affine coefficient of a kernel with exponential entries. -/
theorem abs_driftAffine_le {r B : ℝ} {f : Lattice → ℝ} (hr : 0 < r)
    (hf : ∀ x, |f x| ≤ B * Real.exp (-r * stepNorm x)) :
    Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * f x) ∧
      |driftAffine f| ≤ B * (∑' x : Lattice, (1 + (stepNorm x : ℝ)) ^ 2 *
        Real.exp (-r * stepNorm x)) := by
  have hm := (summable_stepNorm_poly_exp hr).mul_left B
  have hB : 0 ≤ B := by
    have := (abs_nonneg (f 0)).trans (hf 0)
    simpa [stepNorm] using this
  have hd (x : Lattice) : ‖(x 0 : ℝ) ^ 2 * f x‖ ≤
      B * ((1 + (stepNorm x : ℝ)) ^ 2 * Real.exp (-r * stepNorm x)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (x 0 : ℝ))]
    have hx : (x 0 : ℝ) ^ 2 ≤ (1 + (stepNorm x : ℝ)) ^ 2 := by
      have h1 : |(x 0 : ℝ)| ≤ stepNorm x := by
        rw [← sum_abs_eq, Fin.sum_univ_two]
        exact le_add_of_nonneg_right (abs_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    exact (mul_le_mul hx (hf x) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hs : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * f x) := Summable.of_norm_bounded hm hd
  refine ⟨hs, ?_⟩
  have h1 := tsum_of_norm_bounded hm.hasSum hd
  rw [tsum_mul_left, Real.norm_eq_abs] at h1
  have h2 : 0 ≤ B * (∑' x : Lattice, (1 + (stepNorm x : ℝ)) ^ 2 * Real.exp (-r * stepNorm x)) :=
    mul_nonneg hB (tsum_nonneg fun _ => by positivity)
  unfold driftAffine
  rw [abs_div, abs_neg, abs_two]
  linarith [abs_nonneg (∑' x : Lattice, (x 0 : ℝ) ^ 2 * f x)]

theorem driftAffine_add {f g : Lattice → ℝ}
    (hf : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * f x))
    (hg : Summable (fun x : Lattice => (x 0 : ℝ) ^ 2 * g x)) :
    driftAffine (f + g) = driftAffine f + driftAffine g := by
  unfold driftAffine
  simp only [Pi.add_apply, mul_add]
  rw [hf.tsum_add hg]
  ring

theorem driftAffine_const_mul (c : ℝ) (f : Lattice → ℝ) :
    driftAffine (fun x => c * f x) = c * driftAffine f := by
  unfold driftAffine
  have : (fun x : Lattice => (x 0 : ℝ) ^ 2 * (c * f x)) =
      fun x => c * ((x 0 : ℝ) ^ 2 * f x) := by
    funext x
    ring
  rw [this, tsum_mul_left]
  ring

end SigmaModel.ReferenceJetStep
