module

public import SigmaModel.Proofs.Exp.FarResidual.Tails
public import SigmaModel.Proofs.Tools.Kernels.Folding
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-!
# Error from the other representatives of a periodized kernel
L3494. If the other lifts of a selected column lie beyond a prescribed
distance from the row site, the periodized entry differs from its
planar entry by the exponential tail of the weighted row.
-/

public section

namespace SigmaModel.SpinSource

open FarResidual

/-- A single selected representative in a fiber can be retained, with
an exponential bound on the sum of its other representatives. -/
theorem folded_fiber_error {I J : Type} (p : I → J) (y : I)
    {a B R : ℝ} (ha : 0 ≤ a) (d : I → ℝ) (f : I → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hs : Summable fun i => Real.exp (a * d i) * |f i|)
    (hB : ∑' i, Real.exp (a * d i) * |f i| ≤ B)
    (hsep : ∀ i, p i = p y → i ≠ y → R ≤ d i) :
    |(∑' i : {i // p i = p y}, f i) - f y| ≤ Real.exp (-a * R) * B := by
  classical
  let F := {i : I // p i = p y}
  let y₀ : F := ⟨y, rfl⟩
  let w := fun i => Real.exp (a * d i) * |f i|
  have hf : Summable fun i => |f i| :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun i =>
      le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i)))
  have hfF := hf.subtype (fun i => p i = p y)
  have hf' : Summable (fun i : F => f i.1) := hfF.of_abs
  have he := hf'.sum_add_tsum_subtype_compl {y₀}
  rw [Finset.sum_singleton] at he
  change f y + (∑' i : {i : F // i ∉ ({y₀} : Finset F)}, f i.1.1) =
    ∑' i : F, f i.1 at he
  rw [← he, add_sub_cancel_left]
  let H := {i : F // i ∉ ({y₀} : Finset F)}
  have hw : Summable (fun i : H => w i.1.1) :=
    (hs.subtype (fun i => p i = p y)).subtype _
  have hnorm : Summable (fun i : H => |f i.1.1|) := hfF.subtype _
  have hdom (i : H) : |f i.1.1| ≤ Real.exp (-a * R) * w i.1.1 := by
    have hi : i.1.1 ≠ y := fun he => i.2 (Finset.mem_singleton.mpr (Subtype.ext he))
    have h := hsep i.1.1 i.1.2 hi
    dsimp only [w]
    rw [← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by nlinarith))
  have hfirst : |(∑' i : H, f i.1.1)| ≤ ∑' i : H, |f i.1.1| := by
    simpa only [Real.norm_eq_abs, Function.comp_def] using
      norm_tsum_le_tsum_norm (show Summable (fun i : H => ‖f i.1.1‖) from by
        simpa only [Real.norm_eq_abs] using hnorm)
  refine hfirst.trans ?_
  have hsum := hnorm.tsum_le_tsum hdom (hw.mul_left (Real.exp (-a * R)))
  rw [tsum_mul_left] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
  exact ((hs.subtype (fun i => p i = p y)).tsum_subtype_le _ _
    (fun _ => by dsimp [w]; positivity)).trans
    ((hs.tsum_subtype_le _ _ (fun _ => by positivity)).trans hB)

open ObsTorus in
/-- On a short pair of planar representatives the kernel entry differs from
its folded entry by at most the tail beyond the period margin. -/
theorem folded_short_entry {G : Type} [AddCommGroup G] (T : Periods G)
    (K : Lattice → Lattice → ℝ) {a B R S : ℝ} (ha : 0 ≤ a)
    (hK : KernelLe (fun x y => euclNorm (x - y)) a K B B)
    (hLong : T.Long S) (x y : Lattice) (hx : T.lift (T.proj x) = x)
    (hxy : euclNorm (x - y) ≤ S - R) :
    |foldKernel T.lift T.proj K (T.proj x) (T.proj y) - K x y| ≤
      Real.exp (-a * R) * B := by
  unfold foldKernel
  rw [hx]
  obtain ⟨hs, hb⟩ := hK.1 x
  apply folded_fiber_error T.proj y ha (fun z => euclNorm (x - z)) (K x)
    (fun _ => euclNorm_nonneg _)
      (by simpa only [Real.norm_eq_abs] using hs)
      (by simpa only [Real.norm_eq_abs] using hb)
  intro z hz hne
  have hp : T.proj (z - y) = 0 := by rw [map_sub, hz, sub_self]
  have hd := hLong (z - y) (sub_ne_zero.mpr hne) hp
  have ht := euclNorm_add_le (z - x) (x - y)
  rw [show z - x + (x - y) = z - y by abel,
    show z - x = -(x - z) by abel, euclNorm_neg] at ht
  linarith only [hxy, hd, ht]

end SigmaModel.SpinSource

