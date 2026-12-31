module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Removing a selected summand for SpinVarianceImages (L3785–L3788)

An injective envelope controls the sum of all remaining terms of a series.
-/

public section

namespace SigmaModel.SpinVarianceImage

theorem tsum_sub_entry_bound {I J : Type*} (e : I → J) (he : Function.Injective e)
    (i₀ : I) {f : I → ℝ} {g : J → ℝ} {D : ℝ} (hg : Summable g)
    (hg₀ : ∀ j, 0 ≤ g j) (h : ∀ i, |f i| ≤ g (e i))
    (hD : 0 ≤ D) (ht : ∀ i, i ≠ i₀ → |f i| ≤ D * g (e i)) :
    |(∑' i, f i) - f i₀| ≤ D * ∑' j, g j := by
  classical
  have hs := (hg.comp_injective he).of_nonneg_of_le (fun _ => abs_nonneg _) h
  have hf := hs.of_abs
  have hsplit := hf.sum_add_tsum_subtype_compl {i₀}
  rw [Finset.sum_singleton] at hsplit
  rw [← hsplit, add_sub_cancel_left]
  let T := {i : I // i ∉ ({i₀} : Finset I)}
  have hnorm : Summable (fun i : T => |f i.1|) := hs.subtype _
  have hid : Function.Injective (fun i : T => e i.1) :=
    he.comp Subtype.val_injective
  have hbound : (∑' i : T, |f i.1|) ≤ ∑' j, D * g j :=
    Summable.tsum_le_tsum_of_inj _ hid (fun j _ => mul_nonneg hD (hg₀ j))
      (fun i => ht i.1 (by simpa using i.2)) hnorm (hg.mul_left D)
  rw [tsum_mul_left] at hbound
  have hfirst : |(∑' i : T, f i.1)| ≤ ∑' i : T, |f i.1| := by
    simpa only [Real.norm_eq_abs] using
      (norm_tsum_le_tsum_norm (f := fun i : T => f i.1)
        (by simpa only [Real.norm_eq_abs] using hnorm))
  exact hfirst.trans hbound

end SigmaModel.SpinVarianceImage
