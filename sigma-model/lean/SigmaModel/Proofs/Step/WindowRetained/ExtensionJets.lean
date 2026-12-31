module

public import SigmaModel.Proofs.Step.WindowRetained.OutputRead
public import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! A tested jet bound remains valid after the constant extension outside the
gather region, LowWindowRetainedBound, L2028–L2038. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset

theorem extension_chords {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (P : Finset G) (Y : G) (u : ℝ) (V : Config G n)
    (hV : ∀ e ∈ T.bondsIn P, ‖T.diff V e‖ < 4*u) :
    ∀ e ∈ T.bondsIn P, ‖T.diff (constantExtension P Y V) e‖ < 4*u := by
  intro e he
  have hv := hV e he
  simp only [Periods.bondsIn,mem_filter,mem_product] at he
  simpa only [Periods.diff,constantExtension,ite_eq_left he.1.1,ite_eq_left he.2] using hv

theorem extension_weighted_dirs {G : Type} [AddCommGroup G] {n m : ℕ} (T : Periods G)
    (P : Finset G) (Y : G) (u : ℝ) (hu : 0 ≤ u) (A : Fin m → G → Skew n)
    (hA : ∀ j x v, ‖Matrix.toEuclideanLin (A j x : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u*(1+(T.graphDist x Y:ℝ))^8*‖v‖) :
    ∀ j x v, ‖Matrix.toEuclideanLin
        ((if x ∈ P then A j x else A j Y : Skew n) : Matrix (Fin n) (Fin n) ℝ) v‖ ≤
      u*(1+(T.graphDist x Y:ℝ))^8*‖v‖ := by
  intro j x v
  by_cases hx : x ∈ P
  · simpa [hx] using hA j x v
  · simp only [hx,ite_false]
    refine (hA j Y v).trans ?_
    rw [LocSiteSums.graphDist_self]
    simp only [Nat.cast_zero,add_zero,one_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (one_le_pow₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) (T.graphDist x Y)])) hu)
      (norm_nonneg _)

theorem smoothLe_constant_extension {G : Type} [AddCommGroup G] {n r : ℕ}
    (T : Periods G) (P : Finset G) (Y : G) (u : ℝ)
    {f : Config G n → ℝ} {N : ℝ} (hu : 0 ≤ u)
    (h : T.SmoothLe r u Y (T.bondsIn P) f N) :
    T.SmoothLe r u Y (T.bondsIn P) (fun V => f (constantExtension P Y V)) N := by
  have hfun (V : Config G n) (m : ℕ) (A : Fin m → G → Skew n) :
      (fun z => f (constantExtension P Y (rotateSpins A z V))) =
      fun z => f (rotateSpins (fun i x => if x ∈ P then A i x else A i Y) z
        (constantExtension P Y V)) :=
    funext fun z => congrArg f (constantExtension_rotate P Y V m A z)
  obtain ⟨hs,a,ha,hj⟩ := h
  refine ⟨fun V hV m A => ?_,a,ha,?_⟩
  · change ContDiffAt ℝ r (fun z => f (constantExtension P Y (rotateSpins A z V))) 0
    rw [hfun V m A]
    exact hs (constantExtension P Y V) (extension_chords T P Y u V hV) m _
  · intro m hm V hV A hA
    change ‖iteratedFDeriv ℝ m (fun z => f (constantExtension P Y (rotateSpins A z V))) 0
      (fun j => Pi.single j 1)‖ ≤ a m
    rw [hfun V m A]
    exact hj m hm (constantExtension P Y V) (extension_chords T P Y u V hV) _
      (extension_weighted_dirs T P Y u hu A hA)

end SigmaModel.WindowRetained
