module

public import SigmaModel.Proofs.Drift.FiniteSide.Polynomial

/-!
# Polynomial Gram functions in `DriftFiniteSide`

The near-alignment polynomial in L2664 is tested on products of sines
of differences of angles at the anchor and at the displaced sites.
-/

public section

namespace SigmaModel.DriftFiniteSide

variable {n : ℕ}

private theorem tilt_inner {e v : Amb n} (h : IsFrame e v) (s t : ℝ) :
    inner ℝ (tilt h s : Amb n) (tilt h t : Amb n) = Real.cos (s - t) := by
  have he : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_e, one_pow]
  have hv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, h.norm_v, one_pow]
  have he' : inner ℝ v e = 0 := (real_inner_comm _ _).trans h.orth
  simp only [tilt, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he, hv, h.orth, he', mul_one, mul_zero, add_zero, zero_add]
  rw [Real.cos_sub]
  ac_rfl

theorem tilt_tangent_inner {e v : Amb n} (h : IsFrame e v) (a b c : ℝ) :
    inner ℝ (tang (tilt h a : Amb n) (tilt h b : Amb n))
      (tang (tilt h a : Amb n) (tilt h c : Amb n)) =
      Real.sin (b - a) * Real.sin (c - a) := by
  unfold tang
  have he : inner ℝ (tilt h a : Amb n) (tilt h a : Amb n) = 1 := by rw [tilt_inner, sub_self,
    Real.cos_zero]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, he,
    mul_one, tilt_inner]
  rw [show b - c = (b - a) - (c - a) by ring, Real.cos_sub,
    show a - b = -(b - a) by ring, show a - c = -(c - a) by ring, Real.cos_neg, Real.cos_neg]
  ring

/-- The scalar used in the subtraction at degree two. -/
@[expose] noncomputable def affineSubtraction {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) : ℝ :=
  if m = 1 then ∑ i, dispInner (r i).1 (r i).2 else 0

/-- One polynomial shape applied to a Gram function on displacement letters. -/
@[expose] noncomputable def shapeGram {m : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin m → Site 0 0 × Site 0 0) (M : Site 0 0 → Site 0 0 → ℝ) : ℝ :=
  (∑ g ∈ sym, ∏ i, M (sqMap g (r i).1) (sqMap g (r i).2)) / sym.card -
    affineSubtraction r *
      ((∑ i, (M (step 0 0 i) (step 0 0 i) + M (-step 0 0 i) (-step 0 0 i))) / 4)

theorem shapeGram_eq_tilt {m : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin m → Site 0 0 × Site 0 0) (o : Site 0 0)
    {e v : Amb n} (h : IsFrame e v) (a : Site 0 0 → ℝ) :
    polyTermOn sym r o (fun x => tilt h (a x)) =
      shapeGram sym r (fun x y => Real.sin (a (o + x) - a o) *
        Real.sin (a (o + y) - a o)) := by
  unfold polyTermOn shapeGram affineSubtraction unitSquare tangAt
  simp only [← real_inner_self_eq_norm_sq, tilt_tangent_inner, sub_eq_add_neg]
  by_cases hm : m = 1 <;> simp [hm]

end SigmaModel.DriftFiniteSide
