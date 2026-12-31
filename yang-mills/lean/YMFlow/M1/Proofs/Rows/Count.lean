module

public import YMFlow.M1.Defs.Common
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Graphs.Graphs01

/-!
# Diameters and counts of links (Statement 5.6)

`sdiam (torusImage x X) ≤ d(X)`, `|S| ≤ 4 (2 sdiam S + 1)⁴` for a finite set of links of `ℤ⁴` or of a
torus, the number of translates `x` with `e ∈ torusImage x Y` is at most `|Y|`, and a polynomial of
`d(X)` is at most a constant times `exp(c d(X))`.
-/

public section

noncomputable section

namespace YMFlow.M1.Rows

theorem sdiam_torusImage_le {L : ℕ+} (x : Pt (Torus L)) (X : Finset (Link ℤ)) :
    sdiam (torusImage x X) ≤ dOrigin X := by
  refine le_trans ?_ (le_max_left _ _)
  unfold sdiam
  refine Finset.sup_le fun ⟨a, b⟩ hee => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hee
  obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.1 h1
  obtain ⟨f2, hf2, rfl⟩ := Finset.mem_image.1 h2
  have hf : ldist f1 f2 ≤ (X ×ˢ X).sup fun ee => ldist ee.1 ee.2 :=
    Finset.le_sup (f := fun ee : Link ℤ × Link ℤ => ldist ee.1 ee.2) (b := (f1, f2))
      (Finset.mem_product.2 ⟨hf1, hf2⟩)
  refine le_trans ?_ hf
  unfold ldist pdist
  refine Finset.sup_le fun k _ => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun i => CoordAbs.cabs (f1.1 i - f2.1 i)) (Finset.mem_univ k))
  show (ZMod.valMinAbs _).natAbs ≤ _
  have : (proj L f1.1 + x) k - (proj L f2.1 + x) k = ((f1.1 k - f2.1 k : ℤ) : ZMod (L : ℕ)) := by
    simp [proj]
  simp only []
  rw [this]
  exact Lib.Graphs.natAbs_valMinAbs_cast_le (n := (L : ℕ)) _

theorem exists_T_torus (L : ℕ+) (d : ℕ) :
    ∃ T : Finset (Torus L), T.card ≤ 2 * d + 1 ∧ ∀ r : Torus L, CoordAbs.cabs r ≤ d → r ∈ T := by
  refine ⟨(Finset.Icc (-(d : ℤ)) d).image (fun t : ℤ => (t : Torus L)),
    Finset.card_image_le.trans (by simp; omega), fun r hr => ?_⟩
  refine Finset.mem_image.2 ⟨r.valMinAbs, ?_, ZMod.coe_valMinAbs r⟩
  simp only [CoordAbs.cabs] at hr
  simp only [Finset.mem_Icc]
  omega

theorem card_le_sdiam_torus {L : ℕ+} (S : Finset (Link (Torus L))) :
    S.card ≤ 4 * (2 * sdiam S + 1) ^ 4 :=
  Lib.Graphs.card_le_of_pdist (exists_T_torus L) S

/-- The `x` for which a link `e` of the torus lies in `torusImage x Y`: at most `|Y|`. -/
theorem card_translates_le {L : ℕ+} (e : Link (Torus L)) (Y : Finset (Link ℤ)) :
    (Finset.univ.filter fun x : Pt (Torus L) => e ∈ torusImage x Y).card ≤ Y.card := by
  have : (Finset.univ.filter fun x : Pt (Torus L) => e ∈ torusImage x Y) ⊆
      Y.image (fun f => e.1 - proj L f.1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusImage, Finset.mem_image] at hx
    obtain ⟨f, hf, hfe⟩ := hx
    refine Finset.mem_image.2 ⟨f, hf, ?_⟩
    have := congrArg Prod.fst hfe
    simp only at this
    rw [← this]; abel
  exact (Finset.card_le_card this).trans Finset.card_image_le

/-- `(1 + D)⁹ · 4 (2D+1)⁴ ≤ C₁ exp(c D)` for `c > 0`. -/
theorem poly_le_exp {c : ℝ} (hc : 0 < c) (D : ℝ) (hD : 0 ≤ D) :
    (1 + D) ^ 9 * (4 * (2 * D + 1) ^ 4) ≤
      4 * 2 ^ 4 * (13).factorial * Real.exp c / c ^ 13 * Real.exp (c * D) := by
  have h1 : (2 * D + 1) ^ 4 ≤ (2 * (1 + D)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 4
  have h2 : (1 + D) ^ 9 * (4 * (2 * D + 1) ^ 4) ≤ 4 * 2 ^ 4 * (1 + D) ^ 13 := by
    calc (1 + D) ^ 9 * (4 * (2 * D + 1) ^ 4) ≤ (1 + D) ^ 9 * (4 * (2 * (1 + D)) ^ 4) := by gcongr
      _ = 4 * 2 ^ 4 * (1 + D) ^ 13 := by ring
  have h4 : (c * (1 + D)) ^ 13 / (13).factorial ≤ Real.exp (c * (1 + D)) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hc4 : 0 < c ^ 13 := pow_pos hc _
  have hf : (0 : ℝ) < (13).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h6 : (1 + D) ^ 13 ≤ (13).factorial * Real.exp (c * (1 + D)) / c ^ 13 := by
    rw [le_div_iff₀ hc4]
    rw [div_le_iff₀ hf, mul_pow] at h4
    linarith
  have h7 : Real.exp (c * (1 + D)) = Real.exp c * Real.exp (c * D) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ 4 * 2 ^ 4 * (1 + D) ^ 13 := h2
    _ ≤ 4 * 2 ^ 4 * ((13).factorial * Real.exp (c * (1 + D)) / c ^ 13) := by gcongr
    _ = _ := by rw [h7]; ring

end YMFlow.M1.Rows
