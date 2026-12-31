module

public import SigmaModel.Statements.Bg.Kernels.LatticeLogSum
import Mathlib.Tactic.FieldSimp

/-!
# Centered frequency grids

For the cutoff polar sum (P2:L5463), the frequencies of a smaller square
torus embed by their centered integer representatives.
-/

public section

namespace SigmaModel.GeomPolarSum

open Bg

private theorem valMinAbs_cast {q m : ℕ} [NeZero q] [NeZero m] (hqm : q ≤ m)
    (x : ZMod q) : ((x.valMinAbs : ℤ) : ZMod m).valMinAbs = x.valMinAbs := by
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
  have hx := x.valMinAbs_mem_Ioc
  change -(q : ℤ) < x.valMinAbs * 2 ∧ x.valMinAbs * 2 ≤ q at hx
  change -(m : ℤ) < x.valMinAbs * 2 ∧ x.valMinAbs * 2 ≤ m
  omega


/-- The normalized inverse-square momentum weights agree on nested centered grids. -/
theorem centered_momentum_embedding {q m : ℕ} [NeZero q] [NeZero m] (hqm : q ≤ m) :
    ∃ e : RectTorus q q ↪ RectTorus m m, e 0 = 0 ∧
      ∀ k, (∑ i, (torusMomentum (e k) i) ^ 2)⁻¹ / (m : ℝ) ^ 2 =
        (∑ i, (torusMomentum k i) ^ 2)⁻¹ / (q : ℝ) ^ 2 := by
  let f : RectTorus q q → RectTorus m m :=
    fun k => (↑k.1.valMinAbs, ↑k.2.valMinAbs)
  have hfst (k : RectTorus q q) : (f k).1.valMinAbs = k.1.valMinAbs :=
    valMinAbs_cast hqm k.1
  have hsnd (k : RectTorus q q) : (f k).2.valMinAbs = k.2.valMinAbs :=
    valMinAbs_cast hqm k.2
  have hinj : Function.Injective f := by
    intro k l hkl
    apply Prod.ext
    · apply ZMod.injective_valMinAbs
      rw [← hfst k, ← hfst l, hkl]
    · apply ZMod.injective_valMinAbs
      rw [← hsnd k, ← hsnd l, hkl]
  refine ⟨⟨f, hinj⟩, ?_, ?_⟩
  · change f 0 = 0
    simp [f]
  intro k
  change (∑ i, (torusMomentum (f k) i) ^ 2)⁻¹ / (m : ℝ) ^ 2 =
    (∑ i, (torusMomentum k i) ^ 2)⁻¹ / (q : ℝ) ^ 2
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_inv, ← mul_inv]
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [torusMomentum, Matrix.cons_val_zero, Matrix.cons_val_one, hfst, hsnd]
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

end SigmaModel.GeomPolarSum
