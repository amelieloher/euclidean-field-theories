module

public import KPZ.Statements.Transform
import KPZ.Proofs.Common.Lattice

/-!
# The lattice, periodisation, reduction modulo `l` and changes of units

Elementary facts on `lattice l` and `periodize l`: the lattice is a subgroup, `periodize l f` is
invariant under lattice translations, the reduction `torusRep l` moves a point by a lattice vector,
and the change of units `x ↦ a⁻¹ x`, `l ↦ l / a`, `d ↦ d / a` multiplies `periodize l (rescale d η)`
by `a²` (Section 8.1).
-/

public section

open scoped ENNReal

namespace KPZ.WeightAux

theorem zero_mem_lattice (l : ℝ≥0∞) : (0 : Plane) ∈ lattice l :=
  ⟨0, by ext i; simp⟩

theorem neg_mem_lattice {l : ℝ≥0∞} {a : Plane} (ha : a ∈ lattice l) : -a ∈ lattice l := by
  simpa using KPZ.sub_mem_lattice (zero_mem_lattice l) ha

/-- `periodize l f` is invariant under translations by lattice vectors. -/
theorem periodize_add_lattice (l : ℝ≥0∞) (f : Plane → ℝ) (x : Plane) {w : Plane}
    (hw : w ∈ lattice l) : periodize l f (x + w) = periodize l f x := by
  unfold periodize
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨β.1 - w, KPZ.sub_mem_lattice β.2 hw⟩
      invFun := fun β => ⟨β.1 + w, KPZ.add_mem_lattice β.2 hw⟩
      left_inv := fun β => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun β => Subtype.ext (add_sub_cancel_right _ _) }
  rw [← e.tsum_eq (fun β : lattice l => f (x - β))]
  refine tsum_congr fun β => ?_
  simp only [e, Equiv.coe_fn_mk]
  congr 1
  abel

/-- The reduction modulo `l` moves a point by a lattice vector. -/
theorem torusRep_sub_mem (l : ℝ≥0∞) (z : Plane) : torusRep l z - z ∈ lattice l := by
  unfold torusRep
  split_ifs with hl
  · have h : ∀ i, ∃ n : ℤ, toIcoMod hl (-(l.toReal / 2)) (z i) - z i = l.toReal * n := by
      intro i
      refine ⟨-toIcoDiv hl (-(l.toReal / 2)) (z i), ?_⟩
      rw [toIcoMod, zsmul_eq_mul]
      push_cast
      ring
    choose m hm using h
    refine ⟨m, ?_⟩
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    exact (hm i).symm
  · simpa using zero_mem_lattice l

/-- The change of units for the periodised kernel: `(η_{d/a})^{l/a}(x/a) = a² (η_d)^l(x)`. -/
theorem periodize_unit (η : Mollifier) {a d : ℝ} (ha : 0 < a) (l : ℝ≥0∞) (x : Plane) :
    periodize (l / ENNReal.ofReal a) (rescale (d / a) η) (a⁻¹ • x) =
      a ^ 2 * periodize l (rescale d η) x := by
  have hr : ∀ y : Plane, rescale (d / a) η (a⁻¹ • y) = a ^ 2 * rescale d η y := by
    intro y
    unfold rescale
    rw [smul_smul, show (d / a)⁻¹ * a⁻¹ = d⁻¹ by field_simp, div_pow, inv_div]
    ring
  have hlt : (l / ENNReal.ofReal a).toReal = l.toReal / a := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le]
  unfold periodize
  let e : lattice l ≃ lattice (l / ENNReal.ofReal a) :=
    { toFun := fun β => ⟨a⁻¹ • β.1, by
        obtain ⟨m, hm⟩ := β.2
        refine ⟨m, ?_⟩
        rw [← hm, hlt, smul_smul]
        field_simp⟩
      invFun := fun β => ⟨a • β.1, by
        obtain ⟨m, hm⟩ := β.2
        refine ⟨m, ?_⟩
        rw [← hm, hlt, smul_smul]
        field_simp⟩
      left_inv := fun β => Subtype.ext (by simp [smul_smul, ha.ne'])
      right_inv := fun β => Subtype.ext (by simp [smul_smul, ha.ne']) }
  rw [← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun β => ?_
  simp only [e, Equiv.coe_fn_mk]
  rw [← smul_sub, hr]

end KPZ.WeightAux
