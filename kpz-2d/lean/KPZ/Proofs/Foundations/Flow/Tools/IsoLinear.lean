module

public import KPZ.Statements.Transform
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Foundations.Weight.Lattice
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A linear isometry of the plane that preserves `lℤ²` preserves the cell `(-l/2, l/2)²`

If `M` is a linear isometry equivalence of the plane with `M (lℤ²) ⊆ lℤ²` and `M⁻¹ (lℤ²) ⊆ lℤ²`,
then the entries of `M⁻¹` on the basis vectors are integers (`M⁻¹ e_i ∈ ℤ²`), each row of `M`
is an integer vector of unit length (`∑_j n_{ij}² = 1`), hence `∑_j |n_{ij}| ≤ 1` and
`‖M x‖_∞ ≤ ‖x‖_∞`. Applied to `M` and `M⁻¹`, the cell is invariant, and `M` preserves Lebesgue
measure on it.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations.Tools

variable {l : ℝ≥0∞}

theorem entry_int {M : Plane ≃ₗᵢ[ℝ] Plane} (hl : 0 < l.toReal)
    (hM : ∀ v ∈ lattice l, M v ∈ lattice l) (i j : Fin 2) :
    ∃ n : ℤ, M (EuclideanSpace.single j (1 : ℝ)) i = n := by
  have hv : l.toReal • (EuclideanSpace.single j (1 : ℝ)) ∈ lattice l := by
    refine ⟨fun k => if k = j then 1 else 0, ?_⟩
    ext k
    by_cases hk : k = j <;> simp [hk]
  obtain ⟨m, hm⟩ := hM _ hv
  refine ⟨m i, ?_⟩
  rw [map_smul] at hm
  have := congrArg (fun w : Plane => w i) hm
  simp only [PiLp.smul_apply, smul_eq_mul] at this
  exact (mul_left_cancel₀ hl.ne' this).symm

private theorem abs_le_sq_int (n : ℤ) : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    calc |(n : ℝ)| = |(n : ℝ)| * 1 := (mul_one _).symm
      _ ≤ |(n : ℝ)| * |(n : ℝ)| := by gcongr
      _ = (n : ℝ) ^ 2 := by rw [← sq, sq_abs]

/-- The rows of a lattice-preserving linear isometry have `ℓ¹` norm at most `1`, so it does not
increase the sup norm. -/
theorem abs_apply_lt {M : Plane ≃ₗᵢ[ℝ] Plane} (hl : 0 < l.toReal)
    (hN : ∀ v ∈ lattice l, M.symm v ∈ lattice l) {x : Plane} {r : ℝ}
    (hx : ∀ j, |x j| < r) (i : Fin 2) : |M x i| < r := by
  obtain ⟨n0, h0⟩ := entry_int hl hN 0 i
  obtain ⟨n1, h1⟩ := entry_int hl hN 1 i
  set N := M.symm
  set a : Plane := N (EuclideanSpace.single i (1 : ℝ))
  have hnorm : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    have h := N.norm_map (EuclideanSpace.single i (1 : ℝ))
    rw [PiLp.norm_single, norm_one] at h
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    have h2 := congrArg (· ^ 2) h
    simp only [Real.norm_eq_abs, sq_abs, one_pow] at h2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hrow : M x i = a 0 * x 0 + a 1 * x 1 := by
    have h1 : M x i = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (M x) := by
      simp [EuclideanSpace.inner_single_left]
    have h2 : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (M x) = inner ℝ a x := by
      have := M.inner_map_map a x
      rw [show M a = EuclideanSpace.single i (1 : ℝ) from M.apply_symm_apply _] at this
      exact this
    rw [h1, h2]
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hs0 : |a 0| ≤ a 0 ^ 2 := by rw [h0]; exact abs_le_sq_int n0
  have hs1 : |a 1| ≤ a 1 ^ 2 := by rw [h1]; exact abs_le_sq_int n1
  set m := max |x 0| |x 1|
  have hm : m < r := max_lt (hx 0) (hx 1)
  have hm0 : |x 0| ≤ m := le_max_left _ _
  have hm1 : |x 1| ≤ m := le_max_right _ _
  have hm' : 0 ≤ m := (abs_nonneg _).trans hm0
  rw [hrow]
  calc |a 0 * x 0 + a 1 * x 1| ≤ |a 0 * x 0| + |a 1 * x 1| := abs_add_le _ _
    _ = |a 0| * |x 0| + |a 1| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ |a 0| * m + |a 1| * m := by gcongr
    _ = (|a 0| + |a 1|) * m := by ring
    _ ≤ 1 * m := by gcongr; linarith
    _ < r := by linarith

theorem mem_cell_iff (hlt : l < ⊤) (x : Plane) : x ∈ cell l ↔ ∀ i, |x i| < l.toReal / 2 := by
  refine forall_congr' fun i => ?_
  rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hlt.ne]
  constructor <;> intro h <;> linarith

theorem preimage_cell {M : Plane ≃ₗᵢ[ℝ] Plane} (hl : 0 < l) (hlt : l < ⊤)
    (hM : ∀ v ∈ lattice l, M v ∈ lattice l) (hN : ∀ v ∈ lattice l, M.symm v ∈ lattice l) :
    M ⁻¹' cell l = cell l := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  ext x
  simp only [mem_preimage, mem_cell_iff hlt]
  constructor
  · intro h i
    exact abs_apply_lt (M := M.symm) hL (by simpa using hM) (x := M x) h i |> fun h' => by
      simpa using h'
  · intro h i
    exact abs_apply_lt hL hN h i

theorem map_restrict_cell {M : Plane ≃ₗᵢ[ℝ] Plane} (hl : 0 < l) (hlt : l < ⊤)
    (hM : ∀ v ∈ lattice l, M v ∈ lattice l) (hN : ∀ v ∈ lattice l, M.symm v ∈ lattice l) :
    (volume.restrict (cell l)).map M = volume.restrict (cell l) := by
  have h := Measure.restrict_map M.continuous.measurable (KPZ.Maps.measurableSet_cell l)
    (μ := (volume : Measure Plane))
  rw [preimage_cell hl hlt hM hN, M.measurePreserving.map_eq] at h
  exact h.symm

theorem eq_linear_add (e : Plane ≃ᵃⁱ[ℝ] Plane) (z : Plane) :
    e z = e.linearIsometryEquiv z + e 0 := by
  have := e.map_vadd (0 : Plane) z
  simpa [vadd_eq_add] using this

theorem lattice_linear {e : Plane ≃ᵃⁱ[ℝ] Plane}
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) (v : Plane) :
    v ∈ lattice l ↔ e.linearIsometryEquiv v ∈ lattice l := by
  have := he v 0
  rwa [sub_zero, eq_linear_add e v, add_sub_cancel_right] at this

theorem map_fiber (e : Plane ≃ᵃⁱ[ℝ] Plane) (hl : 0 < l) (hlt : l < ⊤)
    (he : ∀ x y, x - y ∈ lattice l ↔ e x - e y ∈ lattice l) :
    (volume.restrict (cell l)).map (fun z => torusRep l (e z)) = volume.restrict (cell l) := by
  have hL := lattice_linear he
  set L := e.linearIsometryEquiv with hLdef
  have h1 : (volume.restrict (cell l)).map L = volume.restrict (cell l) :=
    map_restrict_cell hl hlt (fun v hv => (hL v).1 hv)
      (fun v hv => (hL _).2 (by rwa [L.apply_symm_apply]))
  have h2 := KPZ.Maps.map_torusRep_add l hl (e 0)
  have hfun : (fun z => torusRep l (e z)) = (fun z => torusRep l (z + e 0)) ∘ L := by
    funext z
    simp only [Function.comp, eq_linear_add e z, hLdef]
  have hm : Measurable fun z : Plane => torusRep l (z + e 0) :=
    (KPZ.Maps.measurable_torusRep l).comp (measurable_add_const _)
  rw [hfun, ← Measure.map_map hm L.continuous.measurable, h1, h2]

theorem rescale_linear (η : Mollifier) (d : ℝ) (M : Plane ≃ₗᵢ[ℝ] Plane) (w : Plane) :
    rescale d η (M w) = rescale d η w := by
  unfold rescale
  congr 1
  refine η.radial _ _ ?_
  rw [← map_smul, M.norm_map]

theorem periodize_linear (η : Mollifier) (d : ℝ) (M : Plane ≃ₗᵢ[ℝ] Plane)
    (hM : ∀ v, v ∈ lattice l ↔ M v ∈ lattice l) (u : Plane) :
    periodize l (rescale d η) (M u) = periodize l (rescale d η) u := by
  unfold periodize
  let σ : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨M β, (hM β).1 β.2⟩
      invFun := fun β => ⟨M.symm β, (hM _).2 (by rw [M.apply_symm_apply]; exact β.2)⟩
      left_inv := fun β => Subtype.ext (M.symm_apply_apply _)
      right_inv := fun β => Subtype.ext (M.apply_symm_apply _) }
  rw [← σ.tsum_eq (fun β : lattice l => rescale d η (M u - β))]
  refine tsum_congr fun β => ?_
  simp only [σ, Equiv.coe_fn_mk]
  rw [← map_sub, rescale_linear]

end KPZ.Foundations.Tools
