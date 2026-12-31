module

public import KPZ.Proofs.SHF.Junction.MultiBochner
public import KPZ.Statements.Transform
import KPZ.Proofs.SHF.Junction.TorusUnfold
import KPZ.Proofs.Common.CellDecomposition
import KPZ.Proofs.Common.GaussianKernels
import KPZ.Proofs.Common.Cell
import KPZ.Proofs.Common.Lattice
import KPZ.Proofs.Foundations.Weight.Lattice
import KPZ.Proofs.Foundations.Maps.Torus

/-!
# Corollary 3.5 of the SHF paper on a torus: the law of ends

On a torus the law of ends of the proof of Corollary 3.5 (`paper-shf/sections/03-junction.tex:229`)
is `f(x) p^l_T(y - x) g(y)` on `cell²`; unfolded to the plane it is `multiEnds Ā B̄ T` with
`Ā = 1_cell A₀` and `B̄` periodic. This file has:

* the representative `torusRep l` of a point in the cell: it is periodic (`torus_rep_add`) and the
  identity on the open cell (`torus_rep_of_mem`);
* `β = multiEnds Ā B̄ T univ ≤ ∫_cell A₀² + ∫_cell B̄²` (`torus_multiEnds_le`), from
  `ab ≤ a² + b²` and `∫_cell ∑_β p_T(y + β - x) dy = ∫_cell ∑_β p_T(y + β - x) dx = 1`;
* `∫⁻_cell |f|² = ∫_cell f²` (`torus_lintegral_sq`) and the change of `f`, `g` on null subsets
  of the cell (`torus_integral_congr_ends`).
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.SHF

variable {l : ℝ≥0∞}

/-- The representative modulo `lℤ²` is periodic. -/
public theorem torus_rep_add (hl : 0 < l) (hlt : l < ⊤) (z : Plane) {a : Plane}
    (ha : a ∈ lattice l) : torusRep l (z + a) = torusRep l z := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  obtain ⟨m, rfl⟩ := ha
  unfold torusRep
  simp only [hL, ↓reduceDIte]
  congr 1
  funext i
  have h : (z + l.toReal • WithLp.toLp 2 (fun j => (m j : ℝ))) i = z i + m i • l.toReal := by
    simp [mul_comm]
  rw [h, toIcoMod_add_zsmul]

/-- The representative modulo `lℤ²` is the identity on the open cell. -/
public theorem torus_rep_of_mem (hl : 0 < l) (hlt : l < ⊤) {z : Plane} (hz : z ∈ cell l) :
    torusRep l z = z := by
  have hL : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt.ne
  have hz' := (KPZ.cell_mem_iff hlt.ne hL z).1 hz
  unfold torusRep
  simp only [hL, ↓reduceDIte]
  ext i
  simp only
  rw [toIcoMod_eq_self]
  have := abs_lt.1 (hz' i)
  constructor <;> linarith

/-- Reindexing a lattice sum by `β ↦ -β`. -/
public theorem torus_tsum_neg (f : Plane → ℝ≥0∞) :
    ∑' β : lattice l, f (-β) = ∑' β : lattice l, f β := by
  let e : lattice l ≃ lattice l :=
    { toFun := fun β => ⟨-β, WeightAux.neg_mem_lattice β.2⟩
      invFun := fun β => ⟨-β, WeightAux.neg_mem_lattice β.2⟩
      left_inv := fun β => Subtype.ext (neg_neg _)
      right_inv := fun β => Subtype.ext (neg_neg _) }
  exact e.tsum_eq (fun β : lattice l => f β)

private theorem torus_mul_le_sq (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · calc a * b ≤ b * b := mul_le_mul' h le_rfl
      _ = b ^ 2 := (sq b).symm
      _ ≤ _ := le_add_self
  · calc a * b ≤ a * a := mul_le_mul' le_rfl h
      _ = a ^ 2 := (sq a).symm
      _ ≤ _ := le_self_add

/-- The periodised heat kernel `∑_β p_T(y + β - x)`. -/
private noncomputable def torusS (l : ℝ≥0∞) (T : ℝ) (x y : Plane) : ℝ≥0∞ :=
  ∑' β : lattice l, ENNReal.ofReal (heatKernel T (y + β - x))

private theorem torus_measurable_heat (T : ℝ) :
    Measurable fun p : Plane × Plane => ENNReal.ofReal (heatKernel T (p.2 - p.1)) := by
  unfold heatKernel
  fun_prop

/-- **The mass of the unfolded law of ends**:
`multiEnds (1_cell A₀) B T univ ≤ ∫_cell A₀² + ∫_cell B²` for periodic `B`. -/
public theorem torus_multiEnds_le (hl : 0 < l) {A₀ B : Plane → ℝ≥0∞} (hA : Measurable A₀)
    (hB : Measurable B) (hBper : ∀ y a, a ∈ lattice l → B (y + a) = B y) {T : ℝ} (hT : 0 < T) :
    multiEnds ((cell l).indicator A₀) B T univ ≤
      (∫⁻ x in cell l, A₀ x ^ 2) + ∫⁻ y in cell l, B y ^ 2 := by
  have : Countable (lattice l) := KPZ.countable_lattice l
  have hc := Maps.measurableSet_cell l
  have hp := torus_measurable_heat T
  have hpx (x : Plane) : Measurable fun y => ENNReal.ofReal (heatKernel T (y - x)) := by
    unfold heatKernel; fun_prop
  have hpy (y : Plane) : Measurable fun x => ENNReal.ofReal (heatKernel T (y - x)) := by
    unfold heatKernel; fun_prop
  have hS : Measurable fun p : Plane × Plane => torusS l T p.1 p.2 :=
    Measurable.tsum fun β => by unfold heatKernel; fun_prop
  have hSx (x : Plane) : Measurable fun y => torusS l T x y :=
    Measurable.tsum fun β => by unfold heatKernel; fun_prop
  have hSy (y : Plane) : Measurable fun x => torusS l T x y :=
    Measurable.tsum fun β => by unfold heatKernel; fun_prop
  have hBS : Measurable fun p : Plane × Plane => B p.2 ^ 2 * torusS l T p.1 p.2 :=
    ((hB.comp measurable_snd).pow_const 2).mul hS
  have hBpx (x : Plane) : Measurable fun y => B y * ENNReal.ofReal (heatKernel T (y - x)) :=
    hB.mul (hpx x)
  have hBSx (x : Plane) : Measurable fun y => B y * torusS l T x y := hB.mul (hSx x)
  -- the two marginals of `S` on the cell
  have hS₁ (x : Plane) : ∫⁻ y in cell l, torusS l T x y = 1 := by
    rw [← lintegral_heatKernel_sub_right hT x]
    exact lintegral_cell_tsum_translate hl (hpx x)
  have hS₂ (y : Plane) : ∫⁻ x in cell l, torusS l T x y = 1 := by
    rw [← lintegral_heatKernel_sub_left hT y, ← lintegral_cell_tsum_translate hl (hpy y)]
    refine lintegral_congr fun x => ?_
    rw [torusS, ← torus_tsum_neg (fun b => ENNReal.ofReal (heatKernel T (y + b - x)))]
    refine tsum_congr fun β => ?_
    congr 2
    abel
  -- the mass as an integral over `cell²`
  have hdens : Measurable fun z : Plane × Plane =>
      (cell l).indicator A₀ z.1 * B z.2 * ENNReal.ofReal (heatKernel T (z.2 - z.1)) :=
    (((hA.indicator hc).comp measurable_fst).mul (hB.comp measurable_snd)).mul hp
  have hJ (x : Plane) : ∫⁻ y, B y * ENNReal.ofReal (heatKernel T (y - x)) =
      ∫⁻ y in cell l, B y * torusS l T x y := by
    rw [← lintegral_cell_tsum_translate hl (hBpx x)]
    refine lintegral_congr fun y => ?_
    rw [torusS, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun β => ?_
    rw [hBper y β β.2]
  have hmass : multiEnds ((cell l).indicator A₀) B T univ =
      ∫⁻ x in cell l, ∫⁻ y in cell l, A₀ x * B y * torusS l T x y := by
    rw [multiEnds, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      Measure.volume_eq_prod, lintegral_prod _ hdens.aemeasurable,
      ← lintegral_indicator hc]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ cell l
    · simp only [indicator_of_mem hx]
      have h₁ : ∫⁻ y, A₀ x * B y * ENNReal.ofReal (heatKernel T (y - x)) =
          A₀ x * ∫⁻ y, B y * ENNReal.ofReal (heatKernel T (y - x)) := by
        rw [← lintegral_const_mul _ (hBpx x)]
        exact lintegral_congr fun y => by ring
      rw [h₁, hJ x, ← lintegral_const_mul _ (hBSx x)]
      exact lintegral_congr fun y => by ring
    · simp only [indicator_of_notMem hx, zero_mul, lintegral_const]
  rw [hmass]
  calc ∫⁻ x in cell l, ∫⁻ y in cell l, A₀ x * B y * torusS l T x y
      ≤ ∫⁻ x in cell l, ∫⁻ y in cell l,
          (A₀ x ^ 2 * torusS l T x y + B y ^ 2 * torusS l T x y) := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [← add_mul]
        exact mul_le_mul' (torus_mul_le_sq _ _) le_rfl
    _ = (∫⁻ x in cell l, A₀ x ^ 2 * ∫⁻ y in cell l, torusS l T x y) +
          ∫⁻ x in cell l, ∫⁻ y in cell l, B y ^ 2 * torusS l T x y := by
        rw [← lintegral_add_right' _ hBS.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left' ((hSx x).const_mul _).aemeasurable,
          lintegral_const_mul _ (hSx x)]
    _ = (∫⁻ x in cell l, A₀ x ^ 2) +
          ∫⁻ y in cell l, B y ^ 2 * ∫⁻ x in cell l, torusS l T x y := by
        congr 1
        · exact lintegral_congr fun x => by rw [hS₁, mul_one]
        · rw [lintegral_lintegral_swap hBS.aemeasurable]
          exact lintegral_congr fun y => lintegral_const_mul _ (hSy y)
    _ = _ := by
        congr 1
        exact lintegral_congr fun y => by rw [hS₂, mul_one]

/-- `∫⁻_cell |f|² = ∫_cell f²` for `f ∈ L²(cell)`. -/
public theorem torus_lintegral_sq {f : Plane → ℝ} (hf : MemLp f 2 (volume.restrict (cell l))) :
    ∫⁻ x in cell l, ENNReal.ofReal |f x| ^ 2 = ENNReal.ofReal (∫ x in cell l, f x ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (ae_of_all _ fun x => sq_nonneg (f x))]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Changing `f` and `g` on null subsets of the cell does not change the cell integral. -/
public theorem torus_integral_congr_ends {n : ℕ} (F ψ : (Fin (n + 1) → Plane) → ℝ)
    {f f' g g' : Plane → ℝ} (hf : f =ᵐ[volume.restrict (cell l)] f')
    (hg : g =ᵐ[volume.restrict (cell l)] g') :
    ∫ x in univ.pi (fun _ : Fin (n + 1) => cell l), F x * (f (x 0) * ψ x * g (x (Fin.last n))) =
      ∫ x in univ.pi (fun _ : Fin (n + 1) => cell l),
        F x * (f' (x 0) * ψ x * g' (x (Fin.last n))) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  refine integral_congr_ae ?_
  filter_upwards [Measure.tendsto_eval_ae_ae (i := 0) hf,
    Measure.tendsto_eval_ae_ae (i := Fin.last n) hg] with x h₁ h₂
  rw [h₁, h₂]

end KPZ.SHF
