module

public import KPZ.Proofs.Sec10.Boxes.Lattice
public import KPZ.Proofs.Sec10.Boxes.Weighted
public import KPZ.Defs.Products
import KPZ.Proofs.Sec10.Boxes.Moments
import KPZ.Proofs.Foundations.Law.Invariance
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! The origin grid has the same height law on each translated tile. -/

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.Boxes

/-- An integer tile label as a point in the plane. -/
@[expose] public def tilePoint (z : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 <| Fin.cases (z.1 : ℝ) (fun _ => (z.2 : ℝ))

private theorem norm_three_add_four {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : Ω → ℝ} (hM : ∀ ω, 0 ≤ M ω) {q B : ℝ}
    (hq : 1 ≤ q) (hB : 0 ≤ B)
    (h : eLpNorm M (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    eLpNorm (fun ω => ENNReal.ofReal (3 * M ω + 4)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (3 * B + 4) := by
  let f (ω : Ω) := 3 * M ω + 4
  change eLpNorm (ENNReal.ofReal ∘ f) _ _ ≤ _
  rw [eLpNorm_ofReal f (ae_of_all _ fun ω => show 0 ≤ 3 * M ω + 4 from by
    have := hM ω
    positivity)]
  have he := norm_add_const (Q := P) (f := fun ω => 3 * M ω) hq 4
  have hh : eLpNorm (fun ω => 3 * M ω) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (3*B) := by
    change eLpNorm ((3 : ℝ) • M) _ _ ≤ _
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul_right h _
  exact he.trans ((add_le_add hh (ENNReal.ofReal_le_ofReal (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)).le)).trans_eq
    (ENNReal.ofReal_add (by positivity) (by norm_num)).symm)

/-- The finite-dimensional shear and time shift transfer the grid moment to
arbitrary translations of its two endpoint grids. -/
public theorem translated_grid_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {l : ℝ≥0∞} (η : Mollifier) {d v : ℝ} {ξ : NoiseSpace l → Ω → ℝ}
    (hξ : IsWhiteNoise l ξ P) (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    {s t : ℝ} (ht : 2 ≤ t) (u w : Plane) {n : ℕ} (hn : 1 ≤ n) {m q B : ℝ}
    (hq : 1 ≤ q) (hB : 0 ≤ B)
    (hgrid : eLpNorm (fun ω => ⨆ i : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      |twoEndedHeight η d v ξ 0 t (integerPoint n i.1) (integerPoint n i.2) ω - m|)
        (ENNReal.ofReal q) P ≤ ENNReal.ofReal B) :
    let M (ω : Ω) := ⨆ i : (Fin 2 → Fin n) × (Fin 2 → Fin n),
      |twoEndedHeight η d v ξ s (s+t) (integerPoint n i.1 + u) (integerPoint n i.2 + w) ω - m|
    eLpNorm (fun ω => ENNReal.ofReal (3*M ω+4)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal (3*B+4) := by
  intro M
  classical
  let ι := (Fin 2 → Fin n) × (Fin 2 → Fin n)
  have hc : Nonempty ι := ⟨(fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩), fun _ => ⟨0, Nat.zero_lt_of_lt hn⟩⟩
  let a := (Fintype.equivFin ι).symm
  let x (i : ι) := integerPoint n i.1
  let y (i : ι) := integerPoint n i.2
  let F (ω : Ω) (i : Fin (Fintype.card ι)) := twoEndedHeight η d v ξ 0 t (x (a i)) (y (a i)) ω
  let G (ω : Ω) (i : Fin (Fintype.card ι)) :=
    twoEndedHeight η d v ξ s (s+t) (x (a i)+u) (y (a i)+w) ω
  let T (g : Fin (Fintype.card ι) → ℝ) := ⨆ i, |g i - m|
  let drift := t⁻¹ • (w-u)
  have ht₀ : 0 < t := by linarith
  have hdt : t • drift = w-u := by
    dsimp [drift]
    rw [smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul]
  have hlaw := (Foundations.twoEndedInvariance η d v l hd hv hdl Ω P ξ hξ u drift s
    (Fintype.card ι) (fun _ => 0) (fun _ => t) (fun i => x (a i)) (fun i => y (a i))
    (fun _ => by linarith)).1
  have hmap : P.map G = P.map F := by
    simpa only [G, F, zero_add, add_comm t s, zero_smul, add_zero, hdt, add_assoc, show u + (w-u) = w by abel] using hlaw
  have hF : Measurable F := Measurable.of_eval fun i =>
    (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ 0 t (by linarith)).2.1 (x (a i)) (y (a i))
  have hG : Measurable G := Measurable.of_eval fun i =>
    (Foundations.twoEndedConvex η d v l hd hv hdl Ω P ξ hξ s (s+t) (by linarith)).2.1
      (x (a i) + u) (y (a i) + w)
  have hT : Measurable T := Measurable.iSup fun i =>
    continuous_abs.measurable.comp ((measurable_pi_apply (X := fun _ => ℝ) i).sub_const m)
  have hm₁ : T ∘ G = M := funext fun ω =>
    a.surjective.iSup_comp (fun i => |twoEndedHeight η d v ξ s (s+t) (x i+u) (y i+w) ω-m|)
  have hm₂ : T ∘ F = fun ω => ⨆ i : ι, |twoEndedHeight η d v ξ 0 t (x i) (y i) ω-m| := funext fun ω =>
    a.surjective.iSup_comp (fun i => |twoEndedHeight η d v ξ 0 t (x i) (y i) ω-m|)
  have hdom : eLpNorm M (ENNReal.ofReal q) P ≤ ENNReal.ofReal B := by
    rw [← hm₁, eLpNorm_comp_measurePreserving hT.aestronglyMeasurable ⟨hG, rfl⟩, hmap,
      ← eLpNorm_comp_measurePreserving hT.aestronglyMeasurable ⟨hF, rfl⟩, hm₂]
    exact hgrid
  exact norm_three_add_four (fun ω => (abs_nonneg _).trans (le_ciSup
    (Finite.bddAbove_range (fun i : ι => |twoEndedHeight η d v ξ s (s+t) (x i+u) (y i+w) ω-m|)) hc.some))
    hq hB hdom

private theorem floor_bounds {r z : ℝ} (hr : 1 ≤ r) :
    let k := (⌊z - r⁻¹⌋ : ℤ)
    1 ≤ r*z-r*k ∧ r*z-r*k ≤ r+1 ∧ |(k : ℝ)| ≤ |z|+2 := by
  intro k
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hl : (k : ℝ) ≤ z-r⁻¹ := Int.floor_le _
  have hu : z-r⁻¹ < (k : ℝ)+1 := Int.lt_floor_add_one _
  have hl' := mul_le_mul_of_nonneg_left hl hr₀.le
  have hu' := mul_le_mul_of_nonneg_left hu.le hr₀.le
  rw [mul_sub, mul_inv_cancel₀ hr₀.ne'] at hl' hu'
  have he : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  exact ⟨by linarith only [hl'], by linarith only [hu'],
    abs_le.mpr ⟨by linarith only [hu, he, neg_abs_le z],
      by linarith only [hl, inv_nonneg.mpr hr₀.le, le_abs_self z]⟩⟩

/-- Identify a translated physical box containing the scaled pair. The weight
at the original pair is controlled by the weight of the box label. -/
public theorem tile_cover {r α : ℝ} (hr : 1 ≤ r) (hα : 0 ≤ α) (x y : Plane) :
    ∃ (i : (ℤ × ℤ) × (ℤ × ℤ)) (w : Fin 2 ⊕ Fin 2 → ℝ),
      (∀ j, 1 ≤ w j ∧ w j ≤ r+1) ∧
      (pointPair w).1 + r • tilePoint i.1 = r • x ∧
      (pointPair w).2 + r • tilePoint i.2 = r • y ∧
      ((1+‖x‖+‖y‖)^α)⁻¹ ≤ 3^α * boxWeight α i := by
  let k (z : Plane) := (⌊z 0 - r⁻¹⌋, ⌊z 1 - r⁻¹⌋)
  let u (z : Plane) := r • z - r • tilePoint (k z)
  let w : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun j => (u x) j) (fun j => (u y) j)
  have he (z : Plane) (j : Fin 2) : (u z) j = r * z j - r * (⌊z j - r⁻¹⌋ : ℤ) := by
    fin_cases j <;> rfl
  have hw (z : Plane) (j : Fin 2) : 1 ≤ (u z) j ∧ (u z) j ≤ r+1 := by
    rw [he]
    exact ⟨(floor_bounds (z := z j) hr).1, (floor_bounds (z := z j) hr).2.1⟩
  refine ⟨(k x,k y), w, fun j => Sum.casesOn j (hw x) (hw y), ?_, ?_, ?_⟩
  · have hh : (pointPair w).1 = u x := rfl
    rw [hh]
    dsimp only [u]
    rw [sub_add_cancel]
  · have hh : (pointPair w).2 = u y := rfl
    rw [hh]
    dsimp only [u]
    rw [sub_add_cancel]
  · have hb (z : Plane) (j : Fin 2) :
        1 + |((⌊z j - r⁻¹⌋ : ℤ) : ℝ)| ≤ 3 * (1+‖z‖) := by
      have hh := (floor_bounds (z := z j) hr).2.2
      have hz := PiLp.norm_apply_le z j
      rw [Real.norm_eq_abs] at hz
      linarith only [hh, hz, norm_nonneg z]
    apply weight_comparison hα (by positivity)
    · exact (hb x 0).trans (by linarith only [norm_nonneg y])
    · exact (hb x 1).trans (by linarith only [norm_nonneg y])
    · exact (hb y 0).trans (by linarith only [norm_nonneg x])
    · exact (hb y 1).trans (by linarith only [norm_nonneg x])

end KPZ.Boxes
