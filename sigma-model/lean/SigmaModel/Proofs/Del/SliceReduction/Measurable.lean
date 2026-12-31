module

public import SigmaModel.Defs.Del.Insertion
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# Measurability of the insertion cost

Tools for `DelSliceReduction.Stmt`, P2:L3927–3932: the insertion event and the literal
insertion map of P2:L3898–3912 are measurable.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.DelSliceReduction

open SigmaModel.Compact SigmaModel.Del

variable {R : ℕ} [NeZero R]

theorem measurableSet_insertionEvent (D s : ℝ) (p : Site R R) :
    MeasurableSet (insertionEvent D s p) := by
  have h : insertionEvent D s p = ⋂ e : Bond R, ⋂ (_ : e.1 ∈ testSquare D s p),
      ⋂ (_ : e.tip ∈ testSquare D s p), {q | chord q e < s ^ (-4 : ℝ)} := by
    ext q
    simp only [insertionEvent, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine .iInter fun e => .iInter fun _ => .iInter fun _ => ?_
  exact (isOpen_lt (CompactLaws.continuous_chord e) continuous_const).measurableSet

private def crossAmb (u v : Amb 3) : Amb 3 :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v))

private theorem measurable_crossAmb {α : Type*} [MeasurableSpace α] {u v : α → Amb 3}
    (hu : Measurable u) (hv : Measurable v) : Measurable fun a => crossAmb (u a) (v a) := by
  have hc : Continuous fun a : Amb 3 × Amb 3 => crossAmb a.1 a.2 := by
    unfold crossAmb
    simp only [cross_apply]
    fun_prop
  exact hc.measurable.comp (hu.prodMk hv)

private theorem measurable_frameVector (frame : Sph 3 → Sph 3) (hf : Measurable frame) :
    Measurable fun z : Sph 3 × Sph 2 => frameVector frame z.1 z.2 := by
  have hb : Measurable fun z : Sph 3 × Sph 2 => (z.1 : Amb 3) :=
    measurable_subtype_coe.comp measurable_fst
  have hfr : Measurable fun z : Sph 3 × Sph 2 => (frame z.1 : Amb 3) :=
    measurable_subtype_coe.comp (hf.comp measurable_fst)
  have hv : ∀ i : Fin 2, Measurable fun z : Sph 3 × Sph 2 => z.2.val i := by
    intro i
    have hc : Continuous fun v : Sph 2 => v.val i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
    exact hc.measurable.comp measurable_snd
  exact ((hv 0).smul hfr).add ((hv 1).smul (measurable_crossAmb hb hfr))

/-- At a fixed position the profile is a fixed combination of the frame. -/
private theorem profileAt_eq (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (sign : Fin 2) (y : E2) :
    ∃ k₀ k₁ k₂ : ℝ, ∀ (b : Sph 3) (v : Sph 2),
      profileAt ψ radius t frame b v sign y =
        k₀ • frameVector frame b v + k₁ • crossAmb (b : Amb 3) (frameVector frame b v) +
          k₂ • (b : Amb 3) :=
  ⟨_, _, _, fun _ _ => rfl⟩

private theorem measurable_profileAt {α : Type*} [MeasurableSpace α] (ψ : ℝ → ℝ)
    (radius t : ℝ) (frame : Sph 3 → Sph 3) (hf : Measurable frame) (sign : Fin 2) (y : E2)
    {b : α → Sph 3} {v : α → Sph 2} (hb : Measurable b) (hv : Measurable v) :
    Measurable fun z => profileAt ψ radius t frame (b z) (v z) sign y := by
  obtain ⟨k₀, k₁, k₂, h⟩ := profileAt_eq ψ radius t frame sign y
  simp only [h]
  have hb' : Measurable fun z => (b z : Amb 3) := measurable_subtype_coe.comp hb
  have ha : Measurable fun z => frameVector frame (b z) (v z) :=
    (measurable_frameVector frame hf).comp (hb.prodMk hv)
  exact ((ha.const_smul k₀).add ((measurable_crossAmb hb' ha).const_smul k₁)).add
    (hb'.const_smul k₂)

private theorem measurable_rotation {α : Type*} [MeasurableSpace α] {a c v : α → Amb 3}
    (ha : Measurable a) (hc : Measurable c) (hv : Measurable v) :
    Measurable fun z => Bg.shortestRotation (a z) (c z) (v z) := by
  have e : ∀ a c v : Amb 3, Bg.shortestRotation a c v =
      v - (1 + inner ℝ a c)⁻¹ • (inner ℝ (a + c) v • (a + c)) +
        (2 : ℝ) • (inner ℝ a v • c) := by
    intro a c v
    rfl
  simp only [e]
  have hs : Measurable fun z => a z + c z := ha.add hc
  have h1 : Measurable fun z => (1 + inner ℝ (a z) (c z))⁻¹ :=
    ((ha.inner hc).const_add 1).inv
  have h2 : Measurable fun z => inner ℝ (a z + c z) (v z) • (a z + c z) :=
    (hs.inner (𝕜 := ℝ) hv).smul hs
  have h3 : Measurable fun z => inner ℝ (a z) (v z) • c z := (ha.inner (𝕜 := ℝ) hv).smul hc
  exact (hv.sub (h1.smul h2)).add (h3.const_smul (2 : ℝ))

open Classical in
private theorem measurable_unitSpinOr {α : Type*} [MeasurableSpace α] {n : ℕ} {a : α → Amb n}
    {q : α → Sph n} (ha : Measurable a) (hq : Measurable q) :
    Measurable fun z => if h : a z ≠ 0 then unitSpin (a z) h else q z := by
  have hval : Measurable fun z =>
      ((if h : a z ≠ 0 then unitSpin (a z) h else q z : Sph n) : Amb n) := by
    have e : (fun z => ((if h : a z ≠ 0 then unitSpin (a z) h else q z : Sph n) : Amb n)) =
        fun z => if a z ≠ 0 then ‖a z‖⁻¹ • a z else (q z : Amb n) := by
      funext z
      by_cases h : a z ≠ 0
      · rw [dite_eq_left h, ite_eq_left h]
        rfl
      · rw [dite_eq_right h, ite_eq_right h]
    rw [e]
    exact Measurable.ite (ha (measurableSet_singleton 0).compl) (ha.norm.inv.smul ha)
      (measurable_subtype_coe.comp hq)
  exact hval.subtype_mk

omit [NeZero R] in
theorem measurable_insertionMap (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (hf : Measurable frame) (p base : Site R R) (sign : Fin 2) :
    Measurable fun z : Spins R 3 × Sph 2 =>
      insertionMap ψ radius t frame p base z.2 sign z.1 := by
  classical
  refine Measurable.of_eval fun x => ?_
  have hbase : Measurable fun z : Spins R 3 × Sph 2 => z.1 base :=
    (measurable_pi_apply base).comp measurable_fst
  have hx : Measurable fun z : Spins R 3 × Sph 2 => z.1 x :=
    (measurable_pi_apply x).comp measurable_fst
  have hb : Measurable fun z : Spins R 3 × Sph 2 => (z.1 base : Amb 3) :=
    measurable_subtype_coe.comp hbase
  have hq : Measurable fun z : Spins R 3 × Sph 2 => (z.1 x : Amb 3) :=
    measurable_subtype_coe.comp hx
  have hw := measurable_profileAt ψ radius t frame hf sign (faceOffset p x) hbase
    (measurable_snd : Measurable fun z : Spins R 3 × Sph 2 => z.2)
  have hrot := measurable_rotation hb hw hq
  unfold insertionMap
  dsimp only
  exact measurable_unitSpinOr hrot hx

omit [NeZero R] in
/-- The integrand of the insertion cost on one face. -/
theorem measurable_insertionTerm (ψ : ℝ → ℝ) (radius t : ℝ) (frame : Sph 3 → Sph 3)
    (hfr : Measurable frame) (p base : Site R R) (f : Spins R 3 → ℂ) (hf : Measurable f) :
    Measurable fun q : Spins R 3 => (∑ sign : Fin 2, ∫⁻ v, ENNReal.ofReal
      (‖f (insertionMap ψ radius t frame p base v sign q) - f q‖ ^ 2) ∂sphUnif 2) / 2 := by
  have := isProbabilityMeasure_sphUnif (n := 2) (by norm_num)
  have h : ∀ sign : Fin 2, Measurable fun q : Spins R 3 => ∫⁻ v, ENNReal.ofReal
      (‖f (insertionMap ψ radius t frame p base v sign q) - f q‖ ^ 2) ∂sphUnif 2 := by
    intro sign
    refine Measurable.lintegral_prod_right' (f := fun z : Spins R 3 × Sph 2 => ENNReal.ofReal
      (‖f (insertionMap ψ radius t frame p base z.2 sign z.1) - f z.1‖ ^ 2)) ?_
    exact ENNReal.measurable_ofReal.comp
      (((hf.comp (measurable_insertionMap ψ radius t frame hfr p base sign)).sub
        (hf.comp measurable_fst)).norm.pow_const 2)
  exact (Finset.measurable_sum _ fun sign _ => h sign).div_const 2

end SigmaModel.DelSliceReduction
