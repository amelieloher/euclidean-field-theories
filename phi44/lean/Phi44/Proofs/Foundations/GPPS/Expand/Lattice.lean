module

public import Phi44.Proofs.Foundations.GPPS.Expand.SpinLaws
import Phi44.Proofs.Foundations.GPPS.Expand.LatticeEnergy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! GPPS Remark 3.2 and phi44.tex, lines 2701–2703. The specification restricted to
the interior agrees with the spin law with the boundary contribution in the ghost field. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace Phi44.Proofs.GPPSExpand

open GPPS

private theorem unitVec_ne_zero (k : Fin 4) : unitVec k ≠ 0 := by
  intro h
  have hk := congrFun h k
  simp [unitVec] at hk

private theorem neighbour_ne (x : Site) (k : Fin 4) : x ≠ x + unitVec k := by
  intro h
  exact unitVec_ne_zero k (add_left_cancel ((add_zero x).trans h)).symm

private theorem glue_inside {U : Finset Site} (ζ : U → ℝ) (η : Field) (x : U) :
    glue U ζ η x.val = ζ x := by
  simp [glue, x.property]

private theorem pair_indicator_sum {U : Finset Site} [DecidableEq U] (ζ : U → ℝ) {a b : U} (hab : a ≠ b) :
    (∑ p ∈ Finset.univ.filter (fun p : U × U => p.1 ≠ p.2),
      (if s(some p.1.val, some p.2.val) = s(some a.val, some b.val) then (1 : ℝ) else 0) *
        ζ p.1 * ζ p.2) = 2 * (ζ a * ζ b) := by
  let S := Finset.univ.filter (fun p : U × U => p.1 ≠ p.2)
  let P (p : U × U) := s(some p.1.val, some p.2.val) = s(some a.val, some b.val)
  have he (p : U × U) : (if P p then (1 : ℝ) else 0) * ζ p.1 * ζ p.2 =
      if P p then ζ p.1 * ζ p.2 else 0 := by
    by_cases h : P p <;> simp [h]
  change ∑ p ∈ S, (if P p then (1 : ℝ) else 0) * ζ p.1 * ζ p.2 = _
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hS : S.filter P = {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
      Option.some.injEq, Subtype.coe_inj, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · exact And.right
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
  rw [hS, Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
  ring

private theorem interior_pair_sum (U : Finset Site) [DecidableEq U] (ζ : U → ℝ) (η : Field) :
    (∑ p ∈ Finset.univ.filter (fun p : U × U => p.1 ≠ p.2),
      (latticeInteriorCoupling U s(some p.1.val, some p.2.val) : ℝ) * ζ p.1 * ζ p.2) =
      2 * internalCross U (glue U ζ η) := by
  classical
  unfold latticeInteriorCoupling internalCross
  simp_rw [NNReal.coe_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hy : x + unitVec k ∈ U
  · let a : U := ⟨x, hx⟩
    let b : U := ⟨x + unitVec k, hy⟩
    have hab : a ≠ b := fun h => neighbour_ne x k (congrArg Subtype.val h)
    have h := pair_indicator_sum ζ hab
    simp_rw [hy, and_true, apply_ite (fun r : ℝ≥0 => (r : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [← show a.val = x from rfl, ← show b.val = x + unitVec k from rfl]
    rw [h, glue_inside, glue_inside, ite_true]
  · simp [hy]

private abbrev latticeJ (U : Finset Site) (e : Edge Site) : ℝ≥0 :=
  latticeInteriorCoupling U (e.map some)

private abbrev latticeK (U : Finset Site) (η : Field) (h : ℝ) : Edge (Option Site) → ℝ :=
  fieldCoupling U (latticeJ U) (fun x => latticeGhostField U η h x)

private theorem localEnergy_eq_volumeLog (g lam h : ℝ) (U : Finset Site)
    (η : Field) (ζ : U → ℝ) :
    -localEnergy g lam h U (glue U ζ η) =
      volumeLog g lam U (latticeK U η h) ζ - exteriorConstant U η := by
  rw [localEnergy_decomposition, fieldCoupling_log]
  simp only [latticeJ, Sym2.map_mk]
  conv_rhs =>
    arg 1
    arg 1
    arg 2
    arg 1
    tactic =>
      refine Eq.trans ?_ (interior_pair_sum U ζ η)
      congr 1
      ext p
      simp
  rw [← Finset.sum_coe_sort]
  simp_rw [glue_inside]
  have hsum : referenceLog g lam ζ =
      -(∑ x : U, (g / 4 * ζ x ^ 4 + ((8 + lam) / 2) * ζ x ^ 2)) := by
    rw [referenceLog, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold logDensity
    ring
  rw [hsum, Finset.sum_sub_distrib]
  ring

private theorem specification_map_density (g lam h : ℝ) (U : Finset Site) (η : Field) :
    (specification g lam h U η).map (restrictTo U) =
      (∫⁻ ζ, boltzmannWeight g lam h U η ζ)⁻¹ •
        volume.withDensity (boltzmannWeight g lam h U η) := by
  unfold specification
  have hm : Measurable (restrictTo U) :=
    Measurable.of_eval fun x => measurable_pi_apply x.val
  rw [Measure.map_smul (hf := hm.aemeasurable), Measure.map_map hm (measurable_glue U η)]
  have hid : restrictTo U ∘ (fun ζ => glue U ζ η) = id := by
    funext ζ x
    exact glue_inside ζ η x
  rw [hid, Measure.map_id]

private theorem tilted_sub_constant {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℝ) (c : ℝ) (hz : 0 < ∫ x, Real.exp (f x) ∂μ) :
    μ.tilted (fun x => f x - c) = μ.tilted f := by
  unfold Measure.tilted
  simp only [sub_eq_add_neg, Real.exp_add, integral_mul_const]
  congr 1
  funext x
  congr 1
  field_simp [hz.ne', (Real.exp_pos (-c)).ne']

/-- The restriction of the lattice specification to its finite volume has the GPPS
spin density, with all exterior terms absorbed into the ghost coefficients. -/
theorem specification_map_signed {g : ℝ} (hg : 0 < g) (lam h : ℝ) (U : Finset Site) (η : Field) :
    (specification g lam h U η).map (restrictTo U) =
      signedSpinLaw g lam U (fun e => latticeInteriorCoupling U (e.map some))
        (fun x => latticeGhostField U η h x) := by
  have hc := continuous_volumeLog g lam U (latticeK U η h)
  have hi := integrable_volumeLog (U := U) hg lam (latticeK U η h)
  have hi' : Integrable (fun ζ => Real.exp
      (volumeLog g lam U (latticeK U η h) ζ - exteriorConstant U η)) := by
    simp only [sub_eq_add_neg, Real.exp_add]
    exact hi.mul_const _
  rw [specification_map_density, signedSpinLaw_tilted hg]
  unfold boltzmannWeight
  simp_rw [localEnergy_eq_volumeLog]
  have hm : Measurable (fun ζ => volumeLog g lam U (latticeK U η h) ζ - exteriorConstant U η) :=
    (hc.sub continuous_const).measurable
  rw [normalizedDensity_eq_tilted hm hi']
  exact tilted_sub_constant _ _ (integral_exp_pos hi)

private theorem latticeGhostField_nonneg (U : Finset Site) (η : Field)
    (hη : ∀ x ∉ U, 0 ≤ η x) (x : Site) :
    0 ≤ latticeGhostField U η 0 x := by
  unfold latticeGhostField
  rw [zero_add]
  exact Finset.sum_nonneg fun k _ => add_nonneg
    (by split; positivity; exact hη _ ‹_›)
    (by split; positivity; exact hη _ ‹_›)

private theorem latticeCoupling_ordinary (U : Finset Site) (η : Field) (x y : Site) :
    latticeCoupling U η s(some x, some y) = latticeInteriorCoupling U s(some x, some y) := by
  simp [latticeCoupling]

private theorem latticeCoupling_ghost (U : Finset Site) (η : Field) (x : U) :
    latticeCoupling U η s(some x.val, none) = Real.toNNReal (latticeGhostField U η 0 x.val) := by
  unfold latticeCoupling latticeInteriorCoupling
  simp only [Sym2.eq_iff, Option.some.injEq, reduceCtorEq, and_false, or_false,
    false_and, ite_false, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single x.val]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · exact fun hn => (hn x.property).elim

private theorem cutCoupling_pair (U : Finset Site) (K : Edge (Option Site) → ℝ≥0) (a b : Option U) :
    cutCoupling K U true s(a.map Subtype.val, b.map Subtype.val) =
      K s(a.map Subtype.val, b.map Subtype.val) := by
  have h (x : Option U) : (x.map Subtype.val).elim (true = true) (· ∈ U) := by
    cases x with
    | none => rfl
    | some y => exact y.property
  unfold cutCoupling
  apply ite_eq_left
  intro z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact h a
  · exact h b

private theorem lattice_coupling_eq (U : Finset Site) (η : Field)
    (hη : ∀ x ∉ U, 0 ≤ η x) (a b : Option U) (hab : a ≠ b) :
    (cutCoupling (latticeCoupling U η) U true s(a.map Subtype.val, b.map Subtype.val) : ℝ) =
      latticeK U η 0 s(a.map Subtype.val, b.map Subtype.val) := by
  rw [cutCoupling_pair]
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some y =>
      have hs : s(none, some y.val) = s(some y.val, none) := Sym2.eq_swap
      simp only [Option.map_none, Option.map_some, hs, latticeCoupling_ghost, fieldCoupling,
        Sym2.lift_mk, y.property, dite_true, Real.coe_toNNReal _ (latticeGhostField_nonneg U η hη _)]
  | some x =>
    cases b with
    | none =>
      simp only [Option.map_none, Option.map_some, latticeCoupling_ghost, fieldCoupling,
        Sym2.lift_mk, x.property, dite_true, Real.coe_toNNReal _ (latticeGhostField_nonneg U η hη _)]
    | some y =>
      simp only [Option.map_some, latticeCoupling_ordinary, fieldCoupling, Sym2.lift_mk,
        latticeJ, Sym2.map_mk]

/-- At zero applied field and nonnegative exterior the restriction also agrees
with the nonnegative current law. -/
theorem specification_map_nonnegative {g : ℝ} (hg : 0 < g) (lam : ℝ) (U : Finset Site) (η : Field)
    (hη : ∀ x ∉ U, 0 ≤ η x) :
    (specification g lam 0 U η).map (restrictTo U) = spinLaw g lam U true (latticeCoupling U η) := by
  rw [specification_map_signed hg, signedSpinLaw_tilted hg, spinLaw_tilted hg]
  congr 1
  funext ζ
  rw [volumeLog_pairs, volumeLog_pairs]
  congr 2
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [lattice_coupling_eq U η hη p.1 p.2 hp]

end Phi44.Proofs.GPPSExpand
