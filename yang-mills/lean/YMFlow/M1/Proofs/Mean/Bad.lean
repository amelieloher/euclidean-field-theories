module

public import YMFlow.M1.Proofs.Mean.Glue
public import YMFlow.M1.Statements.FlowBounds
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc27
import YMFlow.Lib.Resolvent.Resolvent05

/-!
# Mean: the tail bound in the form used

`E_μ[𝒩_t] ≤ 6 L⁴ β^C exp(-c β min{t², τ t})` and `μ(U^{Θ_k} ∉ 𝒢₀) ≤ 6R⁴ β^C exp(-c β τ²/64)`, from the tail bound of Statement 5.4
(a bound for each plaquette) and the union bound; `|U^Θ(p)| = |U(qPlaq Θ p)|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M1.Mean

open YMFlow

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem measurableSet_plaq_gt {L : ℕ+} (p : Plaq (Torus L)) (t : ℝ) :
    MeasurableSet {U : Field (Torus L) (SU N) | t < absSU (hol U p)} :=
  measurableSet_lt measurable_const (Lib.Misc.continuous_absSU.comp (Lib.Misc.continuous_hol p)).measurable

theorem plaqCount_eq_sum {L : ℕ+} (t : ℝ) (U : Field (Torus L) (SU N)) :
    (plaqCount t U : ℝ) = ∑ p : Plaq (Torus L), {V : Field (Torus L) (SU N) | t < absSU (hol V p)}.indicator
      (fun _ => (1 : ℝ)) U := by
  classical
  unfold plaqCount
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : t < absSU (hol U p) <;> simp [Set.indicator, h]

theorem measurable_plaqCount {L : ℕ+} (t : ℝ) :
    Measurable fun U : Field (Torus L) (SU N) => (plaqCount t U : ℝ) := by
  have : (fun U : Field (Torus L) (SU N) => (plaqCount t U : ℝ)) = fun U =>
      ∑ p : Plaq (Torus L), {V : Field (Torus L) (SU N) | t < absSU (hol V p)}.indicator
        (fun _ => (1 : ℝ)) U := funext (plaqCount_eq_sum t)
  rw [this]
  exact Finset.measurable_sum _ fun p _ => measurable_const.indicator (measurableSet_plaq_gt p t)

theorem plaqCount_le {L : ℕ+} (t : ℝ) (U : Field (Torus L) (SU N)) :
    (plaqCount t U : ℝ) ≤ 6 * ((L : ℕ) : ℝ) ^ 4 := by
  classical
  unfold plaqCount
  have h : (Finset.univ.filter fun p : Plaq (Torus L) => t < absSU (hol U p)).card ≤
      Fintype.card (Plaq (Torus L)) := Finset.card_le_univ _
  have h2 : (Fintype.card (Plaq (Torus L)) : ℝ) = 6 * ((L : ℕ) : ℝ) ^ 4 := by
    simp only [Plaq, Fintype.card_prod, Nat.cast_mul]
    rw [Lib.Graphs.card_pt]
    have : Fintype.card {ij : Dir × Dir // ij.1 < ij.2} = 6 := by
      simp only [Fintype.card_subtype]; decide
    rw [this]; push_cast; ring
  calc _ ≤ (Fintype.card (Plaq (Torus L)) : ℝ) := by exact_mod_cast h
    _ = _ := h2

section Tail

variable {F : Flow K} {m : ℕ} {hm : F.Def m} {ct Ct : ℝ} (htail : Tail.Body F m hm ct Ct)

include htail in
theorem plaq_tail_enn (p : Plaq (Torus (F.side m))) {t : ℝ} (ht : 0 < t) :
    F.law m hm {U | t < absSU (hol U p)} ≤
      ENNReal.ofReal (F.βs m ^ Ct * Real.exp (-(ct * F.βs m * min (t ^ 2) (F.tau m hm * t)))) :=
  htail p t ht

include htail in
theorem integral_plaqCount_le (hα : 0 < F.βs m) {t : ℝ} (ht : 0 < t) :
    ∫ U, (plaqCount t U : ℝ) ∂(F.law m hm) ≤
      6 * ((F.side m : ℕ) : ℝ) ^ 4 *
        (F.βs m ^ Ct * Real.exp (-(ct * F.βs m * min (t ^ 2) (F.tau m hm * t)))) := by
  classical
  haveI := (@Lib.Misc.isProbabilityMeasure_law _ _ _ F _ hm)
  simp_rw [plaqCount_eq_sum]
  have hint : ∀ p ∈ (Finset.univ : Finset (Plaq (Torus (F.side m)))), Integrable
      (fun U : Field (Torus (F.side m)) (SU N) => {V : Field (Torus (F.side m)) (SU N) | t < absSU (hol V p)}.indicator
        (fun _ => (1 : ℝ)) U) (F.law m hm) := fun p _ =>
    (integrable_const (1 : ℝ)).indicator (measurableSet_plaq_gt p t)
  rw [integral_finsetSum _ hint]
  have h1 : ∀ p : Plaq (Torus (F.side m)), ∫ U, {V : Field (Torus (F.side m)) (SU N) | t < absSU (hol V p)}.indicator
        (fun _ => (1 : ℝ)) U ∂(F.law m hm) ≤
      F.βs m ^ Ct * Real.exp (-(ct * F.βs m * min (t ^ 2) (F.tau m hm * t))) := fun p => by
    rw [integral_indicator_const _ (measurableSet_plaq_gt p t), smul_eq_mul, mul_one]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (plaq_tail_enn htail p ht)
  refine (Finset.sum_le_sum fun p _ => h1 p).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (Fintype.card (Plaq (Torus (F.side m))) : ℝ) = 6 * ((F.side m : ℕ) : ℝ) ^ 4 := by
    simp only [Plaq, Fintype.card_prod, Nat.cast_mul]
    rw [Lib.Graphs.card_pt]
    have : Fintype.card {ij : Dir × Dir // ij.1 < ij.2} = 6 := by
      simp only [Fintype.card_subtype]; decide
    rw [this]; push_cast; ring
  rw [h2]

include htail in
theorem bad_prob (hα : 0 < F.βs m) (hτ : 0 < F.tau m hm) {R : ℕ} (k : CubeIdx ((F.side m : ℕ+) : ℕ) R) :
    (F.law m hm).real {U | (cubeSym R k).pull U ∉ F.G0 m hm R} ≤
      6 * (R : ℝ) ^ 4 * (F.βs m ^ Ct * Real.exp (-(ct * F.βs m * (F.tau m hm ^ 2 / 64)))) := by
  classical
  set τ := F.tau m hm with hτdef
  set x : ℝ := F.βs m ^ Ct * Real.exp (-(ct * F.βs m * (τ ^ 2 / 64))) with hx
  have hx0 : 0 ≤ x := by positivity
  have hmin : min ((τ / 8) ^ 2) (τ * (τ / 8)) = τ ^ 2 / 64 := by
    rw [min_eq_left (by nlinarith)]; ring
  have hpt : ∀ p : Plaq (Torus (F.side m)),
      F.law m hm {U | τ / 8 < absSU (hol U p)} ≤ ENNReal.ofReal x := fun p => by
    have := plaq_tail_enn htail p (show 0 < τ / 8 by positivity)
    rwa [hmin] at this
  set Θ := cubeSym R k with hΘ
  set Pint : Finset (Plaq (Torus (F.side m))) :=
    Finset.univ.filter fun p => ∀ l, InternalY0 R (p.links l) with hPint
  have hsub : {U : Field (Torus (F.side m)) (SU N) | Θ.pull U ∉ F.G0 m hm R} ⊆
      ⋃ p ∈ Pint, {U | τ / 8 < absSU (hol U (Lib.Misc.qPlaq Θ p))} := by
    intro U hU
    simp only [Set.mem_setOf_eq, Flow.G0, not_forall, not_le] at hU
    obtain ⟨p, hp, hlt⟩ := hU
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨p, ?_, ?_⟩
    · simp [hPint, hp]
    · rw [← Lib.Misc.absSU_hol_pull (Lib.Resolvent.cubeSym_perm R k) U p]; exact hlt
  have h1 : F.law m hm {U | Θ.pull U ∉ F.G0 m hm R} ≤ (Pint.card : ℝ≥0∞) * ENNReal.ofReal x := by
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le Pint _).trans ?_
    calc ∑ p ∈ Pint, F.law m hm {U | τ / 8 < absSU (hol U (Lib.Misc.qPlaq Θ p))}
        ≤ ∑ _p ∈ Pint, ENNReal.ofReal x := Finset.sum_le_sum fun p _ => hpt (Lib.Misc.qPlaq Θ p)
      _ = _ := by simp
  have hcard : (Pint.card : ℝ) ≤ 6 * (R : ℝ) ^ 4 := by
    have := card_plaq_Y0_le (L := F.side m) R
    exact_mod_cast this
  have h2 : (Pint.card : ℝ≥0∞) * ENNReal.ofReal x ≤ ENNReal.ofReal (6 * (R : ℝ) ^ 4 * x) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hx0)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h1.trans h2)

end Tail

end YMFlow.M1.Mean
