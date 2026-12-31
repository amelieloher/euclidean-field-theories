module

public import Phi44.Proofs.Foundations.GPPS.Expand.Expansion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Identification of the signed and nonnegative GPPS spin laws and current weights. -/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace Phi44.Proofs.GPPSExpand

open GPPS

variable {V : Type} {U : Finset V}

/-- The real coupling places the applied field on each ghost bond. -/
@[expose] def fieldCoupling (U : Finset V) (J : Edge V → ℝ≥0) (h : U → ℝ) :
    Edge (Option V) → ℝ :=
  Sym2.lift ⟨(fun a b => match a, b with
    | some x, some y => J s(x, y)
    | some x, none | none, some x => if hx : x ∈ U then h ⟨x, hx⟩ else 0
    | none, none => 0), by
      intro a b
      cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

private theorem fieldCoupling_weight (g lam : ℝ) (J : Edge V → ℝ≥0) (h : U → ℝ)
    (A : Moment V) :
    realWeight g lam U (fieldCoupling U J h) A = signedCurrentWeight g lam U J h A := by
  funext n
  unfold realWeight signedCurrentWeight
  simp only [fieldCoupling]
  split
  · congr 1
    unfold Finsupp.prod
    refine Finset.prod_congr rfl fun e _ => ?_
    have he : ¬ (e.IsDiag ∨ ¬ ∀ z ∈ e, z.elim True (· ∈ U)) ↔ admissible U e := by
      simp only [not_or, not_not, admissible]
    by_cases ha : admissible U e
    · simp only [ha, he.mpr ha, ite_true, ite_false]
      rfl
    · have hb := not_not.mp (mt he.mp ha)
      simp only [ha, hb, ite_true, ite_false]
  · rfl

theorem fieldCoupling_log (g lam : ℝ) (J : Edge V → ℝ≥0) (h : U → ℝ) (φ : U → ℝ) :
    volumeLog g lam U (fieldCoupling U J h) φ =
      referenceLog g lam φ +
        (∑ p ∈ Finset.univ.filter (fun p : U × U => p.1 ≠ p.2),
          (J s(p.1.val, p.2.val) : ℝ) * φ p.1 * φ p.2) / 2 + ∑ x : U, h x * φ x := by
  classical
  rw [volumeLog_pairs]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_option]
  simp [fieldCoupling, pinned]
  rw [Finset.sum_add_distrib]
  ring

theorem signedSpinWeight_exp (g lam : ℝ) (J : Edge V → ℝ≥0) (h : U → ℝ) (φ : U → ℝ) :
    signedSpinWeight g lam U J h φ = ENNReal.ofReal (Real.exp (volumeLog g lam U (fieldCoupling U J h) φ)) := by
  rw [signedSpinWeight, prod_singleWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    fieldCoupling_log, add_assoc]

theorem signedSpinLaw_tilted {g : ℝ} (hg : 0 < g) (lam : ℝ) (J : Edge V → ℝ≥0) (h : U → ℝ) :
    signedSpinLaw g lam U J h = volume.tilted (volumeLog g lam U (fieldCoupling U J h)) := by
  unfold signedSpinLaw
  rw [funext (signedSpinWeight_exp g lam J h)]
  exact normalizedDensity_eq_tilted (continuous_volumeLog g lam U _).measurable
    (integrable_volumeLog hg lam _)

/-- The signed branch of Proposition 3.1. Its denominator is the positive normalized
sourceless spin integral, with the signs of the ghost coefficients retained. -/
theorem signed_expansion {g : ℝ} (hg : 0 < g) (lam : ℝ)
    (J : Edge V → ℝ≥0) (h : U → ℝ) (A : Moment V) :
    IsProbabilityMeasure (signedSpinLaw g lam U J h) ∧
    Integrable (monomial U A) (signedSpinLaw g lam U J h) ∧
    Summable (signedCurrentWeight g lam U J h A) ∧
    Summable (signedCurrentWeight g lam U J h 0) ∧
    0 < (∑' n, signedCurrentWeight g lam U J h 0 n) ∧
    (∫ φ, monomial U A φ ∂signedSpinLaw g lam U J h) =
      (∑' n, signedCurrentWeight g lam U J h A n) / (∑' n, signedCurrentWeight g lam U J h 0 n) := by
  obtain ⟨hp, hi, hz, he⟩ := tilted_volume (U := U) g hg lam (fieldCoupling U J h) A
  have ha := (hasSum_realWeight (U := U) hg lam (fieldCoupling U J h) A).summable
  have h0 := (hasSum_realWeight (U := U) hg lam (fieldCoupling U J h) 0).summable
  simp_rw [fieldCoupling_weight] at hz he ha h0
  rw [signedSpinLaw_tilted hg]
  exact ⟨hp, hi, ha, h0, hz, he⟩

/-- The nonnegative spin weight uses the same unordered-coordinate log density. -/
theorem spinWeight_exp (g lam : ℝ) (ghost : Bool) (K : Edge (Option V) → ℝ≥0) (φ : U → ℝ) :
    spinWeight g lam U ghost K φ =
      ENNReal.ofReal (Real.exp (volumeLog g lam U (fun e => cutCoupling K U ghost e) φ)) := by
  rw [spinWeight, prod_singleWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    volumeLog_pairs]
  rfl

theorem spinLaw_tilted {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) :
    spinLaw g lam U ghost K = volume.tilted (volumeLog g lam U (fun e => cutCoupling K U ghost e)) := by
  unfold spinLaw
  rw [funext (spinWeight_exp (U := U) g lam ghost K)]
  exact normalizedDensity_eq_tilted (continuous_volumeLog g lam U _).measurable
    (integrable_volumeLog hg lam _)

private theorem cutCoupling_eq_zero {ghost : Bool} (K : Edge (Option V) → ℝ≥0)
    {e : Edge (Option V)} (he : ¬ ∀ z ∈ e, z.elim True (· ∈ U)) :
    cutCoupling K U ghost e = 0 := by
  refine ite_eq_right (fun h => he fun z hz => ?_)
  cases z with
  | none => exact trivial
  | some z => exact h (some z) hz

private theorem evenMoment_nonneg {g lam : ℝ} {k : ℕ} (hk : Even k) :
    0 ≤ singleMoment g lam k :=
  integral_nonneg fun s => hk.pow_nonneg s

private theorem realWeight_nonneg (g lam : ℝ) {K : Edge (Option V) → ℝ}
    (hK : ∀ e, 0 ≤ K e) (A : Moment V) (n : Current (Option V)) :
    0 ≤ realWeight g lam U K A n := by
  unfold realWeight
  split
  · rename_i h
    apply mul_nonneg
    · exact Finset.prod_nonneg fun e _ =>
        ite_nonneg (div_nonneg (pow_nonneg (hK e) _) (Nat.cast_nonneg _)) le_rfl
    · refine Finset.prod_nonneg fun x hx => evenMoment_nonneg (Nat.even_iff.mpr ?_)
      have hp := h x hx
      omega
  · exact le_rfl

private theorem currentWeight_ofReal (g lam : ℝ) (ghost : Bool) (K : Edge (Option V) → ℝ≥0)
    (A : Moment V) (n : Current (Option V)) :
    currentWeight g lam U ghost K A n =
      ENNReal.ofReal (realWeight g lam U (fun e => cutCoupling K U ghost e) A n) := by
  unfold currentWeight realWeight
  split
  · rename_i h
    unfold bondWeight Finsupp.prod
    have hb (e : Edge (Option V)) : 0 ≤ (if admissible U e then
        (cutCoupling K U ghost e : ℝ) ^ n e / (n e).factorial else 0) :=
      ite_nonneg (by positivity) le_rfl
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun e _ => hb e)]
    rw [ENNReal.ofReal_prod_of_nonneg (fun x hx => evenMoment_nonneg (Nat.even_iff.mpr (by
      have hp := h x hx
      omega)))]
    congr 1
    rw [ENNReal.ofReal_prod_of_nonneg (fun e _ => hb e)]
    refine Finset.prod_congr rfl fun e he => ?_
    by_cases hd : e.IsDiag
    · simp [hd, admissible]
    by_cases hb : ∀ z ∈ e, z.elim True (· ∈ U)
    · have ha : admissible U e := ⟨hd, hb⟩
      simp only [hd, ha, ite_true, ite_false]
      rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_pow (NNReal.coe_nonneg _)]
      simp
    · have hk := cutCoupling_eq_zero K hb (ghost := ghost)
      have hn := Finsupp.mem_support_iff.mp he
      simp [admissible, hd, hb, hk, zero_pow hn]
  · simp

private theorem mass_ofReal {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    currentMass g lam U ghost K A =
      ENNReal.ofReal (∑' n, realWeight g lam U (fun e => cutCoupling K U ghost e) A n) := by
  unfold currentMass
  simp_rw [currentWeight_ofReal]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n => realWeight_nonneg g lam
    (fun e => NNReal.coe_nonneg (cutCoupling K U ghost e)) A n)
    (hasSum_realWeight (U := U) hg lam (fun e => cutCoupling K U ghost e) A).summable).symm

private theorem currentMass_one_le {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) :
    1 ≤ currentMass g lam U ghost K 0 := by
  have h := ENNReal.le_tsum (f := currentWeight g lam U ghost K 0) 0
  have hprob := singleLaw_probability hg lam
  have hsrc : HasSources U (0 : Moment V) (0 : Current (Option V)) := by
    intro x _
    simp [degree]
  simpa [currentMass, currentWeight, hsrc, bondWeight, degree, singleMoment] using h

/-- The nonnegative branch of Proposition 3.1, with the empty current in its denominator. -/
theorem nonnegative_expansion {g : ℝ} (hg : 0 < g) (lam : ℝ) (ghost : Bool)
    (K : Edge (Option V) → ℝ≥0) (A : Moment V) :
    IsProbabilityMeasure (spinLaw g lam U ghost K) ∧
    Integrable (monomial U A) (spinLaw g lam U ghost K) ∧
    0 < currentMass g lam U ghost K 0 ∧ currentMass g lam U ghost K 0 < ⊤ ∧
    currentMass g lam U ghost K A < ⊤ ∧
    (∫ φ, monomial U A φ ∂spinLaw g lam U ghost K) =
      (currentMass g lam U ghost K A / currentMass g lam U ghost K 0).toReal := by
  rw [spinLaw_tilted hg]
  obtain ⟨hp, hi, hz, he⟩ := tilted_volume (U := U) g hg lam (fun e => cutCoupling K U ghost e) A
  refine ⟨hp, hi, zero_lt_one.trans_le (currentMass_one_le hg lam ghost K), ?_, ?_, ?_⟩
  · rw [mass_ofReal hg]
    exact ENNReal.ofReal_lt_top
  · rw [mass_ofReal hg]
    exact ENNReal.ofReal_lt_top
  · rw [he, mass_ofReal hg, mass_ofReal hg, ENNReal.toReal_div, ENNReal.toReal_ofReal hz.le,
      ENNReal.toReal_ofReal]
    exact tsum_nonneg fun n => realWeight_nonneg g lam (fun _ => NNReal.coe_nonneg _) A n

end Phi44.Proofs.GPPSExpand
