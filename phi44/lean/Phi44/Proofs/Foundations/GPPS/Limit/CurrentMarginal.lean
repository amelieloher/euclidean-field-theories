module

public import Phi44.Proofs.Foundations.GPPS.Limit.FiniteLaw
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Phi44.Proofs.Foundations.GPPS.Limit.FirstMoment

/-! # The finite mixed law on tests of the two bare currents -/

open MeasureTheory
open scoped ENNReal

namespace Phi44.Proofs.GPPSLimit

open Phi44.GPPS

/-- Integrating a test of the two current coordinates sums out the independent
tanglings in Definition 5.6. -/
public theorem mixed_law_lintegral_currents {g lam : ℝ} {ρ : TanglingFamily}
    (hρ : IsTanglingLimit g lam ρ) (r : ℕ)
    (f : ((Edge (Option Site) → ℕ) × (Edge (Option Site) → ℕ)) → ℝ≥0∞)
    (hf : Measurable f) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (∫⁻ q, f q.1 ∂mixedLaw g lam ρ r) =
      (currentMass g lam U true K 0 * currentMass g lam U false K 0)⁻¹ *
        ∑' n : Current (Option Site), ∑' m : Current (Option Site),
          currentWeight g lam U true K 0 n * currentWeight g lam U false K 0 m * f (n, m) := by
  intro U K
  unfold mixedLaw
  simp only [lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  congr 1
  apply tsum_congr fun n => tsum_congr fun m => ?_
  have hq : Measurable (fun q : TangledPair Site => f q.1) := hf.comp measurable_fst
  simp only [lintegral_dirac' _ hq]
  let wp := currentWeight g lam U true K 0 n
  let wf := currentWeight g lam U false K 0 m
  change (∑' τ : LocalTanglings U n m 0 0, wp * wf * tanglingWeight ρ U n m 0 0 τ * f (n, m)) =
    wp * wf * f (n, m)
  by_cases hn : wp = 0
  · simp [hn]
  by_cases hm : wf = 0
  · simp [hm]
  simp_rw [mul_right_comm (wp * wf) _ (f (n, m))]
  rw [ENNReal.tsum_mul_left, sum_tanglingWeight hρ hn hm, mul_one]

/-- The selected colour's bond multiplicity in a labelled pair. -/
@[expose] public def edgeCount (q : TangledPair Site) (c : Bool) (e : Edge (Option Site)) : ℕ :=
  (if c then q.1.2 else q.1.1) e

public theorem measurable_edgeCount (c : Bool) (e : Edge (Option Site)) :
    Measurable fun q => edgeCount q c e := by
  cases c
  · exact (measurable_pi_apply e).comp (measurable_fst.comp measurable_fst)
  · exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)

/-- GPPS Lemma 5.3 for one bond of the finite mixed law. The local
tangling law integrates to one and the other current cancels. -/
public theorem mixed_law_edge_moment (he : GPPSCurrentExpansion.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (r : ℕ) (c : Bool) (e : Edge (Option Site)) (hed : ¬ e.IsDiag) :
    let U := box r
    let K := latticeCoupling U (plusBoundary r)
    (∫⁻ q, (edgeCount q c e : ℝ≥0∞) ∂mixedLaw g lam ρ r) =
      (cutCoupling K U (!c) e : ℝ≥0∞) *
        (currentMass g lam U (!c) K (fun x => degree (Finsupp.single e 1) (some x)) /
          currentMass g lam U (!c) K 0) := by
  intro U K
  let f (z : (Edge (Option Site) → ℕ) × (Edge (Option Site) → ℕ)) : ℝ≥0∞ :=
    ((if c then z.2 else z.1) e : ℕ)
  have hf : Measurable f := by
    cases c
    · exact (measurable_of_countable (f := fun k : ℕ => (k : ℝ≥0∞))).comp ((measurable_pi_apply e).comp measurable_fst)
    · exact (measurable_of_countable (f := fun k : ℕ => (k : ℝ≥0∞))).comp ((measurable_pi_apply e).comp measurable_snd)
  change (∫⁻ q, f q.1 ∂mixedLaw g lam ρ r) = _
  rw [mixed_law_lintegral_currents hρ r f hf]
  obtain ⟨hp0, hpT, hf0, hfT, _⟩ := mixed_law_is_probability he hg lam hρ r
  let p := currentMass g lam U true K 0
  let b := currentMass g lam U false K 0
  let wp := currentWeight g lam U true K 0
  let wf := currentWeight g lam U false K 0
  have hp : p * p⁻¹ = 1 := ENNReal.mul_inv_cancel hp0.ne' hpT.ne
  have hb : b * b⁻¹ = 1 := ENNReal.mul_inv_cancel hf0.ne' hfT.ne
  cases c
  · let J := (cutCoupling K U true e : ℝ≥0∞)
    let M := currentMass g lam U true K (fun x => degree (Finsupp.single e 1) (some x))
    have ht : (∑' (n : Current (Option Site)) (m : Current (Option Site)),
        wp n * wf m * (n e : ℝ≥0∞)) = (J * M) * b := by
      simp_rw [mul_right_comm (wp _) _ (_ : ℝ≥0∞), ENNReal.tsum_mul_left]
      change (∑' n, (wp n * (n e : ℝ≥0∞)) * b) = _
      rw [ENNReal.tsum_mul_right]
      simp_rw [mul_comm (wp _) (_ : ℝ≥0∞)]
      exact congrArg (· * b) (edge_current_first_moment g lam U true K e hed)
    change (p * b)⁻¹ * (∑' n, ∑' m, wp n * wf m * (n e : ℝ≥0∞)) = J * (M / p)
    rw [ht, ENNReal.mul_inv (Or.inl hp0.ne') (Or.inr hf0.ne'), div_eq_mul_inv]
    change (p⁻¹ * b⁻¹) * (J * M * b) = J * (M * p⁻¹)
    calc
      _ = J * (M * p⁻¹) * (b * b⁻¹) := by ac_rfl
      _ = _ := by rw [hb, mul_one]
  · let J := (cutCoupling K U false e : ℝ≥0∞)
    let M := currentMass g lam U false K (fun x => degree (Finsupp.single e 1) (some x))
    have ht : (∑' (n : Current (Option Site)) (m : Current (Option Site)),
        wp n * wf m * (m e : ℝ≥0∞)) = p * (J * M) := by
      simp_rw [mul_assoc (wp _), ENNReal.tsum_mul_left]
      change (∑' n, wp n * ∑' m, wf m * (m e : ℝ≥0∞)) = _
      rw [ENNReal.tsum_mul_right]
      simp_rw [mul_comm (wf _) (_ : ℝ≥0∞)]
      exact congrArg (p * ·) (edge_current_first_moment g lam U false K e hed)
    change (p * b)⁻¹ * (∑' n, ∑' m, wp n * wf m * (m e : ℝ≥0∞)) = J * (M / b)
    rw [ht, ENNReal.mul_inv (Or.inl hp0.ne') (Or.inr hf0.ne'), div_eq_mul_inv]
    change (p⁻¹ * b⁻¹) * (p * (J * M)) = J * (M * b⁻¹)
    calc
      _ = J * (M * b⁻¹) * (p * p⁻¹) := by ac_rfl
      _ = _ := by rw [hp, mul_one]

end Phi44.Proofs.GPPSLimit
