module

public import SigmaModel.Proofs.Drift.TorusMatch.MovingTaylor
import all SigmaModel.Proofs.Drift.TorusMatch.MovingTaylor
public import SigmaModel.Proofs.Drift.TorusMatch.DiagonalUniqueness
public import SigmaModel.Proofs.Drift.TorusMatch.ParametricWick
import SigmaModel.Proofs.Step.WindowPolynomial.Polynomial
import SigmaModel.Proofs.Step.WindowTail.Restriction
import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval

/-!
# Finite sample frame comparison at the retained orders, L2231–L2236
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical Filter Asymptotics LowExpansionAux MeasureTheory
open scoped Topology

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

/-- On finite site sets every retained term is a Gram polynomial. -/
theorem finite_term_polynomial (I : FormalInput X Y) (y : Y) (j : ℕ) (hj : j ≤ 5) :
    ∃ p : MvPolynomial (Sym2 (Leg X Y)) ℝ, (p : Gram X Y) = I.term j y := by
  let S : Finset (Leg X Y) :=
    {Leg.pole} ∪ (Finset.univ.image Leg.out ∪ Finset.univ.image Leg.noise)
  have hS (a : Leg X Y) : a ∈ S := by cases a <;> simp [S]
  obtain ⟨p,hp⟩ := FormalWindowPolynomial.proof X Y I y j S hj
  refine ⟨p,hp.trans ?_⟩
  ext m
  rw [WindowTail.coeff_inWindow]
  simp only [hS,implies_true,ite_true]

noncomputable def scaledSample {d : ℕ} (I : FormalInput X Y)
    (φ : Leg X Y → Amb d) (y : Y) (g : ℝ) : ℝ :=
  (I.term 2 y).eval φ + g * (I.term 3 y).eval φ + g^2 * (I.term 4 y).eval φ

omit [Fintype X] [Fintype Y] in
private theorem samplePolynomial_eq {d : ℕ} (I : FormalInput X Y)
    {y : Y} (hI : ∀ j < 4, PowerSeries.coeff j (I.exponentAt y) = 0)
    (φ : ℝ → Leg X Y → Amb d) (g : ℝ) :
    samplePolynomial I φ y g = g^4 * scaledSample I (φ g) y g := by
  unfold samplePolynomial scaledSample FormalInput.term
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have hz : ∑ j ∈ Finset.range 4, g^j *
      (PowerSeries.coeff j (I.exponentAt y)).eval (φ g) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hI j (Finset.mem_range.mp hj)]
    simp [Gram.eval]
  rw [hz]
  ring

/-- Division of a higher-order bound by a nonzero monomial at a
punctured neighbourhood. -/
theorem bigO_cancel_pow {f : ℝ → ℝ} {k r : ℕ}
    (h : (fun g => g^k * f g) =O[𝓝 0] (fun g => g^(k+r))) :
    f =O[𝓝[≠] (0:ℝ)] (fun g => g^r) := by
  obtain ⟨C,hC⟩ := h.exists_nonneg
  refine IsBigO.of_bound C ?_
  filter_upwards [hC.2.bound.filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin (s := {0}ᶜ) (a := (0:ℝ))] with g hg hne
  have hn : g ≠ 0 := by simpa using hne
  have hp : 0 < ‖g^k‖ := norm_pos_iff.mpr (pow_ne_zero _ hn)
  change ‖g^k*f g‖ ≤ C*‖g^(k+r)‖ at hg
  rw [norm_mul,pow_add,norm_mul] at hg
  exact le_of_mul_le_mul_left (by convert hg using 1; ring) hp

/-- The difference of the scaled sample paths vanishes to order three,
with the same moving anchor for any origin in a connected pair. -/
theorem scaled_sample_remainder {d : ℕ} (I : FormalInput X Y)
    (hM : FormalInput.FieldMass I) (hO : OriginStencils I)
    (e : Amb d) (he : ‖e‖ = 1) (v : Y → Amb d)
    (hv : ∀ y, inner ℝ e (v y) = 0) (Z : X → Amb d) (o y : Y)
    (hI : ∀ j < 4, PowerSeries.coeff j (I.exponentAt y) = 0) :
    (fun g => scaledSample I (legValue e v Z) y g -
      scaledSample I (movingLegs e v Z o g) y g) =O[𝓝[≠] (0:ℝ)] (fun g => g^3) := by
  have h := moving_sample_remainder I hM hO e he v hv Z o y
  apply bigO_cancel_pow (k := 4)
  refine h.congr_left fun g => ?_
  rw [samplePolynomial_eq I hI,samplePolynomial_eq I hI]
  ring

end SigmaModel.DriftTorusMatch
