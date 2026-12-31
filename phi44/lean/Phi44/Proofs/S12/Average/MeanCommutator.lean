module

public import Phi44.Proofs.S12.Average.Commutator
public import Phi44.Defs.S12.WeakCalculus
public import Phi44.Proofs.S1314.Cubic.EnergyNorms
public import Phi44.Proofs.S12.Average.MixedNorm
import Phi44.Proofs.S1314.TwoGrad.ScalarNorm

/-!
# The norm of the averaged commutator

In Step 6 (paper lines 4282 and 4288), the conditional error can be
estimated by applying Schur's test to the scalar entry norms.
-/

open Filter MeasureTheory Matrix
open scoped ENNReal Matrix

namespace Phi44.Proofs.Average

/-- Scalar norm conversion for a square-integrable entry. -/
public theorem cubic_norm_eq_eLpNorm {I : Type} {μ : Measure (I → ℝ)}
    {f : (I → ℝ) → ℂ} (hf : MemLp f 2 μ) : cubicNorm μ f = (eLpNorm f 2 μ).toReal := by
  rw [cubic_norm_of_memLp hf, Lp.norm_toLp]

private theorem mean_commutator_entry {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype U] (ν : Measure Y) (P : Y → Measure X) (hP : Measurable P) (hprob : ∀ s, IsProbabilityMeasure (P s))
    (hdom : ∀ s, ∃ k : ℝ≥0∞, k < ∞ ∧ P s ≤ k • ν.bind P)
    (F : X → U → ℂ) (hFm : ∀ u, Measurable (fun z => F z u))
    (hF : ∀ u, MemLp (fun z => F z u) 2 (ν.bind P)) (D : Y → X → U → ℝ)
    (hDm : ∀ s u, Measurable (fun z => D s z u))
    (K : U → ℝ) (hK : ∀ u, 0 ≤ K u) (hD : ∀ s z u, |D s z u| ≤ K u)
    (E : Y → ℂ) (hE : AEStronglyMeasurable E ν) (he : ∀ s, E s = ∫ z, ∑ u, (D s z u : ℂ) * F z u ∂P s) :
    eLpNorm E 2 ν ≤ ∑ u, ENNReal.ofReal (K u) * eLpNorm (fun z => F z u) 2 (ν.bind P) := by
  apply one_link_marginal_le ν P hP F hFm E hE (fun u => ENNReal.ofReal (K u))
  refine ae_of_all _ fun s => ?_
  let : IsProbabilityMeasure (P s) := hprob s
  obtain ⟨k, hk, hs⟩ := hdom s
  have hm (u : U) : MemLp (fun z => D s z u) 2 (P s) :=
    (memLp_const (K u)).mono ((hDm s u).aestronglyMeasurable) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs, Real.norm_of_nonneg (hK u)] using hD s z u)
  have hlp (u : U) : eLpNorm (fun z => D s z u) 2 (P s) ≤ ENNReal.ofReal (K u) := by
    have hh := eLpNorm_le_of_ae_bound (p := 2) (hm u).aestronglyMeasurable
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hD s z u)
    simpa only [measure_univ, ENNReal.one_rpow, one_mul] using hh
  rw [he s]
  exact one_link_entry_le (P s) (D s) F _ hm
    (fun u => (hF u).of_measure_le_smul hk.ne hs) hlp

/-- A signed commutator estimate with averaging included. -/
public theorem mean_commutator_le (hS : SchurTest.Stmt)
    {X Y U V : Type} [Fintype U] [Fintype V] (ν : Measure (Y → ℝ))
    (P : (Y → ℝ) → Measure (X → ℝ)) (hP : Measurable P) (hprob : ∀ s, IsProbabilityMeasure (P s))
    (hdom : ∀ s, ∃ k : ℝ≥0∞, k < ∞ ∧ P s ≤ k • ν.bind P)
    (F : (X → ℝ) → U → ℂ) (hFm : ∀ u, Measurable (fun z => F z u))
    (hF : ∀ u, MemLp (fun z => F z u) 2 (ν.bind P)) (D : (Y → ℝ) → (X → ℝ) → Matrix V U ℝ)
    (hDm : ∀ s v u, Measurable (fun z => D s z v u))
    (K : Matrix V U ℝ) (hK : ∀ v u, 0 ≤ K v u) {B a b : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ v, ∑ u, |K v u| ≤ B) (hcol : ∀ u, ∑ v, |K v u| ≤ B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u)
    (hD : ∀ s z v u, |D s z v u| ≤ K v u * (a * w u + b))
    (E : (Y → ℝ) → V → ℂ) (hE : ∀ v, MemLp (fun s => E s v) 2 ν)
    (he : ∀ s v, E s v = ∫ z, ∑ u, (D s z v u : ℂ) * F z u ∂P s) :
    cubicFieldNorm ν E ≤ B * (a * cubicFieldNorm (ν.bind P) (fun z u => (w u : ℂ) * F z u) +
      b * cubicFieldNorm (ν.bind P) F) := by
  let μ := ν.bind P
  let F' (z : X → ℝ) (u : U) := (w u : ℂ) * F z u
  let Z (z : X → ℝ) (u : U) := ((a * w u + b : ℝ) : ℂ) * F z u
  let f u := cubicNorm μ (fun z => Z z u)
  have hZ u : MemLp (fun z => Z z u) 2 μ := (hF u).const_mul _
  have hF' u : MemLp (fun z => F' z u) 2 μ := (hF u).const_mul _
  have hf u : 0 ≤ f u := Real.sqrt_nonneg _
  have h₀ (v : V) :
      cubicNorm ν (fun s => E s v) ≤ (K *ᵥ f) v := by
    let A u := K v u * (a * w u + b)
    have hA u : 0 ≤ A u := mul_nonneg (hK v u) (add_nonneg (mul_nonneg ha (hw u)) hb)
    have hm := mean_commutator_entry ν P hP hprob hdom F hFm hF (fun s z u => D s z v u)
      (fun s u => hDm s v u) A hA (fun s z u => hD s z v u) (fun s => E s v)
      (hE v).aestronglyMeasurable (fun s => he s v)
    have hh := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun u _ =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF u).eLpNorm_ne_top) hm
    rw [← cubic_norm_eq_eLpNorm (hE v), ENNReal.toReal_sum] at hh
    · simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hA _), ← cubic_norm_eq_eLpNorm (hF _)] at hh
      refine hh.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
      have hz := cubic_norm_smul (hF u) ((a * w u + b : ℝ) : ℂ)
      change f u = _ at hz
      rw [Complex.norm_real, Real.norm_of_nonneg (add_nonneg (mul_nonneg ha (hw u)) hb)] at hz
      rw [hz]
      simp only [A, mul_assoc]
    · exact fun u _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hF u).eLpNorm_ne_top
  have hbound : cubicFieldNorm ν E ≤ B * cubicFieldNorm μ Z := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hB (Real.sqrt_nonneg _))).mp
    change cubicFieldNorm ν E ^ 2 ≤ (B * cubicFieldNorm μ Z) ^ 2
    rw [cubic_fieldNorm_sq_sum hE, mul_pow, cubic_fieldNorm_sq_sum hZ, pow_two B]
    exact (Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (Real.sqrt_nonneg _) (h₀ v) 2).trans
      (schur_output_sq_le hS K B B hB hB hrow hcol f)
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hB)
  have heq : Z = a • F' + b • F := by
    funext z u
    change ((a * w u + b : ℝ) : ℂ) * F z u = a • ((w u : ℂ) * F z u) + b • F z u
    rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
    ring
  rw [heq]
  refine (cubic_fieldNorm_add (fun u => (hF' u).const_smul a) (fun u => (hF u).const_smul b)).trans_eq ?_
  change cubicFieldNorm μ (a • F') + cubicFieldNorm μ (b • F) = _
  rw [cubic_fieldNorm_mul_real hF' ha, cubic_fieldNorm_mul_real hF hb]

end Phi44.Proofs.Average
