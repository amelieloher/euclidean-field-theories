module

public import Phi44.Defs.S8a.Growth
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Phi44.Proofs.S8b.Zstep.FieldDerivative
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Integrating field derivatives of the interpolation remainder (paper lines 2225–2227) -/

open Filter MeasureTheory
open scoped Topology

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem zstep_entry_site_derivative {j : ℕ} {F : TorusField N → ℝ}
    (hF : ContDiff ℝ (j + 1 : ℕ) F) (φ : TorusField N) (y : TorusSite N)
    (xs : Fin j → TorusSite N) (s : ℝ) :
    HasDerivAt (fun u : ℝ => derivEntry j F (φ + u • Pi.single y 1) xs)
      (derivEntry (j + 1) F (φ + s • Pi.single y 1) (Fin.cons y xs)) s := by
  classical
  simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using
    zstep_hasDerivAt_field_entry hF φ (Pi.single y 1) xs s

private theorem zstep_derivative_aestronglyMeasurable {F : ℝ → Ω → ℝ} {D : Ω → ℝ}
    (hm : ∀ s, AEStronglyMeasurable (F s) μ)
    (hd : ∀ ω, HasDerivAt (fun s => F s ω) (D ω) 0) : AEStronglyMeasurable D μ := by
  let t (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have ht : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun j => ?_⟩
    · exact tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    · change 0 < t j
      dsimp [t]
      positivity
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun j ω => (t j)⁻¹ * (F (t j) ω - F 0 ω))
  · exact fun j => ((hm (t j)).sub (hm 0)).const_mul _
  · refine ae_of_all _ fun ω => ?_
    simpa only [Function.comp_def, zero_add, smul_eq_mul] using (hd ω).tendsto_slope_zero_right.comp ht

/-- Under a common field-jet bound and a finite parameter measure, the field
derivatives of the integral are the integrals of the field derivatives.
Measurability of each derivative follows from the one-dimensional difference
quotients. -/
public theorem zstep_integral_jets [IsFiniteMeasure μ] {k : ℕ} {r : ℝ}
    {F : Ω → TorusField N → ℝ} {G : TorusField N → ℝ} (C : ℕ → ℝ)
    (hF : ∀ ω, ContDiff ℝ k (F ω)) (hG : ContDiff ℝ k G)
    (hI : ∀ φ, Integrable (fun ω => F ω φ) μ)
    (heq : ∀ φ, G φ = ∫ ω, F ω φ ∂μ)
    (hB : ∀ j, 1 ≤ j → j ≤ k → ∀ ω, DerivBound r j (F ω) (C j)) :
    ∀ j ≤ k, ∀ φ (xs : Fin j → TorusSite N),
      Integrable (fun ω => derivEntry j (F ω) φ xs) μ ∧
        derivEntry j G φ xs = ∫ ω, derivEntry j (F ω) φ xs ∂μ := by
  intro j hj
  induction j with
  | zero =>
    intro φ xs
    simpa only [derivEntry, iteratedFDeriv_zero_apply] using And.intro (hI φ) (heq φ)
  | succ j ih =>
    intro φ xs
    let y := xs 0
    let ys := Fin.tail xs
    let v : TorusField N := Pi.single y 1
    let A (s : ℝ) (ω : Ω) := derivEntry j (F ω) (φ + s • v) ys
    let A' (s : ℝ) (ω : Ω) := derivEntry (j + 1) (F ω) (φ + s • v) xs
    have hX : Fin.cons y ys = xs := Fin.cons_self_tail xs
    have hh (ω : Ω) (s : ℝ) : HasDerivAt (fun u => A u ω) (A' s ω) s := by
      have hh := zstep_entry_site_derivative ((hF ω).of_le (by exact_mod_cast hj)) φ y ys s
      simpa only [A, A', v, hX] using hh
    have hi (s : ℝ) := (ih (Nat.le_of_succ_le hj) (φ + s • v) ys).1
    have hm : AEStronglyMeasurable (A' 0) μ :=
      zstep_derivative_aestronglyMeasurable (fun s => (hi s).1) (fun ω => hh ω 0)
    have hC : Continuous (fun s : ℝ => C (j + 1) * envGrowth r 1 xs (φ + s • v)) := by
      unfold envGrowth
      fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc.bddAbove_image hC.continuousOn
      (K := Set.Icc (-1 : ℝ) 1))
    have hbound (ω : Ω) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : ‖A' s ω‖ ≤ M := by
      rw [Real.norm_eq_abs]
      exact (hB (j + 1) (by omega) hj ω _ _).trans (hM ⟨s, hs, rfl⟩)
    obtain ⟨hInt, hDer⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      (Eventually.of_forall fun s => (hi s).1) (hi 0) hm
      (ae_of_all _ hbound) (integrable_const M) (ae_of_all _ fun ω s _ => hh ω s)
    have hG' := zstep_entry_site_derivative (j := j) (hG.of_le (by exact_mod_cast hj)) φ y ys 0
    have hparam : (fun s => derivEntry j G (φ + s • v) ys) =
        (fun s => ∫ ω, A s ω ∂μ) :=
      funext fun s => (ih (Nat.le_of_succ_le hj) (φ + s • v) ys).2
    have hG'' : HasDerivAt (fun s : ℝ => derivEntry j G (φ + s • v) ys)
        (derivEntry (j + 1) G φ xs) 0 := by
      simpa only [v, hX, zero_smul, add_zero] using hG'
    rw [hparam] at hG''
    have he := hG''.unique hDer
    exact ⟨by simpa only [A', zero_smul, add_zero] using hInt,
      by simpa only [A', zero_smul, add_zero] using he⟩

/-- A common jet envelope survives integration with a factor equal to the
mass of the parameter measure. -/
public theorem zstep_integral_jetBound [IsFiniteMeasure μ] {k : ℕ} {r : ℝ}
    {F : Ω → TorusField N → ℝ} {G : TorusField N → ℝ} (C : ℕ → ℝ)
    (hF : ∀ ω, ContDiff ℝ k (F ω)) (hG : ContDiff ℝ k G)
    (hI : ∀ φ, Integrable (fun ω => F ω φ) μ)
    (heq : ∀ φ, G φ = ∫ ω, F ω φ ∂μ)
    (hB : ∀ j, 1 ≤ j → j ≤ k → ∀ ω, DerivBound r j (F ω) (C j))
    (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ k) :
    DerivBound r j G (μ.real Set.univ * C j) := by
  intro φ xs
  obtain ⟨hi, h⟩ := zstep_integral_jets C hF hG hI heq hB j hj φ xs
  rw [h]
  refine abs_integral_le_integral_abs.trans ((integral_mono hi.abs (integrable_const _)
    (fun ω => hB j hj₀ hj ω φ xs)).trans ?_)
  rw [integral_const, smul_eq_mul, mul_assoc]

end Phi44.Proofs
