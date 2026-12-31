module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Phi44Eps.Proofs.Foundations.OrnsteinUhlenbeck.SpanLimit
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Square means of weighted sums and of time integrals

Three elementary bounds for the comparison of the diffusion with the recursion (paper `paper/phi44eps.tex`, lines 7755–7768): the Cauchy–Schwarz inequality, the inequality of Minkowski for
a finite weighted sum (`memLp_of_weighted`), and the same for a time integral of a process with continuous paths (`memLp_integral`), as a limit of Riemann sums.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace Phi44Eps.Proofs.FrozenDrift

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Cauchy–Schwarz inequality. -/
theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) : |∫ ω, f ω * g ω ∂P| ≤ √(∫ ω, f ω ^ 2 ∂P) * √(∫ ω, g ω ^ 2 ∂P) := by
  have hn {f : Ω → ℝ} (hf : MemLp f 2 P) : √(∫ ω, f ω ^ 2 ∂P) = ‖hf.toLp‖ := by
    rw [← Real.sqrt_sq (norm_nonneg hf.toLp), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae (hf.coeFn_toLp.mono fun ω h => ?_)
    simp only [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have h : ∫ ω, f ω * g ω ∂P = ⟪hf.toLp, hg.toLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h, hn hf, hn hg]
  exact abs_real_inner_le_norm _ _

/-- If `|Y| ≤ ∑ₓ w(x) |Z_x|` and `𝔼[Z_x²] ≤ K`, then `𝔼[Y²] ≤ (∑ w)² K`. -/
theorem memLp_of_weighted {X : Type*} [Fintype X] {Y : Ω → ℝ} {Z : X → Ω → ℝ} {w : X → ℝ} {K : ℝ} (hw : ∀ x, 0 ≤ w x) (hY : AEStronglyMeasurable Y P)
    (hZ : ∀ x, Integrable (fun ω => Z x ω ^ 2) P ∧ ∫ ω, Z x ω ^ 2 ∂P ≤ K) (h : ∀ᵐ ω ∂P, |Y ω| ≤ ∑ x, w x * |Z x ω|) : MemLp Y 2 P ∧ ∫ ω, Y ω ^ 2 ∂P ≤ (∑ x, w x) ^ 2 * K := by
  have h1 : ∀ᵐ ω ∂P, Y ω ^ 2 ≤ (∑ x, w x) * ∑ x, w x * Z x ω ^ 2 := by
    filter_upwards [h] with ω hω
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hω 2).trans (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => hw x) (fun x _ => mul_nonneg (hw x) (sq_nonneg _)) fun x _ => ?_)
    rw [mul_pow, sq_abs]
    exact (by ring : _ = _).le
  have hi : Integrable (fun ω => (∑ x, w x) * ∑ x, w x * Z x ω ^ 2) P := (integrable_finsetSum _ fun x _ => (hZ x).1.const_mul _).const_mul _
  have h2 : Integrable (fun ω => Y ω ^ 2) P := hi.mono' (hY.pow 2) (h1.mono fun ω hω => by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  refine ⟨(memLp_two_iff_integrable_sq hY).2 h2, (integral_mono_ae h2 hi h1).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum _ fun x _ => (hZ x).1.const_mul _, sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun x _ => hw x)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hZ x).2 (hw x)

/-- If `𝔼[G_s²] ≤ K` for `0 ≤ s ≤ σ` and the paths of `G` are continuous, then `𝔼[(∫₀^σ G_s ds)²] ≤ σ² K`. -/
theorem memLp_integral {G : ℝ → Ω → ℝ} {σ K : ℝ} (hσ : 0 ≤ σ) (hG : ∀ s ∈ Icc 0 σ, MemLp (G s) 2 P ∧ ∫ ω, G s ω ^ 2 ∂P ≤ K) (hc : ∀ᵐ ω ∂P, ContinuousOn (fun s => G s ω) (Icc 0 σ)) :
    MemLp (fun ω => ∫ s in (0 : ℝ)..σ, G s ω) 2 P ∧ ∫ ω, (∫ s in (0 : ℝ)..σ, G s ω) ^ 2 ∂P ≤ σ ^ 2 * K := by
  have hK : 0 ≤ K := (integral_nonneg fun _ => sq_nonneg _).trans (hG 0 ⟨le_rfl, hσ⟩).2
  let t (n i : ℕ) : ℝ := 0 + i * ((σ - 0) / (n + 1))
  have ht (n : ℕ) (i : Fin (n + 1)) : t n i ∈ Icc 0 σ := by
    have h1 : (0 : ℝ) < n + 1 := by positivity
    have h2 : (i : ℝ) ≤ n + 1 := by exact_mod_cast i.2.le
    refine ⟨by simp only [t, zero_add, sub_zero]; positivity, ?_⟩
    simp only [t, zero_add, sub_zero]
    rw [← mul_div_assoc, div_le_iff₀ h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 hσ
  let Z (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range (n + 1), (σ - 0) / (n + 1) * G (t n i) ω
  have hZ (n : ℕ) : MemLp (Z n) 2 P ∧ ∫ ω, Z n ω ^ 2 ∂P ≤ σ ^ 2 * K := by
    have e : Z n = fun ω => ∑ i : Fin (n + 1), (σ - 0) / (n + 1) * G (t n i) ω := by
      funext ω
      exact Finset.sum_range _
    have hw : ∑ _i : Fin (n + 1), (σ - 0) / ((n : ℝ) + 1) = σ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
      push_cast
      field_simp
    have hw0 : 0 ≤ (σ - 0) / ((n : ℝ) + 1) := by rw [sub_zero]; positivity
    have h := memLp_of_weighted (P := P) (Y := Z n) (Z := fun i : Fin (n + 1) => G (t n i)) (w := fun _ => (σ - 0) / (n + 1)) (K := K) (fun _ => hw0)
      (e ▸ (memLp_finsetSum _ fun i _ => (hG _ (ht n i)).1.const_mul _).aestronglyMeasurable) (fun i => ⟨(hG _ (ht n i)).1.integrable_sq, (hG _ (ht n i)).2⟩)
      (ae_of_all _ fun ω => by
        rw [e]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_nonneg hw0])
    rwa [hw] at h
  have hl : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (∫ s in (0 : ℝ)..σ, G s ω)) := hc.mono fun ω hω => OrnsteinUhlenbeck.tendsto_riemannSum hσ hω
  have hm : AEStronglyMeasurable (fun ω => ∫ s in (0 : ℝ)..σ, G s ω) P := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hZ n).1.aestronglyMeasurable) hl
  have hbound : ∫⁻ ω, ENNReal.ofReal ((∫ s in (0 : ℝ)..σ, G s ω) ^ 2) ∂P ≤ ENNReal.ofReal (σ ^ 2 * K) := by
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Z n ω ^ 2)) atTop ∂P := by
          refine lintegral_congr_ae (hl.mono fun ω hω => ?_)
          exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Z n ω ^ 2) ∂P) atTop := lintegral_liminf_le' fun n => ((hZ n).1.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (σ ^ 2 * K)) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hZ n).1.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hZ n).2
      _ = _ := liminf_const _
  have hi : Integrable (fun ω => (∫ s in (0 : ℝ)..σ, G s ω) ^ 2) P :=
    (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2) (ae_of_all _ fun _ => sq_nonneg _)).1 (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound

end Phi44Eps.Proofs.FrozenDrift
