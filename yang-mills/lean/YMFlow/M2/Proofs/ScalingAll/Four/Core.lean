module

public import YMFlow.M2.Proofs.ScalingAll.Four.Herm
import YMFlow.Lib.Graphs.Graphs03
import YMFlow.Lib.Misc.Misc01
import YMFlow.Lib.Misc.Misc09
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.SUChart.SUChart06
import YMFlow.Lib.SUChart.SUChart08

/-!
# The transverse part of the Fourier transform of `J1_f` (CORE)

If an absolutely summable real field is `u = A + ∇ψ` where `A` is the Fourier inversion of a Hermitian
symmetric, transverse, integrable `L`, then `Π(q) û(q) = L(q)` for almost every `q ∈ [-π,π]⁴`: the
coefficients of `û - L` are `∇ψ`, which the curl kills, and the kernel of the curl symbol at `h ≠ 0` is
the line of `h`. `gcoef`, `piK_apply`, `star_hvec_dot_piK`, `countable_hvec_zero` are copied from M1
`Lift/Hvec`, `Lift/Step`.
-/

public section

noncomputable section

open MeasureTheory Complex Matrix

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

/-- `Π v = v` for a transverse `v`. -/
theorem piK_mulVec_of_perp {k : Dir → ℝ} {v : Dir → ℂ} (hv : star (hvec k) ⬝ᵥ v = 0) :
    piK k *ᵥ v = v := by
  funext i
  rw [Lib.SUChart.piK_apply]
  simp [Lib.SUChart.gcoef, hv]

/-- `Π v = 0` if `h_a v_b = h_b v_a` for all `a, b` (the curl symbol kills `v`) and `h ≠ 0`. -/
theorem piK_mulVec_of_curl {k : Dir → ℝ} (hk : hvec k ≠ 0) {v : Dir → ℂ}
    (hv : ∀ a b, hvec k a * v b = hvec k b * v a) : piK k *ᵥ v = 0 := by
  have hs : (hsq k : ℂ) ≠ 0 := by exact_mod_cast Lib.SUChart.hsq_ne_of_hvec_ne hk
  funext i
  rw [Lib.SUChart.piK_apply]
  have : hvec k i * (star (hvec k) ⬝ᵥ v) = (star (hvec k) ⬝ᵥ hvec k) * v i := by
    unfold dotProduct
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.star_apply]
    linear_combination star (hvec k b) * hv i b
  unfold Lib.SUChart.gcoef
  rw [Lib.Misc.hsq_dot] at this
  simp only [Pi.zero_apply]
  rw [show hvec k i * ((hsq k : ℂ)⁻¹ * (star (hvec k) ⬝ᵥ v)) =
    (hsq k : ℂ)⁻¹ * (hvec k i * (star (hvec k) ⬝ᵥ v)) by ring, this]
  field_simp
  ring

theorem ae_hvec_ne' : ∀ᵐ k ∂μk, hvec k ≠ 0 := by
  have := ae_restrict_of_ae (s := kbox) (Lib.Graphs.ae_hvec_ne 1 one_ne_zero)
  simpa using this

/-- The coefficients of `û - L` are the gradient. -/
theorem coef_D {u A : Field ℤ ℝ} {ψ : Pt ℤ → ℝ} {L : (Dir → ℝ) → Dir → ℂ}
    (hu : Summable fun e => |u e|) (huA : u = A + grad ψ)
    (hLi : ∀ i, IntegrableOn (fun k => L k i) kbox)
    (hA : ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * L k e.2).re)
    (hLs : ∀ k, L (-k) = star (L k)) (x : Pt ℤ) (i : Dir) :
    ∫ k in kbox, ewave k x * (fourierField u k i - L k i) =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * ((ψ (x + unit i) - ψ x : ℝ) : ℂ) := by
  have hπ : (((2 * Real.pi) ^ 4 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (2 * Real.pi) ^ 4).ne'
  have hLw : IntegrableOn (fun k => ewave k x * L k i) kbox :=
    (hLi i).bdd_mul (continuous_ewave x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => (norm_ewave k x).le)
  have hFw : IntegrableOn (fun k => ewave k x * fourierField u k i) kbox :=
    (integrableOn_fourierField u hu i).bdd_mul (continuous_ewave x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => (norm_ewave k x).le)
  have e1 : ∫ k in kbox, ewave k x * (fourierField u k i - L k i) =
      (∫ k in kbox, ewave k x * fourierField u k i) - ∫ k in kbox, ewave k x * L k i := by
    rw [← integral_sub hFw hLw]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    ring
  have hAx := hA (x, i)
  rw [e1, l1_inv u hu x i, ← integral_wave_real hLs x i]
  have hux : u (x, i) = A (x, i) + (ψ (x + unit i) - ψ x) := by
    rw [huA]; rfl
  rw [hux, hAx]
  push_cast
  field_simp
  ring

/-- **CORE.** -/
theorem core_proj {u A : Field ℤ ℝ} {ψ : Pt ℤ → ℝ} {L : (Dir → ℝ) → Dir → ℂ}
    (hu : Summable fun e => |u e|) (huA : u = A + grad ψ)
    (hLi : ∀ i, IntegrableOn (fun k => L k i) kbox)
    (hA : ∀ e : Link ℤ, A e = ((2 * Real.pi) ^ 4)⁻¹ * (∫ k in kbox, ewave k e.1 * L k e.2).re)
    (hLs : ∀ k, L (-k) = star (L k))
    (hLp : ∀ k, hvec k ≠ 0 → star (hvec k) ⬝ᵥ L k = 0) :
    ∀ᵐ k ∂μk, piK k *ᵥ fourierField u k = L k := by
  set D : (Dir → ℝ) → Dir → ℂ := fun k => fourierField u k - L k with hD
  have hDi : ∀ i, IntegrableOn (fun k => D k i) kbox := fun i =>
    (integrableOn_fourierField u hu i).sub (hLi i)
  have hwD : ∀ (x : Pt ℤ) i, IntegrableOn (fun k => ewave k x * D k i) kbox := fun x i =>
    (hDi i).bdd_mul (continuous_ewave x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun k => (norm_ewave k x).le)
  have hcD : ∀ (x : Pt ℤ) i, ∫ k in kbox, ewave k x * D k i =
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * ((ψ (x + unit i) - ψ x : ℝ) : ℂ) := fun x i =>
    coef_D hu huA hLi hA hLs x i
  -- the curl of `D` vanishes almost everywhere
  have hcurl : ∀ a b, ∀ᵐ k ∂μk, hvec k a * D k b - hvec k b * D k a = 0 := by
    intro a b
    refine ae_zero_of_coeff ?_ fun x => ?_
    · refine IntegrableOn.sub ?_ ?_
      · exact (hDi b).bdd_mul ((continuous_apply a).comp Lib.Misc.continuous_hvec).aestronglyMeasurable
          (Filter.Eventually.of_forall fun k => Lib.Misc.norm_hvec_le k a)
      · exact (hDi a).bdd_mul ((continuous_apply b).comp Lib.Misc.continuous_hvec).aestronglyMeasurable
          (Filter.Eventually.of_forall fun k => Lib.Misc.norm_hvec_le k b)
    · have e : ∀ k, ewave k x * (hvec k a * D k b - hvec k b * D k a) =
          (ewave k (x + unit a) * D k b - ewave k x * D k b) -
            (ewave k (x + unit b) * D k a - ewave k x * D k a) := by
        intro k
        rw [Lib.Misc.hvec_eq, Lib.Misc.hvec_eq, ewave_add, ewave_add]
        ring
      simp_rw [e]
      have h1 : IntegrableOn (fun k => ewave k (x + unit a) * D k b - ewave k x * D k b) kbox :=
        (hwD _ b).sub (hwD x b)
      have h2 : IntegrableOn (fun k => ewave k (x + unit b) * D k a - ewave k x * D k a) kbox :=
        (hwD _ a).sub (hwD x a)
      rw [integral_sub h1 h2, integral_sub (hwD _ b) (hwD _ b), integral_sub (hwD _ a) (hwD _ a),
        hcD, hcD, hcD, hcD]
      rw [show x + unit a + unit b = x + unit b + unit a by abel]
      push_cast
      ring
  have hall : ∀ᵐ k ∂μk, ∀ a b, hvec k a * D k b - hvec k b * D k a = 0 := by
    simp only [ae_all_iff]
    exact hcurl
  filter_upwards [hall, ae_hvec_ne'] with k hk hk0
  have h1 : piK k *ᵥ D k = 0 :=
    piK_mulVec_of_curl hk0 fun a b => sub_eq_zero.1 (hk a b)
  have h2 : fourierField u k = D k + L k := by simp [hD]
  rw [h2, mulVec_add, h1, zero_add, piK_mulVec_of_perp (hLp k hk0)]

end YMFlow.M2.Proofs.ScalingAll
