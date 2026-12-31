module

public import Phi44Eps.Defs.S20.Trial
import Phi44Eps.Proofs.S20.Identity.Back
import Phi44Eps.Proofs.S20.Identity.Decomp
import Phi44Eps.Proofs.S20.Identity.Given
import Phi44Eps.Proofs.S20.Identity.Mean
import Phi44Eps.Proofs.S20.Identity.Next
import Phi44Eps.Proofs.S20.Identity.PsiBar
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The term `ℛ` is orthogonal to the functions of `h_0`

Paper `paper/phi44eps.tex`, line 8736: "Since `ψ - ψ̄` has mean zero given `h_0`, we have `E[⟨v,ℛ⟩] = 0` for every function `v` that depends only on `h_0`." Every summand is a product of `(ψ - ψ̄)(x)` with a function of `h_0`; the factors
`v_y(h_0)` and `(ψ - ψ̄)(x) ∂_y w̄(x)` are square integrable (`integral_termR`).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

variable {B : LowerBlock} (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {φ : Ω → B.Fld} {H : ℝ → Ω → B.Fld}
  (hch : B.IsChain φ H P)
include hε hε1 hg hr hch

/-- `(ψ - ψ̄)(x) ∂_y w̄(x)` is square integrable. -/
private theorem memLp_factor {F : B.Fld → ℝ} (hF : IsTrialFunction F) (x y : TorusSite B.N) :
    MemLp (fun ω => (B.psi (B.path H ω) x - B.psiBar (H (B.len 0) ω) x) * B.grad 0 (fun k => B.wbar F k x) (H (B.len 0) ω) y) 2 P := by
  obtain ⟨L, V, hd⟩ := exists_pathData hε hε1 hg hr hch
  have hl := last_nonneg (B := B) hε
  obtain ⟨C, m, h1⟩ := (isTame_psi hε hε1 hr x).polyLip
  obtain ⟨D, n, h2⟩ := polyLip_comp (polyLipschitz_psiBar hε hε1 hg hr x) (evalAt B 0)
  have h3 := polyLip_sub h1 h2
  obtain ⟨A, p, h4⟩ := (isTame_wbar hε hε1 hr hF x).comp_clm (evalAt B 0)
  have hA := h4.nonneg
  obtain ⟨A', p', h5⟩ := isTame_wbar hε hε1 hr hF x
  set c := cutColumn B.N B.ε (B.len 0) y
  have hgc : Continuous fun k : B.Fld => B.grad 0 (fun k => B.wbar F k x) k y := by
    simp only [grad_eq h5.diff]
    exact h5.continuous_fderiv.clm_apply (continuous_const (y := c))
  have hA' := h5.nonneg
  let Ψ : C(unitInterval, TorusSite B.N → ℝ) → ℝ := fun q => (B.psi (fun t => evalAt B t q) x - B.psiBar (evalAt B 0 q) x) * B.grad 0 (fun k => B.wbar F k x) (evalAt B 0 q) y
  have hΨ : Continuous Ψ := h3.locallyLipschitz.continuous.mul (hgc.comp (evalAt B 0).continuous)
  have hb1 (q : C(unitInterval, TorusSite B.N → ℝ)) : |B.grad 0 (fun k => B.wbar F k x) (evalAt B 0 q) y| ≤ A' * ‖c‖ * (1 + ‖q‖) ^ p' := by
    rw [grad_eq h5.diff]
    refine ((fderiv ℝ (fun k => B.wbar F k x) (evalAt B 0 q)).le_opNorm c).trans ?_
    calc _ ≤ A' * (1 + ‖evalAt B 0 q‖) ^ p' * ‖c‖ := mul_le_mul_of_nonneg_right (h5.deriv_growth _) (norm_nonneg _)
      _ ≤ A' * (1 + ‖q‖) ^ p' * ‖c‖ := by
        gcongr
        exact q.norm_coe_le_norm _
      _ = _ := by ring
  set E := |B.psi (fun t => evalAt B t (0 : C(unitInterval, TorusSite B.N → ℝ))) x - B.psiBar (evalAt B 0 0) x| + (C + D)
  have hE : 0 ≤ E := add_nonneg (abs_nonneg _) h3.1
  have hi : Integrable (fun ω => Ψ (L (H (B.len B.last) ω) + V ω) ^ 2) P := by
    refine hd.integrable (Ψ := fun q => Ψ q ^ 2) (hΨ.pow 2).measurable (C := (E * (A' * ‖c‖)) ^ 2) (m := (m + n + 1 + p') * 2) fun q => ?_
    rw [abs_pow, pow_mul, ← mul_pow, abs_mul]
    refine pow_le_pow_left₀ (by positivity) ((mul_le_mul (h3.growth q) (hb1 q) (abs_nonneg _) (by positivity)).trans_eq ?_) 2
    rw [pow_add _ (m + n + 1)]
    ring
  refine MemLp.ae_eq ?_ ((memLp_two_iff_integrable_sq (hΨ.measurable.comp hd.measurable_sum).aestronglyMeasurable).2 hi)
  filter_upwards [hd.path] with ω hω
  have h6 : evalAt B 0 (L (H (B.len B.last) ω) + V ω) = H (B.len 0) ω := hω 0 ⟨by norm_num, hl⟩
  simp only [Ψ, Function.comp_apply, h6, psi_congr hε fun t ht => hω t ⟨by linarith [ht.1], ht.2⟩]

/-- `E[⟨v,ℛ⟩] = 0` for every square integrable function `v` of `h_0`. -/
theorem integral_termR {F : B.Fld → ℝ} (hF : IsTrialFunction F) {v : B.Fld → B.Fld} (hv : ∀ y, MemLp (fun k => v k y) 2 (B.obsLaw 0)) :
    Integrable (fun ω => v (B.path H ω 0) ⬝ᵥ B.termR F (B.path H ω)) P ∧ ∫ ω, v (B.path H ω 0) ⬝ᵥ B.termR F (B.path H ω) ∂P = 0 := by
  have hP := hch.isProbabilityMeasure
  have hm : Measurable (H (B.len 0)) := hch.measurable_obs _ ⟨B.len_pos hr 0, le_top⟩
  let X : TorusSite B.N → Ω → ℝ := fun x ω => B.psi (B.path H ω) x - B.psiBar (H (B.len 0) ω) x
  let A : TorusSite B.N → TorusSite B.N → Ω → ℝ := fun x y ω => v (H (B.len 0) ω) y * B.grad 0 (fun k => B.wbar F k x) (H (B.len 0) ω) y
  have hvL (y : TorusSite B.N) : MemLp (fun ω => v (H (B.len 0) ω) y) 2 P := by
    have h := hv y
    rw [← map_obs hε hε1 hg hr hch] at h
    exact h.comp_of_map hm.aemeasurable
  have hXA (x y : TorusSite B.N) : Integrable (X x * A x y) P := by
    refine ((hvL y).integrable_mul (memLp_factor hε hε1 hg hr hch hF x y)).congr (.of_forall fun ω => ?_)
    simp only [Pi.mul_apply, X, A]
    ring
  have hψ (x : TorusSite B.N) := condExp_psi hε hε1 hg hr hch x
  have hbar (x : TorusSite B.N) : Integrable (fun ω => B.psiBar (H (B.len 0) ω) x) P := by
    obtain ⟨_, _, -, hc, hb, -⟩ := exists_growth (polyLipschitz_psiBar hε hε1 hg hr x)
    exact integrable_obs hε hε1 hg hr hch 0 hc.measurable hb
  have hbarm (x : TorusSite B.N) : StronglyMeasurable[MeasurableSpace.comap (H (B.len 0)) inferInstance] fun ω => B.psiBar (H (B.len 0) ω) x := by
    obtain ⟨_, _, -, hc, -⟩ := exists_growth (polyLipschitz_psiBar hε hε1 hg hr x)
    exact (hc.measurable.comp (comap_measurable (H (B.len 0)))).stronglyMeasurable
  have hX0 (x : TorusSite B.N) : P[X x | MeasurableSpace.comap (H (B.len 0)) inferInstance] =ᵐ[P] 0 := by
    refine (condExp_sub (hψ x).1 (hbar x) _).trans ?_
    filter_upwards [(hψ x).2] with ω hω
    rw [Pi.sub_apply, hω, condExp_of_stronglyMeasurable hm.comap_le (hbarm x) (hbar x), sub_self]
    rfl
  have hAm (x y : TorusSite B.N) : AEStronglyMeasurable[MeasurableSpace.comap (H (B.len 0)) inferInstance] (A x y) P := by
    have h := hv y
    rw [← map_obs hε hε1 hg hr hch] at h
    have h := h.aestronglyMeasurable
    have hgm : Measurable fun k : B.Fld => B.grad 0 (fun k => B.wbar F k x) k y := measurable_lineDeriv (isTame_wbar hε hε1 hr hF x).continuous
    refine ⟨fun ω => h.mk _ (H (B.len 0) ω) * B.grad 0 (fun k => B.wbar F k x) (H (B.len 0) ω) y,
      ((h.stronglyMeasurable_mk.measurable.mul hgm).comp (comap_measurable (H (B.len 0)))).stronglyMeasurable, ?_⟩
    filter_upwards [ae_of_ae_map hm.aemeasurable h.ae_eq_mk] with ω hω
    simp only [A]
    rw [← hω]
  have hz (x y : TorusSite B.N) : ∫ ω, (X x * A x y) ω ∂P = 0 := by
    rw [← integral_condExp hm.comap_le]
    have hXi : Integrable (X x) P := (hψ x).1.sub (hbar x)
    refine (integral_congr_ae ((condExp_mul_of_aestronglyMeasurable_right (hAm x y) (hXA x y) hXi).trans ?_)).trans (integral_zero Ω ℝ)
    filter_upwards [hX0 x] with ω hω
    rw [Pi.mul_apply, hω, Pi.zero_apply, zero_mul]
  have he : (fun ω => v (B.path H ω 0) ⬝ᵥ B.termR F (B.path H ω)) = fun ω => ∑ y, ∑ x, (X x * A x y) ω := by
    funext ω
    simp only [dotProduct, LowerBlock.termR, Finset.mul_sum, Pi.mul_apply, X, A]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [LowerBlock.path]
    ring
  rw [he]
  refine ⟨integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ => hXA x y, ?_⟩
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun x _ => hXA x y]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [integral_finsetSum _ fun x _ => hXA x y]
  exact Finset.sum_eq_zero fun x _ => hz x y

end Phi44Eps.Proofs.LowerIdentity
