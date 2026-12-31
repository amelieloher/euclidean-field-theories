module

public import Phi44Eps.Defs.P1b.HeatBath
public import Phi44Eps.Proofs.Foundations.HeatBath.Law
import Phi44Eps.Proofs.Foundations.HeatBath.CondExp
import Phi44Eps.Proofs.Foundations.HeatBath.Matrix
import Phi44Eps.Proofs.Foundations.HeatBathForm.Abstract
import Phi44Eps.Proofs.Foundations.HeatBathForm.Energy
import Phi44Eps.Proofs.Foundations.HeatBathForm.Resolvent
import Phi44Eps.Proofs.Foundations.HeatBathForm.Spectrum

/-!
# The response of the heat-bath dynamics as an integral of the kernels `I_t`

Paper `paper/phi44eps.tex`, lines 9383–9396. With `I_t(x,y) = 𝔼[φ(x)(1 - P_t)φ(y)]` (`delay`) the response of `⟨v,φ⟩` is `∫₀^∞ κ e^{-κt} ⟨v, I_t v⟩ dt`, and
`0 ≤ ⟨v, I_t v⟩ ≤ t 𝓗(⟨v,φ⟩) ≤ b t |v|²`. For the upper bound, `t ↦ ⟨f, P_t f⟩` is convex: its derivative `-⟨f, P_t (-𝓛) f⟩` increases.
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Phi44Eps.Proofs.IsingResponse

open HeatBath HeatBathForm

/-! ### A positive operator -/

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {A : H →L[ℝ] H}

private theorem hasDerivAt_exp (g : H) (t : ℝ) : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • -A) g) (-(NormedSpace.exp (t • -A) (A g))) t := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t).clm_apply (hasDerivAt_const t g)
  simpa using h

/-- `⟨g, e^{-tA} g⟩ ≥ 0`: it is `|e^{-tA/2} g|²`; here by the norm of the semigroup and the symmetry of `A`. -/
private theorem inner_exp_nonneg (hA : A.IsPositive) (g : H) (t : ℝ) : 0 ≤ ⟪g, NormedSpace.exp (t • -A) g⟫_ℝ := by
  have hsa : IsSelfAdjoint ((t / 2) • -A) := IsSelfAdjoint.smul (IsSelfAdjoint.all _) hA.isSelfAdjoint.neg
  have h1 : IsSelfAdjoint (NormedSpace.exp ((t / 2) • -A)) := hsa.exp
  have h2 : NormedSpace.exp (t • -A) = NormedSpace.exp ((t / 2) • -A) * NormedSpace.exp ((t / 2) • -A) := by
    let _ : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ _
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul, add_halves]
  have h3 := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 h1) g (NormedSpace.exp ((t / 2) • -A) g)
  rw [h2]
  change 0 ≤ ⟪g, NormedSpace.exp ((t / 2) • -A) (NormedSpace.exp ((t / 2) • -A) g)⟫_ℝ
  have h4 : ⟪NormedSpace.exp ((t / 2) • -A) g, NormedSpace.exp ((t / 2) • -A) g⟫_ℝ = ⟪g, NormedSpace.exp ((t / 2) • -A) (NormedSpace.exp ((t / 2) • -A) g)⟫_ℝ := h3
  rw [← h4]
  exact real_inner_self_nonneg

/-- `⟨f, (1 - e^{-tA}) f⟩ ≤ t ⟨f, A f⟩`. -/
private theorem inner_sub_exp_le (hA : A.IsPositive) (f : H) {t : ℝ} (ht : 0 ≤ t) : ⟪f, f - NormedSpace.exp (t • -A) f⟫_ℝ ≤ t * ⟪f, A f⟫_ℝ := by
  let u : ℝ → ℝ := fun s => ⟪f, NormedSpace.exp (s • -A) (A f)⟫_ℝ
  have hu (s : ℝ) : HasDerivAt u (-⟪A f, NormedSpace.exp (s • -A) (A f)⟫_ℝ) s := by
    have h1 := (hasDerivAt_const s f).inner ℝ (hasDerivAt_exp (A := A) (A f) s)
    refine h1.congr_deriv ?_
    have hc : NormedSpace.exp (s • -A) (A (A f)) = A (NormedSpace.exp (s • -A) (A f)) := by
      have : Commute (NormedSpace.exp (s • -A)) A := (((Commute.refl A).neg_left).smul_left s).exp_left
      exact congrArg (fun T : H →L[ℝ] H => T (A f)) this.eq
    rw [inner_zero_left, add_zero, inner_neg_right, hc, ← hA.inner_left_eq_inner_right]
  have hanti : Antitone u := antitone_of_hasDerivAt_nonpos hu fun s => neg_nonpos.2 (inner_exp_nonneg hA (A f) s)
  have hle (s : ℝ) (hs : 0 ≤ s) : u s ≤ ⟪f, A f⟫_ℝ := by simpa [u] using hanti hs
  let w : ℝ → ℝ := fun s => s * ⟪f, A f⟫_ℝ - ⟪f, f - NormedSpace.exp (s • -A) f⟫_ℝ
  have hw (s : ℝ) : HasDerivAt w (⟪f, A f⟫_ℝ - u s) s := by
    have h1 := (hasDerivAt_const s f).inner ℝ ((hasDerivAt_exp (A := A) f s).const_sub f)
    refine (((hasDerivAt_id s).mul_const _).sub h1).congr_deriv ?_
    simp [u]
  have hmono : MonotoneOn w (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun s _ => (hw s).continuousAt.continuousWithinAt) (fun s _ => (hw s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hw s).deriv]
    exact sub_nonneg.2 (hle s (le_of_lt hs))
  have h := hmono self_mem_Ici ht ht
  have h0 : w 0 = 0 := by simp [w]
  rw [h0] at h
  exact sub_nonneg.1 h

end Abstract

/-! ### The kernels of the Ising model -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `I_t(x,y) = 𝔼[φ(x)(1 - P_t)φ(y)]` (line 9387). -/
@[expose] noncomputable def delay (b : ℝ) (J : Matrix X X ℝ) (h : X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  ∑ σ, gibbs b J h σ * (spinField b σ x * (spinField b σ y - isingMean b J h t (fun φ => φ y) σ))

/-- `⟨v, I_t v⟩`. -/
@[expose] noncomputable def delayForm (b : ℝ) (J : Matrix X X ℝ) (h v : X → ℝ) (t : ℝ) : ℝ := ∑ x, ∑ y, v x * v y * delay b J h t x y

variable {b : ℝ} {J : Matrix X X ℝ}

private theorem isingMean_linear (h v : X → ℝ) (t : ℝ) (σ : X → Bool) : isingMean b J h t (fun φ => v ⬝ᵥ φ) σ = ∑ y, v y * isingMean b J h t (fun φ => φ y) σ := by
  simp only [isingMean, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun τ _ => by ring

omit [DecidableEq X] in
private theorem measurable_dot (v : X → ℝ) : Measurable fun φ : X → ℝ => v ⬝ᵥ φ := by
  unfold dotProduct
  fun_prop

/-- `⟨f, (1 - P_t) f⟩ = ⟨v, I_t v⟩` for `f = ⟨v,φ⟩`. -/
private theorem inner_eq_delayForm (hb : 0 < b) (hJ : J.IsSymm) (h v : X → ℝ) {t : ℝ} (ht : 0 ≤ t) (hf : MemLp (fun φ : X → ℝ => v ⬝ᵥ φ) 2 (ferroLaw ⊤ b J h)) :
    ⟪hf.toLp, hf.toLp - heatBathSemigroup (ferroLaw ⊤ b J h) t hf.toLp⟫_ℝ = delayForm b J h v t := by
  let u : Lp ℝ 2 (ferroLaw ⊤ b J h) := hf.toLp
  have hP (σ : X → Bool) : (heatBathSemigroup (ferroLaw ⊤ b J h) t u : (X → ℝ) → ℝ) (spinField b σ) = isingMean b J h t (fun φ => v ⬝ᵥ φ) σ :=
    ((((isingHeatBathMatrix X).2 b J h hb hJ).2.2.2 t ht).2.2 _ (measurable_dot v)).2 σ
  change ⟪u, u - heatBathSemigroup (ferroLaw ⊤ b J h) t u⟫_ℝ = _
  have h1 : ∀ σ, (u : (X → ℝ) → ℝ) (spinField b σ) = v ⬝ᵥ spinField b σ := of_ae_law J h hb hf.coeFn_toLp
  have h2 := of_ae_law J h hb (Lp.coeFn_sub u (heatBathSemigroup (ferroLaw ⊤ b J h) t u))
  rw [L2.inner_def, integral_law]
  have hin (a c : ℝ) : ⟪a, c⟫_ℝ = a * c := by simp [mul_comm]
  have h3 (σ : X → Bool) : gibbs b J h σ * ⟪(u : (X → ℝ) → ℝ) (spinField b σ),
      ((u - heatBathSemigroup (ferroLaw ⊤ b J h) t u : Lp ℝ 2 (ferroLaw ⊤ b J h)) : (X → ℝ) → ℝ) (spinField b σ)⟫_ℝ =
      ∑ x, ∑ y, v x * v y * (gibbs b J h σ * (spinField b σ x * (spinField b σ y - isingMean b J h t (fun φ => φ y) σ))) := by
    rw [h2, Pi.sub_apply, hP, h1, isingMean_linear, hin]
    rw [dotProduct, ← Finset.sum_sub_distrib, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h3, delayForm, delay, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

/-- `0 ≤ ⟨v, I_t v⟩ ≤ b t |v|²` (line 9396). -/
theorem delayForm_mem (hb : 0 < b) (hJ : J.IsSymm) (h v : X → ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ delayForm b J h v t ∧ delayForm b J h v t ≤ t * (b * ∑ x, v x ^ 2) := by
  have hμ := ((isingHeatBathMatrix X).2 b J h hb hJ).1
  have hf := memLp_law J h hb (measurable_dot v) 2
  have hA : (energyOp (ferroLaw ⊤ b J h) ℝ).IsPositive := energyOp_isPositive _ ℝ
  rw [← inner_eq_delayForm hb hJ h v ht hf, heatBathSemigroup, heatBathGenerator_eq]
  constructor
  · rw [inner_sub_right, sub_nonneg, real_inner_self_eq_norm_sq, sq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_semigroup_le hA _ ht) (norm_nonneg _))
  · refine (inner_sub_exp_le hA _ ht).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [← heatBathForm_eq_inner hf]
    exact heatBathSpectrum.2 X b J h v hb hJ

omit [DecidableEq X] in
private theorem heatBathResponse_congr {μ : Measure (X → ℝ)} {f f' : (X → ℝ) → ℝ} (hff : f =ᵐ[μ] f') (κ : ℝ) : heatBathResponse μ κ f = heatBathResponse μ κ f' := by
  unfold heatBathResponse
  refine iInf_congr fun F => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hff] with φ hφ
  rw [hφ]

/-- **The response of `⟨v,φ⟩`** (line 9385): `Γ_κ[v] = ∫₀^∞ κ e^{-κt} ⟨v, I_t v⟩ dt`. -/
theorem response_eq (hb : 0 < b) (hJ : J.IsSymm) (h v : X → ℝ) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun t => κ * Real.exp (-κ * t) * delayForm b J h v t) (Ioi 0) ∧
      heatBathResponse (ferroLaw ⊤ b J h) κ (fun φ => v ⬝ᵥ φ) = ∫ t in Ioi (0 : ℝ), κ * Real.exp (-κ * t) * delayForm b J h v t := by
  have hμ := ((isingHeatBathMatrix X).2 b J h hb hJ).1
  have hf := memLp_law J h hb (measurable_dot v) 2
  obtain ⟨-, H⟩ := heatBathResolvent X (ferroLaw ⊤ b J h) hf.toLp
  obtain ⟨-, h1, h2⟩ := H κ hκ
  have h3 : EqOn (fun t => κ * Real.exp (-κ * t) * ⟪hf.toLp, hf.toLp - heatBathSemigroup (ferroLaw ⊤ b J h) t hf.toLp⟫_ℝ)
      (fun t => κ * Real.exp (-κ * t) * delayForm b J h v t) (Ioi 0) := fun t ht => by
    simp only [inner_eq_delayForm hb hJ h v (le_of_lt ht) hf]
  refine ⟨h1.congr_fun h3 measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi h3, ← h2]
  exact heatBathResponse_congr hf.coeFn_toLp.symm κ

end Phi44Eps.Proofs.IsingResponse
