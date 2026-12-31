module

public import YMFlow.M2.Statements.Linear
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
import YMFlow.Lib.Taylor.Taylor18

/-!
# x.cgmupper: `Hess_Vτ(B,B) ≤ β_m‖B‖²` and `cgm_{m+1}(V)(B,B) ≤ β_m‖B‖²` (02:193-198)

The Hessian bound is proved without differentiating under the integral: the second difference of
`ρ(e^{tX}M)` is at most `t²|X|²` (Cauchy–Schwarz for the trace, by concavity), so by Cauchy–Schwarz
for the integral `Ξ(0)² ≤ e^{ct²} Ξ(t) Ξ(-t)`, i.e. the second difference of `τ = -log Ξ + const` along
`t ↦ e^{tB}V` is at most `c t²`, `c = β_m‖B‖²`; and a `C²` function with this property has second
derivative at most `c` at `0`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.CgmUpper

open YMFlow YMFlow.M2 MeasureTheory NormedSpace
open scoped Matrix.Norms.Frobenius Matrix

variable {N : ℕ}

/-! ## Real analysis on the line -/

private theorem hd_quad {f : ℝ → ℝ} {f' s : ℝ} (c : ℝ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun x => f x - c / 2 * x ^ 2) (f' - c * s) s := by
  have h2 : HasDerivAt (fun x : ℝ => c / 2 * x ^ 2) (c * s) s := by
    have := (hasDerivAt_pow 2 s).const_mul (c / 2)
    refine this.congr_deriv ?_
    norm_num
    ring
  exact h.sub h2

private theorem hd_lin {f : ℝ → ℝ} {f' s : ℝ} (c : ℝ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun x => f x - c * x) (f' - c) s := by
  have h2 : HasDerivAt (fun x : ℝ => c * x) c s := by
    simpa using (hasDerivAt_id' s).const_mul c
  exact h.sub h2

/-- A function with second derivative at most `c` has second differences at most `c t²`. -/
private theorem secdiff_le {r r1 r2 : ℝ → ℝ} {c : ℝ} (h1 : ∀ s, HasDerivAt r (r1 s) s)
    (h2 : ∀ s, HasDerivAt r1 (r2 s) s) (hc : ∀ s, r2 s ≤ c) (t : ℝ) :
    r t + r (-t) - 2 * r 0 ≤ c * t ^ 2 := by
  set k : ℝ → ℝ := fun s => r s - c / 2 * s ^ 2 with hkdef
  have hk1 : ∀ s, HasDerivAt k (r1 s - c * s) s := fun s => hd_quad c (h1 s)
  have hk2 : ∀ s, HasDerivAt (fun s => r1 s - c * s) (r2 s - c) s := fun s => hd_lin c (h2 s)
  have hd : deriv k = fun s => r1 s - c * s := funext fun s => (hk1 s).deriv
  have hcon : ConcaveOn ℝ Set.univ k := by
    refine concaveOn_univ_of_deriv2_nonpos (fun s => (hk1 s).differentiableAt) ?_ ?_
    · rw [hd]; exact fun s => (hk2 s).differentiableAt
    · intro s
      show deriv (deriv k) s ≤ 0
      rw [hd, (hk2 s).deriv]
      linarith [hc s]
  have := hcon.2 (Set.mem_univ t) (Set.mem_univ (-t)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * t + 1 / 2 * -t = 0 := by ring
  rw [e] at this
  simp only [hkdef] at this
  nlinarith

/-- A `C²` function whose second differences at `0` are at most `c t²` has second derivative at most
`c` at `0`. -/
private theorem iteratedDeriv_two_le {φ : ℝ → ℝ} {c : ℝ} (hφ : ContDiff ℝ 2 φ)
    (h : ∀ t, φ t + φ (-t) - 2 * φ 0 ≤ c * t ^ 2) : iteratedDeriv 2 φ 0 ≤ c := by
  by_contra hlt
  push Not at hlt
  set a := iteratedDeriv 2 φ 0 with ha
  set c' := (a + c) / 2 with hc'
  have hcont : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 le_rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hcont 0 (a - c') (by linarith)
  set ψ : ℝ → ℝ := fun s => φ s - c' / 2 * s ^ 2 with hψdef
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hc1 : ContDiff ℝ 1 (deriv φ) := ContDiff.deriv' (n := 1) hφ
  have hdd : Differentiable ℝ (deriv φ) := hc1.differentiable one_ne_zero
  have hψ1 : ∀ s, HasDerivAt ψ (deriv φ s - c' * s) s := fun s => hd_quad c' (hdφ s).hasDerivAt
  have hd : deriv ψ = fun s => deriv φ s - c' * s := funext fun s => (hψ1 s).deriv
  have hψ2 : ∀ s, HasDerivAt (fun s => deriv φ s - c' * s) (iteratedDeriv 2 φ s - c') s := by
    intro s
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hd_lin c' (hdd s).hasDerivAt
  have hconv : ConvexOn ℝ (Set.Ioo (-δ) δ) ψ := by
    refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
      (fun s _ => (hψ1 s).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [hd]; exact fun s _ => (hψ2 s).differentiableAt.differentiableWithinAt
    · intro s hs
      show 0 ≤ deriv (deriv ψ) s
      rw [hd, (hψ2 s).deriv]
      have hs' : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨hs.1, hs.2⟩
      have := hball s hs'
      rw [Real.dist_eq] at this
      have := (abs_lt.mp this).1
      linarith
  have ht : δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have ht' : -(δ / 2) ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have := hconv.2 ht ht' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at this
  have e : 1 / 2 * (δ / 2) + 1 / 2 * -(δ / 2) = 0 := by ring
  rw [e] at this
  simp only [hψdef] at this
  have hh := h (δ / 2)
  have hpos : 0 < (δ / 2) ^ 2 := by positivity
  nlinarith

/-! ## The second difference of `ρ(e^{tX}M)` -/

open scoped ComplexOrder in
/-- Cauchy–Schwarz for the trace: `-Re tr(AAW) ≤ -Re tr(AA)` for skew-Hermitian `A` and unitary `W`,
from `0 ≤ Re tr((A - AW)ᴴ(A - AW)) = 2 Re tr(AAW) - 2 Re tr(AA)`. -/
private theorem re_trace_le {A W : Matrix (Fin N) (Fin N) ℂ} (hA : star A = -A)
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) :
    -(A * A * W).trace.re ≤ -(A * A).trace.re := by
  have hAh : Aᴴ = -A := hA
  have hWW : W * Wᴴ = 1 := Unitary.mul_star_self_of_mem hW
  have h0 := (Matrix.posSemidef_conjTranspose_mul_self (A - A * W)).trace_nonneg
  have h0re : 0 ≤ ((A - A * W)ᴴ * (A - A * W)).trace.re := (Complex.nonneg_iff.mp h0).1
  have e1 : (A - A * W)ᴴ * (A - A * W) =
      -(A * A) + A * A * W + Wᴴ * (A * A) - Wᴴ * (A * A) * W := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hAh]
    noncomm_ring
  have e2 : (Wᴴ * (A * A) * W).trace = (A * A).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have e3 : (Wᴴ * (A * A)).trace = star (A * A * W).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAh,
      neg_mul_neg]
  rw [e1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg, e2, e3] at h0re
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.star_def,
    Complex.conj_re] at h0re
  linarith

/-- `Re tr`, a continuous real linear map on the matrices (as M1 `Normal.trRe`). -/
private def trRe (N : ℕ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ))

private theorem trRe_apply (M : Matrix (Fin N) (Fin N) ℂ) : trRe N M = M.trace.re := rfl

private theorem mem_unitary_SU (M : SU N) :
    (M : Matrix (Fin N) (Fin N) ℂ) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.mem_specialUnitaryGroup_iff.mp M.2).1

/-- `ρ(e^{tX}M) + ρ(e^{-tX}M) - 2ρ(M) ≤ t²|X|²` (02:193, "the second derivative of $\rho(e^{tB_e}M)$
at $t=0$ is $-N^{-1}\re\tr(B_e^2M)$ ... bounds its absolute value by~$|B_e|^2$"). -/
private theorem rho_secdiff (X : Lie N) (M : SU N) (t : ℝ) :
    rho (expSU (t • X) * M) + rho (expSU ((-t) • X) * M) - 2 * rho (expSU ((0 : ℝ) • X) * M) ≤
      ‖X‖ ^ 2 * t ^ 2 := by
  set A := X.mat with hAdef
  set Mm := (M : Matrix (Fin N) (Fin N) ℂ) with hMm
  have hr : ∀ s : ℝ, rho (expSU (s • X) * M) = 1 - trRe N (exp (s • A) * Mm) / N := fun s => rfl
  have h1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 1 - trRe N (exp (u • A) * Mm) / N)
      (0 - trRe N (exp (s • A) * A * Mm) / N) s := fun s =>
    (hasDerivAt_const s (1 : ℝ)).sub
      (((trRe N).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_exp_smul_const A s).mul_const Mm)).div_const _)
  have h2 : ∀ s : ℝ, HasDerivAt (fun u : ℝ => 0 - trRe N (exp (u • A) * A * Mm) / N)
      (0 - trRe N (exp (s • A) * A * A * Mm) / N) s := fun s =>
    (hasDerivAt_const s (0 : ℝ)).sub
      (((trRe N).hasFDerivAt.comp_hasDerivAt s
        (((hasDerivAt_exp_smul_const A s).mul_const A).mul_const Mm)).div_const _)
  have hA : star A = -A := (X : ↥(lieSub N)).2.1
  have hX : ‖X‖ ^ 2 = -(A * A).trace.re / N := by
    rw [← real_inner_self_eq_norm_sq]; rfl
  have hc : ∀ s : ℝ, 0 - trRe N (exp (s • A) * A * A * Mm) / N ≤ ‖X‖ ^ 2 := by
    intro s
    have hE : exp (s • A) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) := mem_unitary_SU (expSU (s • X))
    have hW : Mm * exp (s • A) ∈ unitary (Matrix (Fin N) (Fin N) ℂ) :=
      (unitary _).mul_mem (mem_unitary_SU M) hE
    have key := re_trace_le hA hW
    have etr : (exp (s • A) * A * A * Mm).trace = (A * A * (Mm * exp (s • A))).trace := by
      rw [Matrix.trace_mul_comm (exp (s • A) * A * A) Mm, Matrix.trace_mul_comm (A * A)]
      simp only [Matrix.mul_assoc]
    rw [hX, trRe_apply, etr, zero_sub, ← neg_div]
    exact div_le_div_of_nonneg_right key (Nat.cast_nonneg N)
  have := secdiff_le h1 h2 hc t
  simp only [hr]
  simpa using this

/-! ## Cauchy–Schwarz for the integral -/

private theorem integrable_of_pos {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hf
  rw [integral_undef hf] at h
  exact lt_irrefl 0 h

/-- `(∫z)² ≤ K² ∫a ∫b` when `z² ≤ K² a b` pointwise (Cauchy–Schwarz, by `√(ab) ≤ (λa + b/λ)/2`). -/
private theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {z a b : α → ℝ} {K : ℝ}
    (hK : 0 < K) (ha : 0 < ∫ x, a x ∂μ) (hb : 0 < ∫ x, b x ∂μ) (hz : 0 < ∫ x, z x ∂μ)
    (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (h : ∀ x, z x ^ 2 ≤ K ^ 2 * (a x * b x)) :
    (∫ x, z x ∂μ) ^ 2 ≤ K ^ 2 * ((∫ x, a x ∂μ) * ∫ x, b x ∂μ) := by
  set Z := ∫ x, z x ∂μ with hZ
  set A := ∫ x, a x ∂μ with hA
  set B := ∫ x, b x ∂μ with hB
  set l := Z / (K * A) with hl
  have hlpos : 0 < l := by positivity
  have hpt : ∀ x, z x ≤ K / 2 * (l * a x + l⁻¹ * b x) := by
    intro x
    have hrhs : 0 ≤ K / 2 * (l * a x + l⁻¹ * b x) := by
      have := ha0 x; have := hb0 x; positivity
    have hsq : K ^ 2 * (a x * b x) ≤ (K / 2 * (l * a x + l⁻¹ * b x)) ^ 2 := by
      have e : (K / 2 * (l * a x + l⁻¹ * b x)) ^ 2 - K ^ 2 * (a x * b x) =
          (K / 2 * (l * a x - l⁻¹ * b x)) ^ 2 := by
        field_simp
        ring
      nlinarith [sq_nonneg (K / 2 * (l * a x - l⁻¹ * b x))]
    exact abs_le_of_sq_le_sq' ((h x).trans hsq) hrhs |>.2
  have hint : Integrable (fun x => K / 2 * (l * a x + l⁻¹ * b x)) μ :=
    (((integrable_of_pos ha).const_mul l).add ((integrable_of_pos hb).const_mul l⁻¹)).const_mul _
  have key : Z ≤ K / 2 * (l * A + l⁻¹ * B) := by
    have := integral_mono (integrable_of_pos hz) hint hpt
    rw [integral_const_mul, integral_add ((integrable_of_pos ha).const_mul l)
      ((integrable_of_pos hb).const_mul l⁻¹), integral_const_mul, integral_const_mul] at this
    exact this
  have e : K / 2 * (l * A + l⁻¹ * B) = Z / 2 + K ^ 2 * A * B / (2 * Z) := by
    rw [hl]
    field_simp
  rw [e] at key
  have h2 : Z / 2 * (2 * Z) ≤ K ^ 2 * A * B := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Z)).mp (show Z / 2 ≤ K ^ 2 * A * B / (2 * Z) by
      linarith)
    linarith
  nlinarith

/-! ## The minimum in (e.cgm) is at most zero -/

private theorem lieBracketPair_zero (A B : Lie N) : lieBracketPair 0 A B = 0 := by
  unfold lieBracketPair
  have : (0 : Lie N).mat = 0 := rfl
  rw [this]
  simp

/-- `0` is a value of (e.cgm): the vector field `𝖷 = 0` with `∂*𝖷 = 0`, `d𝖷 = 0` (02:193). -/
private theorem zero_mem_coupledValues {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → SU N)) (f : (ι → SU N) → ℝ) : (0 : ℝ) ∈ HS.coupledValues μ f := by
  have hdiv : HS.IsDivergence μ 0 0 :=
    ⟨MemLp.zero, MemLp.zero, fun F _ => by simp [HS.gradPair]⟩
  have hext : HS.IsExtDeriv (0 : (ι → SU N) → (ι → Lie N)) 0 :=
    ⟨integrable_zero _ _ _, fun _ _ => integrable_zero _ _ _, fun φ _ a b => by
      simp [lieBracketPair_zero]⟩
  refine ⟨0, 0, 0, ⟨measurable_const, MemLp.zero, ⟨0, hdiv⟩, ⟨0, hext, MemLp.zero⟩⟩, hdiv, hext,
    MemLp.zero, ?_⟩
  simp [HS.twoNormSq]

/-! ## The flow: `Ξ(0)² ≤ e^{ct²} Ξ(t) Ξ(-t)` -/

variable {ε : ℝ} {K : Construction N ε}

/-- The integrands of `Ξ(0)`, `Ξ(t)`, `Ξ(-t)`: `z² ≤ e^{ct²} a b`. -/
private theorem integrand_sq {R : Type} [Fintype (Link R)] (β : ℝ) (hβ : 0 ≤ β)
    (B : Field R (Lie N)) (V q : Field R (SU N)) (t : ℝ) :
    Real.exp (-(β * ∑ e, rho (expMul ((0 : ℝ) • B) V e * (q e)⁻¹))) ^ 2 ≤
      Real.exp (β * HS.vNormSq B * t ^ 2 / 2) ^ 2 *
        (Real.exp (-(β * ∑ e, rho (expMul (t • B) V e * (q e)⁻¹))) *
          Real.exp (-(β * ∑ e, rho (expMul ((-t) • B) V e * (q e)⁻¹)))) := by
  have hs : ∀ (s : ℝ) e, rho (expMul (s • B) V e * (q e)⁻¹) =
      rho (expSU (s • B e) * (V e * (q e)⁻¹)) := by
    intro s e
    show rho (expSU ((s • B) e) * V e * (q e)⁻¹) = _
    rw [mul_assoc]
    rfl
  simp only [hs]
  have hsum : ∑ e, rho (expSU (t • B e) * (V e * (q e)⁻¹)) +
      ∑ e, rho (expSU ((-t) • B e) * (V e * (q e)⁻¹)) -
        2 * ∑ e, rho (expSU ((0 : ℝ) • B e) * (V e * (q e)⁻¹)) ≤ HS.vNormSq B * t ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, HS.vNormSq,
      Finset.sum_mul]
    exact Finset.sum_le_sum fun e _ => rho_secdiff (B e) _ t
  simp only [sq, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hsum hβ]

private theorem xi_sq (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) (U : F.Fine m) (V : F.Coarse m)
    (B : Field (Torus (F.side (m + 1))) (Lie N)) (hpos : ∀ W, 0 < F.Xi m hm1 U W) (t : ℝ) :
    F.Xi m hm1 U (expMul ((0 : ℝ) • B) V) ^ 2 ≤ Real.exp (F.βs m * vNormSq B * t ^ 2) *
      (F.Xi m hm1 U (expMul (t • B) V) * F.Xi m hm1 U (expMul ((-t) • B) V)) := by
  have hK : Real.exp (F.βs m * vNormSq B * t ^ 2) =
      Real.exp (F.βs m * HS.vNormSq B * t ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold vNormSq
    push_cast
    ring
  rw [hK]
  exact sq_integral_le (Real.exp_pos _) (hpos _) (hpos _) (hpos _)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    (fun ω => integrand_sq _ (Lib.Taylor.beta_nonneg F hm1) B V _ t)

/-- The second difference of `τ(U, e^{tB}V)` is at most `β_m‖B‖² t²`. -/
private theorem tau_secdiff (hE : ExactStep.Stmt N ε K) (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1))
    (U : F.Fine m) (V : F.Coarse m) (B : Field (Torus (F.side (m + 1))) (Lie N)) (t : ℝ) :
    F.tauKM m (m + 1) hm1 (Nat.lt_succ_self m) U (expMul (t • B) V) +
      F.tauKM m (m + 1) hm1 (Nat.lt_succ_self m) U (expMul ((-t) • B) V) -
        2 * F.tauKM m (m + 1) hm1 (Nat.lt_succ_self m) U (expMul ((0 : ℝ) • B) V) ≤
      F.βs m * vNormSq B * t ^ 2 := by
  have hX := (hE F m hm1).1
  have hpos : ∀ W, 0 < F.Xi m hm1 U W := fun W =>
    lt_of_lt_of_le (Real.exp_pos _) (hX U W).1
  set D := noiseNorm N (F.βs m) ^ Fintype.card (Link (Torus (F.side (m + 1)))) with hD
  have htd : ∀ W, F.transDens m (m + 1) hm1 (Nat.lt_succ_self m) U W = F.Xi m hm1 U W / D := by
    intro W
    unfold Flow.transDens
    rw [dif_pos rfl]
    rfl
  have hD0 : D ≠ 0 := by
    intro h0
    have := (hE F m hm1).2.2.1.1 U V
    rw [htd, h0, div_zero] at this
    exact lt_irrefl 0 this
  have htau : ∀ W, F.tauKM m (m + 1) hm1 (Nat.lt_succ_self m) U W =
      -(Real.log (F.Xi m hm1 U W) - Real.log D) := by
    intro W
    unfold Flow.tauKM
    rw [htd, Real.log_div (hpos W).ne' hD0]
  rw [htau, htau, htau]
  have hsq := xi_sq F hm1 U V B hpos t
  have hl := Real.log_le_log (by have := hpos (expMul ((0 : ℝ) • B) V); positivity) hsq
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (mul_pos (hpos _) (hpos _)).ne',
    Real.log_exp, Real.log_mul (hpos _).ne' (hpos _).ne'] at hl
  push_cast at hl
  linarith

/-! ## The statement -/

/-- `Hess_Vτ(B,B) ≤ β_m‖B‖²` for every fine field `U` (02:196). -/
private theorem hess_le (hE : ExactStep.Stmt N ε K) (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1))
    (U : F.Fine m) (V : F.Coarse m) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    vHess (fun V' => F.tauKM m (m + 1) hm1 (Nat.lt_succ_self m) U V') V B ≤
      F.βs m * vNormSq B := by
  obtain ⟨C, hC⟩ := (hE F m hm1).2.2.1.2.2.2
  exact iteratedDeriv_two_le ((hC V B).2.2 U).1 (tau_secdiff hE F hm1 U V B)

theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.ExactStep.Stmt N ε K) → _root_.YMFlow.M2.CgmUpper.Stmt N ε K := by
  intro N ε K hE F m hm1 V B hk
  have hTR := (hE F m hm1).2.2.1
  obtain ⟨C, hC⟩ := hTR.2.2.2
  haveI : IsProbabilityMeasure (F.lawGiven m (m + 1) hm1 hk V) := (hTR.2.2.1 V).1
  obtain ⟨J, hJ, -⟩ := (hE F m hm1).2.2.2.2.2.2.2 V B
  have hHess := fun U => hess_le hE F hm1 U V B
  have hint : Integrable (fun U => vHess (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B)
      (F.lawGiven m (m + 1) hm1 hk V) :=
    Integrable.of_bound (hC V B).2.1.aestronglyMeasurable (C * vNormSq B)
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs]; exact ((hC V B).2.2 U).2.2)
  have hmin : HS.coupledMin (F.lawGiven m (m + 1) hm1 hk V)
      (fun U => vDeriv (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B) ≤ 0 := by
    obtain ⟨-, -, g, G, -, -, -, -, hleast⟩ := hJ
    exact csInf_le hleast.bddBelow (zero_mem_coupledValues _ _)
  refine ⟨hTR, ⟨J, hJ⟩, hint, hmin, hHess, ?_⟩
  have h1 := integral_mono hint (integrable_const (F.βs m * vNormSq B)) hHess
  rw [integral_const, probReal_univ, one_smul] at h1
  have e : F.cgmFrom m (m + 1) hm1 hk V B =
      (∫ U, vHess (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B ∂(F.lawGiven m (m + 1) hm1 hk V)) +
        HS.coupledMin (F.lawGiven m (m + 1) hm1 hk V)
          (fun U => vDeriv (fun V' => F.tauKM m (m + 1) hm1 hk U V') V B) := rfl
  rw [e]
  linarith

end YMFlow.M2.Proofs.CgmUpper
