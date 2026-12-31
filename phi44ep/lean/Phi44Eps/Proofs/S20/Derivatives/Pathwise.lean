module

public import Phi44Eps.Statements.S20.DerivativeStatements
public import Phi44Eps.Proofs.S20.Kernels.Weight
public import Phi44Eps.Proofs.S20.Tangent.Flow
import Phi44Eps.Proofs.S20.Derivatives.Duhamel
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Weights.Transfer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The cubic function along one path, as a function of the value at the level `0`

Paper `paper/phi44eps.tex`, lines 9237–9253 and 9268. Let `k ↦ V k` be the solutions of the equation of the chain for one path of the noise, with the value `k` at the length `r₀`. Then `w(k) = u_t(x)` is a function of `k`. A step `s` in the direction
`D_0 δ_y` changes `w` by at most `s Ξ^C L_0(x-y)` (`step_one`), and the second difference in the directions `D_0 δ_y`, `D_0 δ_{y'}` is at most `s s' Ξ^C r_0^{(3-α)/2} L_0(x-y) L_0(x-y')` (`step_two`). The second bound is the formula of variation of constants
with the bound for the smoothed covariances. The structure `PathBounds` has the inputs, with one constant `E`.
-/

public section

open MeasureTheory Finset
open scoped Matrix NNReal

namespace Phi44Eps.Proofs.CoarseDeriv

open LowerKernel LowerTangent

variable {B : LowerBlock} {E : ℝ}

/-- A positive function that changes at most by the power `m` of the weight at the length `r₀`. -/
structure Slow (B : LowerBlock) (m : ℕ) (P : B.Fld) : Prop where
  pos : ∀ x, 0 < P x
  le : ∀ x a, P x ≤ P a * wt B.r₀ (x - a) ^ m

/-- The bounds that enter, with one constant `E`. -/
structure PathBounds (B : LowerBlock) (E : ℝ) : Prop where
  ε_pos : 0 < B.ε
  ε_le : B.ε ≤ 1 / 5
  param : IsFerroParam B.g (-B.lam)
  r_pos : 0 < B.r₀
  one_le : 1 ≤ E
  /-- The bounds for the tangent flow (line 8917). -/
  flow : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last → ∀ p : ℝ → B.Fld, ContinuousOn p (Set.Ici s) → ∀ U : ℝ → B.Mat, B.IsTangentFlow p s U → ∀ P v : B.Fld, Slow B 10 P → (∀ x, |v x| ≤ P x) →
    ∀ x, |(U t *ᵥ v) x| ≤ E * P x
  /-- The bound for the smoothed covariances (line 9253). -/
  cov : ∀ t : ℝ, 0 ≤ t → t ≤ B.last → ∀ h h' v P P' : B.Fld, Slow B 5 P → Slow B 5 P' → (∀ x, |h' x - h x| ≤ P x) → (∀ x, |v x| ≤ P' x) → ∀ x,
    |((chainResponse B.N B.ε B.g B.lam (B.len t) h' - chainResponse B.N B.ε B.g B.lam (B.len t) h) *ᵥ v) x| ≤ E * (B.d t * B.len t ^ (3 * (1 + B.α) / 2)) * (P x * P' x)
  /-- The kernel of `f_t` (e.lower.f). -/
  fker : ∀ t : ℝ, 0 ≤ t → t ≤ B.last → ∀ P v : B.Fld, Slow B 10 P → (∀ x, |v x| ≤ P x) → ∀ x, |(B.mat (B.symF t) *ᵥ v) x| ≤ E * P x
  mass : ∀ t, B.d t * B.len t ^ B.α ≤ E
  /-- The kernel of `D_0` (e.DR). -/
  column : ∀ a y : TorusSite B.N, |((B.d 0)⁻¹ • cutColumn B.N B.ε (B.len 0) y) a| ≤ E * B.lZero (a - y)
  /-- (e.lower.usize). -/
  square : ∀ t ∈ Set.Icc 0 B.last, 0 ≤ B.σ t ∧ ∀ (k : B.Fld) (x : TorusSite B.N),
    B.σ t * |B.u t k x| ≤ E * B.ε * B.len t ^ ((3 - B.α) / 2) * B.ρ t k x ∧ B.σ t * B.u t k x ^ 2 ≤ E * B.ε * B.ρ t k x ^ 2
  /-- (e.lower.size) with `m = 2`. -/
  size : ∀ t ∈ Set.Icc 0 B.last, ∀ (k : B.Fld) (x : TorusSite B.N), Integrable (fun k' => B.ρ t k' x ^ 2) (B.stepLaw 0 t k) ∧ ∫ k', B.ρ t k' x ^ 2 ∂B.stepLaw 0 t k ≤ E * B.ρ 0 k x ^ 2

theorem Slow.mul {P P' : B.Fld} (h : Slow B 5 P) (h' : Slow B 5 P') : Slow B 10 fun x => P x * P' x :=
  ⟨fun x => mul_pos (h.pos x) (h'.pos x), fun x a => (mul_le_mul (h.le x a) (h'.le x a) (h'.pos x).le ((h.pos x).le.trans (h.le x a))).trans_eq (by ring)⟩

theorem Slow.const_mul {m : ℕ} {P : B.Fld} (h : Slow B m P) {c : ℝ} (hc : 0 < c) : Slow B m fun x => c * P x :=
  ⟨fun x => mul_pos hc (h.pos x), fun x a => (mul_le_mul_of_nonneg_left (h.le x a) hc.le).trans_eq (by ring)⟩

theorem Slow.mono (hr : 0 < B.r₀) {P : B.Fld} (h : Slow B 5 P) : Slow B 10 P :=
  ⟨h.pos, fun x a => (h.le x a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_wt hr _) (by norm_num)) (h.pos a).le)⟩

/-- `L_0(· - y)` changes slowly. -/
theorem slow_lZero (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀) (y : TorusSite B.N) : Slow B 5 fun x => B.lZero (x - y) := by
  have hα := alpha_bounds hε hε1
  have hw (x : TorusSite B.N) : 0 < wt B.r₀ x := wt_pos hr x
  refine ⟨fun x => mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (hw _) _), fun x a => ?_⟩
  change B.r₀ ^ (-3 : ℝ) * wt B.r₀ (x - y) ^ (-3 - B.α) ≤ B.r₀ ^ (-3 : ℝ) * wt B.r₀ (a - y) ^ (-3 - B.α) * wt B.r₀ (x - a) ^ 5
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  have h1 : wt B.r₀ (a - y) ≤ wt B.r₀ (x - y) * wt B.r₀ (x - a) := by
    have h2 := wt_add_le hr (a - x) (x - y)
    rw [sub_add_sub_cancel, MovingWeights.wt_sub_comm _ a x] at h2
    exact h2.trans_eq (mul_comm _ _)
  have h2 : wt B.r₀ (x - y) ^ (-3 - B.α) = wt B.r₀ (x - a) ^ (3 + B.α) * (wt B.r₀ (x - y) * wt B.r₀ (x - a)) ^ (-3 - B.α) := by
    rw [Real.mul_rpow (hw _).le (hw _).le, mul_left_comm, ← Real.rpow_add (hw _), show 3 + B.α + (-3 - B.α) = 0 by ring, Real.rpow_zero, mul_one]
  rw [h2, mul_comm]
  refine mul_le_mul (Real.rpow_le_rpow_of_nonpos (hw _) h1 (by linarith)) ?_ (Real.rpow_nonneg (hw _).le _) (Real.rpow_nonneg (hw _).le _)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_wt hr _) (by push_cast; linarith)

/-! ### The solutions for one path of the noise -/

variable {w : TorusSite B.N → ℝ≥0 → ℝ} {V : B.Fld → ℝ → B.Fld}

theorem continuousOn_solution (hr : 0 < B.r₀) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) (k : B.Fld) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousOn (fun t => V k (B.len t)) (Set.Ici s) := by
  have hlen : ContinuousOn B.len (Set.Ici s) := fun t _ => (hasDerivAt_len B t).continuousAt.continuousWithinAt
  exact (continuousOn_pi.2 (hV k).continuousOn).comp hlen fun t ht => LowerTangent.len_mem hr (hs.trans ht)

/-- The direction `d_0⁻¹ D_0 δ_y`. -/
private noncomputable def dir (B : LowerBlock) (y : TorusSite B.N) : B.Fld := (B.d 0)⁻¹ • cutColumn B.N B.ε (B.len 0) y

/-- The derivative of the solution in the direction `D_0 δ_y`. -/
private theorem hasDerivAt_solution (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {U : B.Fld → ℝ → B.Mat}
    (hU : ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k)) {t : ℝ} (ht : 0 ≤ t) (k : B.Fld) (y : TorusSite B.N) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => V (k + θ • cutColumn B.N B.ε (B.len 0) y) (B.len t)) (B.d t • (U (k + θ • cutColumn B.N B.ε (B.len 0) y) t *ᵥ dir B y)) θ := by
  have h1 := flow_hasFDerivAt H.ε_pos.le H.ε_le H.param H.r_pos hw hV (hU (k + θ • cutColumn B.N B.ε (B.len 0) y)) ht
  have h2 : HasDerivAt (fun θ : ℝ => k + θ • cutColumn B.N B.ε (B.len 0) y) (cutColumn B.N B.ε (B.len 0) y) θ := by
    exact (((hasDerivAt_id θ).smul_const (cutColumn B.N B.ε (B.len 0) y)).const_add k).congr_deriv (one_smul _ _)
  refine (h1.comp_hasDerivAt θ h2).congr_deriv ?_
  change ((B.d t / B.d 0) • U _ t) *ᵥ cutColumn B.N B.ε (B.len 0) y = _
  rw [dir, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, div_eq_mul_inv]

private theorem abs_le_of_deriv {f f' : ℝ → ℝ} {C s : ℝ} (hs : 0 ≤ s) (hd : ∀ θ, HasDerivAt f (f' θ) θ) (h : ∀ θ, |f' θ| ≤ C) : |f s - f 0| ≤ s * C := by
  have h1 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (C := C) (fun θ _ => (hd θ).hasDerivWithinAt) (fun θ _ => h θ) (Set.mem_univ 0) (Set.mem_univ s)
  rw [sub_zero, Real.norm_of_nonneg hs, mul_comm] at h1
  exact h1

/-- The tangent flow in the direction `d_0⁻¹ D_0 δ_y`. -/
private theorem flow_dir (H : PathBounds B E) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {U : B.Fld → ℝ → B.Mat}
    (hU : ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k)) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last) (k : B.Fld) (y x : TorusSite B.N) : |(U k t *ᵥ dir B y) x| ≤ E ^ 2 * B.lZero (x - y) := by
  have hE := one_pos.trans_le H.one_le
  have h := H.flow 0 t le_rfl ht htl _ (continuousOn_solution H.r_pos hV k le_rfl) _ (hU k) _ (dir B y) (((slow_lZero H.ε_pos H.ε_le H.r_pos y).mono H.r_pos).const_mul hE) (fun a => H.column a y) x
  exact h.trans_eq (by ring)

/-- The solutions for two values at the level `0`. -/
private theorem solution_step (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {U : B.Fld → ℝ → B.Mat}
    (hU : ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k)) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last) (k : B.Fld) (y x : TorusSite B.N) {s : ℝ} (hs : 0 ≤ s) :
    |V (k + s • cutColumn B.N B.ε (B.len 0) y) (B.len t) x - V k (B.len t) x| ≤ s * B.d t * E ^ 2 * B.lZero (x - y) := by
  have hd := LowerKernel.d_pos H.ε_pos H.ε_le H.r_pos t
  have h := abs_le_of_deriv hs (fun θ => (hasDerivAt_pi.1 (hasDerivAt_solution H hw hV hU ht k y θ)) x) (C := B.d t * (E ^ 2 * B.lZero (x - y))) fun θ => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left (flow_dir H hV hU ht htl _ y x) hd.le
  rw [zero_smul, add_zero] at h
  exact h.trans_eq (by ring)

/-- `∫₀ᵗ r_τ^γ dτ ≤ 2 r₀^γ` for `γ ≥ 1/2`. -/
private theorem integral_len_le (hr : 0 < B.r₀) {γ : ℝ} (hγ : 1 / 2 ≤ γ) {t : ℝ} (ht : 0 ≤ t) : ∫ τ in (0 : ℝ)..t, B.len τ ^ γ ≤ 2 * B.r₀ ^ γ := by
  have hc : Continuous fun τ => B.len τ ^ γ := by
    have h1 : Continuous B.len := continuous_iff_continuousAt.2 fun t => (hasDerivAt_len B t).continuousAt
    exact h1.rpow_const fun τ => .inl (B.len_pos hr τ).ne'
  have h1 : ∫ τ in (0 : ℝ)..t, B.len τ ^ γ ≤ ∫ τ in (0 : ℝ)..t, B.r₀ ^ γ * Real.exp (-(1 / 2) * τ) := by
    refine intervalIntegral.integral_mono_on ht (hc.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun τ hτ => ?_
    rw [LowerBlock.len, Real.mul_rpow hr.le (Real.exp_pos _).le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr.le _)
    nlinarith [hτ.1]
  refine h1.trans ?_
  have h2 : ∫ τ in (0 : ℝ)..t, Real.exp (-(1 / 2) * τ) = (-(1 / 2) : ℝ)⁻¹ • (Real.exp (-(1 / 2) * t) - Real.exp (-(1 / 2) * 0)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (by norm_num), integral_exp]
  have h3 := Real.exp_pos (-(1 / 2) * t)
  rw [intervalIntegral.integral_const_mul, h2, mul_zero, Real.exp_zero, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by rw [show (-(1 / 2) : ℝ)⁻¹ = -2 by norm_num]; linarith) (Real.rpow_nonneg hr.le _)

/-- **The tangent flows along two paths**, by the formula of variation of constants. -/
private theorem flow_sub (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {U : B.Fld → ℝ → B.Mat}
    (hU : ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k)) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last) (k : B.Fld) (y y' x : TorusSite B.N) {s : ℝ} (hs : 0 < s) :
    |((U (k + s • cutColumn B.N B.ε (B.len 0) y') t - U k t) *ᵥ dir B y) x| ≤ 2 * E ^ 8 * B.r₀ ^ ((3 - B.α) / 2) * s * (B.lZero (x - y) * B.lZero (x - y')) := by
  have hE := one_pos.trans_le H.one_le
  have hα := alpha_bounds H.ε_pos H.ε_le
  set k' := k + s • cutColumn B.N B.ε (B.len 0) y' with hk'
  have hP := slow_lZero H.ε_pos H.ε_le H.r_pos y
  have hP' := slow_lZero H.ε_pos H.ε_le H.r_pos y'
  have hc (k : B.Fld) := continuousOn_solution H.r_pos hV k le_rfl
  have hM (k : B.Fld) := continuousOn_coeff H.ε_pos.le H.ε_le H.param H.r_pos (hc k)
  obtain ⟨R, hR, h⟩ := duhamel (hM k') (hM k) (isTangentFlow_iff.1 (hU k')) (isTangentFlow_iff.1 (hU k))
  rw [h t ht (dir B y) x]
  have key (τ : ℝ) (hτ : τ ∈ Set.Icc 0 t) : |(R τ t *ᵥ ((coeff B (fun t => V k' (B.len t)) τ - coeff B (fun t => V k (B.len t)) τ) *ᵥ (U k τ *ᵥ dir B y))) x| ≤
      E ^ 8 * s * (B.lZero (x - y) * B.lZero (x - y')) * B.len τ ^ ((3 - B.α) / 2) := by
    have hd := LowerKernel.d_pos H.ε_pos H.ε_le H.r_pos τ
    have hl := B.len_pos H.r_pos τ
    have hL : 0 < B.len τ ^ ((3 - B.α) / 2) := Real.rpow_pos_of_pos hl _
    have h1 (a : TorusSite B.N) : |((coeff B (fun t => V k' (B.len t)) τ - coeff B (fun t => V k (B.len t)) τ) *ᵥ (U k τ *ᵥ dir B y)) a| ≤
        E ^ 7 * s * B.len τ ^ ((3 - B.α) / 2) * (B.lZero (a - y) * B.lZero (a - y')) := by
      refine (H.cov τ hτ.1 (hτ.2.trans htl) _ _ _ (fun a => s * B.d τ * E ^ 2 * B.lZero (a - y')) (fun a => E ^ 2 * B.lZero (a - y)) (hP'.const_mul (by positivity)) (hP.const_mul (by positivity))
        (fun a => solution_step H hw hV hU hτ.1 (hτ.2.trans htl) k y' a hs.le) (fun a => flow_dir H hV hU hτ.1 (hτ.2.trans htl) k y a) a).trans ?_
      have e : B.len τ ^ (3 * (1 + B.α) / 2) = (B.len τ ^ B.α) ^ 2 * B.len τ ^ ((3 - B.α) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
        congr 1
        push_cast
        ring
      have hm : (B.d τ * B.len τ ^ B.α) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (mul_nonneg hd.le (Real.rpow_nonneg hl.le _)) (H.mass τ) 2
      have h0 : 0 ≤ B.lZero (a - y) * B.lZero (a - y') := mul_nonneg (hP.pos a).le (hP'.pos a).le
      rw [e]
      calc _ = E ^ 5 * s * B.len τ ^ ((3 - B.α) / 2) * (B.lZero (a - y) * B.lZero (a - y')) * (B.d τ * B.len τ ^ B.α) ^ 2 := by ring
        _ ≤ E ^ 5 * s * B.len τ ^ ((3 - B.α) / 2) * (B.lZero (a - y) * B.lZero (a - y')) * E ^ 2 := mul_le_mul_of_nonneg_left hm (by positivity)
        _ = _ := by ring
    refine (H.flow τ t hτ.1 hτ.2 htl _ (continuousOn_solution H.r_pos hV k' hτ.1) (R τ) (isTangentFlow_iff.2 (hR τ hτ.1)) _ _ ((hP.mul hP').const_mul (by positivity)) h1 x).trans_eq ?_
    ring
  have hcl : Continuous fun τ => B.len τ ^ ((3 - B.α) / 2) := by
    have h1 : Continuous B.len := continuous_iff_continuousAt.2 fun t => (hasDerivAt_len B t).continuousAt
    exact h1.rpow_const fun τ => .inl (B.len_pos H.r_pos τ).ne'
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun τ => E ^ 8 * s * (B.lZero (x - y) * B.lZero (x - y')) * B.len τ ^ ((3 - B.α) / 2)) ht (Filter.Eventually.of_forall fun τ hτ => (Real.norm_eq_abs _).trans_le (key τ (Set.Ioc_subset_Icc_self hτ))) ((hcl.const_mul _).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h0 : 0 ≤ B.lZero (x - y) * B.lZero (x - y') := mul_nonneg (hP.pos x).le (hP'.pos x).le
  refine (mul_le_mul_of_nonneg_left (integral_len_le H.r_pos (γ := (3 - B.α) / 2) (by linarith [hα.2]) ht) (by positivity)).trans_eq ?_
  ring

/-! ### The two steps -/

private theorem exists_flows (H : PathBounds B E) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) :
    ∃ U : B.Fld → ℝ → B.Mat, ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k) := by
  choose U hU using fun k => exists_solves (continuousOn_coeff H.ε_pos.le H.ε_le H.param H.r_pos (continuousOn_solution H.r_pos hV k le_rfl)) (-B.α)
  exact ⟨U, fun k => isTangentFlow_iff.2 (hU k)⟩

/-- The derivative of `u_t(x)` in the direction `D_0 δ_y`. -/
private theorem hasDerivAt_u (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {U : B.Fld → ℝ → B.Mat}
    (hU : ∀ k, B.IsTangentFlow (fun t => V k (B.len t)) 0 (U k)) {t : ℝ} (ht : 0 ≤ t) (k : B.Fld) (y x : TorusSite B.N) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => B.u t (V (k + θ • cutColumn B.N B.ε (B.len 0) y) (B.len t)) x) ((B.mat (B.symF t) *ᵥ (U (k + θ • cutColumn B.N B.ε (B.len 0) y) t *ᵥ dir B y)) x) θ := by
  let L : B.Fld →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : TorusSite B.N => ℝ) x).comp ((B.d t)⁻¹ • (Matrix.toLin' (B.mat (B.symF t))).toContinuousLinearMap)
  refine (L.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_solution H hw hV hU ht k y θ)).congr_deriv ?_
  change ((B.d t)⁻¹ • (B.mat (B.symF t) *ᵥ (B.d t • _))) x = _
  rw [Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ (LowerKernel.d_pos H.ε_pos H.ε_le H.r_pos t).ne', one_smul]

/-- **One step.** -/
theorem step_one (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last) (k : B.Fld)
    (y x : TorusSite B.N) {s : ℝ} (hs : 0 ≤ s) :
    |B.u t (V (k + s • cutColumn B.N B.ε (B.len 0) y) (B.len t)) x - B.u t (V k (B.len t)) x| ≤ s * (E ^ 3 * B.lZero (x - y)) := by
  have hE := one_pos.trans_le H.one_le
  obtain ⟨U, hU⟩ := exists_flows H hV
  have h := abs_le_of_deriv hs (hasDerivAt_u H hw hV hU ht k y x) (C := E ^ 3 * B.lZero (x - y)) fun θ =>
    (H.fker t ht htl _ _ (((slow_lZero H.ε_pos H.ε_le H.r_pos y).mono H.r_pos).const_mul (by positivity)) (fun a => flow_dir H hV hU ht htl _ y a) x).trans_eq (by ring)
  rwa [zero_smul, add_zero] at h

/-- **Two steps.** -/
theorem step_two (H : PathBounds B E) (hw : ∀ x, Continuous (w x)) (hV : ∀ k, IsChainPath B.N B.ε B.g B.lam (B.len 0) w k (V k)) {t : ℝ} (ht : 0 ≤ t) (htl : t ≤ B.last) (k : B.Fld)
    (y y' x : TorusSite B.N) {s s' : ℝ} (hs : 0 ≤ s) (hs' : 0 < s') :
    |(B.u t (V (k + s • cutColumn B.N B.ε (B.len 0) y + s' • cutColumn B.N B.ε (B.len 0) y') (B.len t)) x - B.u t (V (k + s • cutColumn B.N B.ε (B.len 0) y) (B.len t)) x) -
      (B.u t (V (k + s' • cutColumn B.N B.ε (B.len 0) y') (B.len t)) x - B.u t (V k (B.len t)) x)| ≤ s * (s' * (2 * E ^ 9 * B.r₀ ^ ((3 - B.α) / 2) * (B.lZero (x - y) * B.lZero (x - y')))) := by
  have hE := one_pos.trans_le H.one_le
  have hr := H.r_pos
  obtain ⟨U, hU⟩ := exists_flows H hV
  have hd (θ : ℝ) := (hasDerivAt_u H hw hV hU ht (k + s' • cutColumn B.N B.ε (B.len 0) y') y x θ).sub (hasDerivAt_u H hw hV hU ht k y x θ)
  have h := abs_le_of_deriv hs hd (C := s' * (2 * E ^ 9 * B.r₀ ^ ((3 - B.α) / 2) * (B.lZero (x - y) * B.lZero (x - y')))) fun θ => by
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, ← Matrix.sub_mulVec, add_right_comm k]
    refine (H.fker t ht htl _ _ (((slow_lZero H.ε_pos H.ε_le hr y).mul (slow_lZero H.ε_pos H.ε_le hr y')).const_mul (c := 2 * E ^ 8 * B.r₀ ^ ((3 - B.α) / 2) * s') (by positivity))
      (fun a => flow_sub H hw hV hU ht htl (k + θ • cutColumn B.N B.ε (B.len 0) y) y y' a hs') x).trans_eq (by ring)
  simp only [Pi.sub_apply, zero_smul, add_zero] at h
  rw [add_right_comm k, sub_right_comm]
  refine (congrArg abs ?_).trans_le h
  ring

end Phi44Eps.Proofs.CoarseDeriv
