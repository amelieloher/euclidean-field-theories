module

public import Phi44Eps.Statements.S20.GainStatements
public import Phi44Eps.Proofs.S20.Free.PathIntegral
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.S20.Kernels.Calculus
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Tangent.Expansion
import Phi44Eps.Proofs.S9.ChainEquation.Drift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The solution of the equation of the free chain

Paper `paper/phi44eps.tex`, the paragraph "The free chain" (line 8957): "The propagator of the drift from `s` to `t` is `(A+D_t)(A+D_s)⁻¹`." The drift is linear with the matrix
`M_t = α d_t e^{r_t²Δ} G_t⁰`, and `∂_t (A+D_t) = M_t (A+D_t)`, `∂_t G_t⁰ = -G_t⁰ M_t`. So a solution of `y' = M y + F` satisfies `G_t⁰ y_t = G_0⁰ y_0 + ∫₀ᵗ G_s⁰ F_s ds` (`variation`). Along a
continuous path `p` the free chain is `p_t + (A+D_t) ∫₀ᵗ G_s⁰ F_s ds` with the defect `F_s = M_s p_s - α d_s e^{r_s²Δ} m_s(p_s)` (`isFreeChain_iff`).
-/

public section

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.LowerFree

open ChainEquation LowerTangent

variable {B : LowerBlock}

/-! ### The matrices -/

/-- The symbol of `A + D_t`, the inverse of `G_t⁰`. -/
@[expose] noncomputable def symW (B : LowerBlock) (t X : ℝ) : ℝ := B.symA X + B.symD t X

/-- The symbol of the matrix `M_t = α d_t e^{r_t²Δ} G_t⁰` of the linear drift. -/
@[expose] noncomputable def symM (B : LowerBlock) (t X : ℝ) : ℝ := B.α * B.d t * (B.symHeat t X * B.symG t X)

theorem mat_apply (S : ℝ → ℝ) (x y : TorusSite B.N) : B.mat S x y = B.op S (x - y) := by rw [LowerBlock.mat, Matrix.circulant_apply]

theorem mat_transpose (S : ℝ → ℝ) : (B.mat S)ᵀ = B.mat S := by
  ext x y
  rw [Matrix.transpose_apply, mat_apply, mat_apply, ← neg_sub x y]
  exact LowerKernel.torusLaplaceKernel_neg S _

theorem mat_mulVec_mulVec (S T : ℝ → ℝ) (v : B.Fld) : B.mat S *ᵥ (B.mat T *ᵥ v) = B.mat (S * T) *ᵥ v := by rw [Matrix.mulVec_mulVec, mat_mul]

theorem mat_const_mul (c : ℝ) (S : ℝ → ℝ) : B.mat (fun X => c * S X) = c • B.mat S := by
  ext x y
  rw [Matrix.smul_apply, mat_apply, mat_apply, LowerKernel.op_const_mul, smul_eq_mul]

theorem hasDerivAt_mat {S : ℝ → ℝ → ℝ} {S' : ℝ → ℝ} {t : ℝ} (h : ∀ X, 0 ≤ X → HasDerivAt (fun τ => S τ X) (S' X) t) (x y : TorusSite B.N) :
    HasDerivAt (fun τ => B.mat (S τ) x y) (B.mat S' x y) t := LowerKernel.hasDerivAt_torusLaplaceKernel h (x - y)

theorem continuous_mat {S : ℝ → ℝ → ℝ} (hS : ∀ X, 0 ≤ X → Continuous fun τ => S τ X) (x y : TorusSite B.N) : Continuous fun τ => B.mat (S τ) x y := by
  simp only [LowerBlock.mat, Matrix.circulant_apply, LowerBlock.op, torusLaplaceKernel]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hS _ (Fourier.lapSymbol_nonneg _)).mul continuous_const)

theorem continuous_symHeat (B : LowerBlock) (X : ℝ) : Continuous fun τ => B.symHeat τ X := by
  unfold LowerBlock.symHeat LowerBlock.len
  fun_prop

section Symbols

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)

include hε hε1 hr

theorem continuous_d : Continuous B.d := continuous_iff_continuousAt.2 fun τ => (LowerKernel.hasDerivAt_d hε hε1 hr τ).continuousAt

theorem continuous_symG {X : ℝ} (hX : 0 ≤ X) : Continuous fun τ => B.symG τ X := continuous_iff_continuousAt.2 fun τ => (LowerKernel.hasDerivAt_symG hε hε1 hr τ hX).continuousAt

theorem continuous_symM {X : ℝ} (hX : 0 ≤ X) : Continuous fun τ => symM B τ X :=
  (continuous_const.mul (continuous_d hε hε1 hr)).mul ((continuous_symHeat B X).mul (continuous_symG hε hε1 hr hX))

theorem symG_mul_symW (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : B.symG t X * symW B t X = 1 := LowerKernel.symG_mul_den hε hε1 hr t hX

theorem mat_symW_mul_symG (t : ℝ) : B.mat (symW B t * B.symG t) = 1 :=
  (mat_congr fun X hX => by rw [Pi.mul_apply, mul_comm, symG_mul_symW hε hε1 hr t hX]).trans mat_one

theorem hasDerivAt_symW (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : HasDerivAt (fun t => symW B t X) ((symM B t * symW B t) X) t := by
  refine ((LowerKernel.hasDerivAt_symD hε hε1 hr t hX).const_add (B.symA X)).congr_deriv ?_
  have h := symG_mul_symW hε hε1 hr t hX
  rw [Pi.mul_apply, symM]
  linear_combination (-(B.α * B.d t * B.symHeat t X)) * h

theorem hasDerivAt_symG' (t : ℝ) {X : ℝ} (hX : 0 ≤ X) : HasDerivAt (fun t => B.symG t X) (-1 * (B.symG t * symM B t) X) t := by
  refine (LowerKernel.hasDerivAt_symG hε hε1 hr t hX).congr_deriv ?_
  rw [Pi.mul_apply, symM]
  ring

/-- `∂_t G_t⁰ = -G_t⁰ M_t` for matrices. -/
theorem hasDerivAt_matG (t : ℝ) (x y : TorusSite B.N) : HasDerivAt (fun t => B.mat (B.symG t) x y) ((-B.mat (B.symG t * symM B t)) x y) t := by
  refine (hasDerivAt_mat (fun X hX => hasDerivAt_symG' hε hε1 hr t hX) x y).congr_deriv ?_
  rw [mat_const_mul, neg_one_smul]

/-- `∂_t (A + D_t) = M_t (A + D_t)` for matrices. -/
theorem hasDerivAt_matW (t : ℝ) (x y : TorusSite B.N) : HasDerivAt (fun t => B.mat (symW B t) x y) (B.mat (symM B t * symW B t) x y) t :=
  hasDerivAt_mat (fun _ hX => hasDerivAt_symW hε hε1 hr t hX) x y

theorem continuous_matG (x y : TorusSite B.N) : Continuous fun τ => B.mat (B.symG τ) x y := continuous_mat (fun _ hX => continuous_symG hε hε1 hr hX) x y

theorem continuous_matM (x y : TorusSite B.N) : Continuous fun τ => B.mat (symM B τ) x y := continuous_mat (fun _ hX => continuous_symM hε hε1 hr hX) x y

/-- **Variation of constants**: if `y' = M y + F` for `t ≥ 0`, then `G_t⁰ y_t = G_0⁰ y_0 + ∫₀ᵗ G_s⁰ F_s ds`. -/
theorem variation {y F : ℝ → B.Fld} (hF : Continuous F) (hy : ∀ t, 0 ≤ t → ∀ x, HasDerivAt (fun t => y t x) ((B.mat (symM B t) *ᵥ y t) x + F t x) t) {t : ℝ} (ht : 0 ≤ t)
    (x : TorusSite B.N) : (B.mat (B.symG t) *ᵥ y t) x = (B.mat (B.symG 0) *ᵥ y 0) x + ∫ s in (0 : ℝ)..t, (B.mat (B.symG s) *ᵥ F s) x := by
  have hd (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun t => (B.mat (B.symG t) *ᵥ y t) x) ((B.mat (B.symG s) *ᵥ F s) x) s := by
    rw [uIcc_of_le ht] at hs
    refine (hasDerivAt_mulVec (v' := B.mat (symM B s) *ᵥ y s + F s) (hasDerivAt_matG hε hε1 hr s) (hy s hs.1) x).congr_deriv ?_
    rw [Matrix.mulVec_add, mat_mulVec_mulVec, Matrix.neg_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  have hc : Continuous fun s => (B.mat (B.symG s) *ᵥ F s) x := (continuous_apply x).comp (continuous_mulVec (continuous_matG hε hε1 hr) hF)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  ring

/-- The matrix `A + D_t` undoes `G_t⁰`. -/
theorem symW_mulVec_symG (t : ℝ) (v : B.Fld) : B.mat (symW B t) *ᵥ (B.mat (B.symG t) *ᵥ v) = v := by
  rw [mat_mulVec_mulVec, mat_symW_mul_symG hε hε1 hr, Matrix.one_mulVec]

end Symbols

/-! ### The equation -/

/-- The drift of the chain at the level `t`, `α d_t e^{r_t²Δ} m_t(k)`. -/
@[expose] noncomputable def drift (B : LowerBlock) (t : ℝ) (k : B.Fld) : B.Fld := chainDrift B.N B.ε B.g B.lam (B.len t) k

theorem drift_eq (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : drift B t k x = B.α * B.d t * (B.mat (B.symHeat t) *ᵥ fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len t) k)) x := by
  have h1 (z : TorusSite B.N) : B.op (B.symHeat t) z = torusSmoothingKernel B.N (B.len t) z := by
    simp only [LowerBlock.op, torusSmoothingKernel, torusHeatKernel]
    congr 1
    funext X
    rw [LowerBlock.symHeat, neg_mul]
  simp only [drift, chainDrift, Matrix.mulVec, dotProduct, mat_apply, h1]
  rfl

theorem continuous_drift_path (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀) {p : ℝ → B.Fld} (hp : Continuous p) : Continuous fun t => drift B t (p t) :=
  (continuous_drift hε.le hε1 hg hr).comp (continuous_id.prodMk hp)

theorem matM_mulVec (t : ℝ) (v : B.Fld) (x : TorusSite B.N) : (B.mat (symM B t) *ᵥ v) x = B.α * B.d t * (B.mat (B.symHeat t) *ᵥ (B.mat (B.symG t) *ᵥ v)) x := by
  rw [mat_mulVec_mulVec, show symM B t = fun X => B.α * B.d t * (B.symHeat t * B.symG t) X from rfl, mat_const_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The integrand of the equation of the free chain. -/
theorem integrand_eq (t : ℝ) (v k : B.Fld) (x : TorusSite B.N) :
    B.α * B.d t * (B.mat (B.symHeat t) *ᵥ (B.mat (B.symG t) *ᵥ v - fieldMean (torusCutLaw B.N B.ε B.g B.lam (B.len t) k))) x = (B.mat (symM B t) *ᵥ v) x - drift B t k x := by
  rw [Matrix.mulVec_sub, Pi.sub_apply, mul_sub, ← drift_eq, ← matM_mulVec]

/-- The defect `F_t = M_t p_t - α d_t e^{r_t²Δ} m_t(p_t)`: the difference of the two drifts. -/
@[expose] noncomputable def defect (B : LowerBlock) (p : ℝ → B.Fld) (t : ℝ) : B.Fld := B.mat (symM B t) *ᵥ p t - drift B t (p t)

/-- A path on `t ≥ 0`, extended by a constant. -/
theorem continuous_extend {p : ℝ → B.Fld} (hp : ContinuousOn p (Ici 0)) : Continuous fun t : ℝ => p (max t 0) :=
  hp.comp_continuous (by fun_prop) fun t => le_max_right t 0

theorem isFreeChain_iff' {p q : ℝ → B.Fld} : B.IsFreeChain p q ↔ ContinuousOn q (Ici 0) ∧ ∀ t, 0 ≤ t → ∀ x, q t x = p t x + ∫ τ in (0 : ℝ)..t, ((B.mat (symM B τ) *ᵥ q τ) x - drift B τ (p τ) x) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht x => (h2 t ht x).trans (by simp only [integrand_eq])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht x => (h2 t ht x).trans (by simp only [integrand_eq])⟩

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hg : IsFerroParam B.g (-B.lam)) (hr : 0 < B.r₀)

include hε hε1 hg hr

theorem continuous_defect {p : ℝ → B.Fld} (hp : Continuous p) : Continuous (defect B p) :=
  (continuous_mulVec (continuous_matM hε hε1 hr) hp).sub (continuous_drift_path hε hε1 hg hr hp)

/-- **The free chain along a path**: `q_t = p_t + (A + D_t) ∫₀ᵗ G_s⁰ F_s ds`. -/
theorem freeChain_formula {p q : ℝ → B.Fld} (hp : ContinuousOn p (Ici 0)) (hq : B.IsFreeChain p q) {t : ℝ} (ht : 0 ≤ t) :
    q t = p t + B.mat (symW B t) *ᵥ fun x => ∫ s in (0 : ℝ)..t, (B.mat (B.symG s) *ᵥ defect B p s) x := by
  obtain ⟨hqc, he⟩ := isFreeChain_iff'.1 hq
  have hp' := continuous_extend hp
  have hq' := continuous_extend hqc
  let δ : ℝ → B.Fld := fun t x => ∫ τ in (0 : ℝ)..t, ((B.mat (symM B τ) *ᵥ q (max τ 0)) x - drift B τ (p (max τ 0)) x)
  have hδq {t : ℝ} (ht : 0 ≤ t) : q t = p t + δ t := by
    funext x
    rw [he t ht x, Pi.add_apply]
    congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht] at hτ
    simp only [max_eq_left hτ.1]
  have hc : Continuous fun τ => B.mat (symM B τ) *ᵥ q (max τ 0) - drift B τ (p (max τ 0)) := (continuous_mulVec (continuous_matM hε hε1 hr) hq').sub (continuous_drift_path hε hε1 hg hr hp')
  have h1 (t : ℝ) (ht : 0 ≤ t) (x : TorusSite B.N) : HasDerivAt (fun t => δ t x) ((B.mat (symM B t) *ᵥ δ t) x + defect B (fun τ => p (max τ 0)) t x) t := by
    refine (hasDerivAt_primitive ((continuous_apply x).comp hc) 0 t).congr_deriv ?_
    simp only [Function.comp_apply, defect, Pi.sub_apply, max_eq_left ht, hδq ht, Matrix.mulVec_add, Pi.add_apply]
    ring
  have h2 : B.mat (B.symG t) *ᵥ δ t = fun x => ∫ s in (0 : ℝ)..t, (B.mat (B.symG s) *ᵥ defect B p s) x := by
    funext x
    have h0 : δ 0 = 0 := funext fun x => intervalIntegral.integral_same
    rw [variation hε hε1 hr (continuous_defect hε hε1 hg hr hp') h1 ht x, h0, Matrix.mulVec_zero, Pi.zero_apply, zero_add]
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [uIcc_of_le ht] at hτ
    simp only [defect, max_eq_left hτ.1]
  rw [← h2, symW_mulVec_symG hε hε1 hr, hδq ht]

/-- **Existence of the free chain.** -/
theorem exists_freeChain {p : ℝ → B.Fld} (hp : ContinuousOn p (Ici 0)) : ∃ q, B.IsFreeChain p q := by
  have hp' := continuous_extend hp
  set F := defect B fun τ => p (max τ 0) with hF
  have hFc : Continuous F := continuous_defect hε hε1 hg hr hp'
  have hGF : Continuous fun s => B.mat (B.symG s) *ᵥ F s := continuous_mulVec (continuous_matG hε hε1 hr) hFc
  let J : ℝ → B.Fld := fun t x => ∫ s in (0 : ℝ)..t, (B.mat (B.symG s) *ᵥ F s) x
  let δ : ℝ → B.Fld := fun t => B.mat (symW B t) *ᵥ J t
  have hδ (t : ℝ) (x : TorusSite B.N) : HasDerivAt (fun t => δ t x) ((B.mat (symM B t) *ᵥ δ t + F t) x) t := by
    refine (hasDerivAt_mulVec (v := J) (v' := B.mat (B.symG t) *ᵥ F t) (hasDerivAt_matW hε hε1 hr t) (fun y => hasDerivAt_primitive ((continuous_apply y).comp hGF) 0 t) x).congr_deriv ?_
    rw [symW_mulVec_symG hε hε1 hr, ← mat_mulVec_mulVec]
  have hδc : Continuous δ := continuous_pi fun x => continuous_iff_continuousAt.2 fun t => (hδ t x).continuousAt
  refine ⟨fun t => p t + δ t, isFreeChain_iff'.2 ⟨hp.add hδc.continuousOn, fun t ht x => ?_⟩⟩
  have hc : Continuous fun t => (B.mat (symM B t) *ᵥ δ t + F t) x := (continuous_apply x).comp ((continuous_mulVec (continuous_matM hε hε1 hr) hδc).add hFc)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hδ s x) (hc.intervalIntegrable 0 t)
  have h0 : δ 0 x = 0 := by
    have : J 0 = 0 := funext fun x => intervalIntegral.integral_same
    simp only [δ, this, Matrix.mulVec_zero, Pi.zero_apply]
  rw [h0, sub_zero] at h1
  rw [Pi.add_apply, ← h1]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le ht] at hτ
  simp only [hF, defect, max_eq_left hτ.1, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply]
  ring

/-- **The free chain and the noise.** If `p_t = k + ∫₀ᵗ α d e^{r²Δ} m(p) ds + ∫₀ᵗ σ dβ`, then `q_t = (A + D_t) (G_0⁰ k + ∫₀ᵗ G_s⁰ σ_s dβ_s)`. -/
theorem freeChain_noise {p q : ℝ → B.Fld} (hp : ContinuousOn p (Ici 0)) (hq : B.IsFreeChain p q) {k : B.Fld} {σ : ℝ → B.Mat} (hσ : ∀ x y, ContDiff ℝ 1 fun t => σ t x y) {β : ℝ → B.Fld}
    (hβ : Continuous β) (he : ∀ t, 0 ≤ t → ∀ x, p t x = k x + (∫ s in (0 : ℝ)..t, drift B s (p s) x) + pathIntegral σ β t x) {t : ℝ} (ht : 0 ≤ t) :
    q t = B.mat (symW B t) *ᵥ (B.mat (B.symG 0) *ᵥ k + pathIntegral (fun t => B.mat (B.symG t) * σ t) β t) := by
  obtain ⟨hqc, hqe⟩ := isFreeChain_iff'.1 hq
  have hp' := continuous_extend hp
  have hq' := continuous_extend hqc
  have hMq : Continuous fun τ => B.mat (symM B τ) *ᵥ q (max τ 0) := continuous_mulVec (continuous_matM hε hε1 hr) hq'
  set n : ℝ → B.Fld := pathIntegral σ β with hn
  have hnc : Continuous n := continuous_pathIntegral hσ hβ
  let y : ℝ → B.Fld := fun t x => k x + ∫ τ in (0 : ℝ)..t, (B.mat (symM B τ) *ᵥ q (max τ 0)) x
  have hyq {t : ℝ} (ht : 0 ≤ t) : q t = y t + n t := by
    funext x
    have h1 : ∫ τ in (0 : ℝ)..t, ((B.mat (symM B τ) *ᵥ q τ) x - drift B τ (p τ) x) =
        (∫ τ in (0 : ℝ)..t, (B.mat (symM B τ) *ᵥ q (max τ 0)) x) - ∫ τ in (0 : ℝ)..t, drift B τ (p τ) x := by
      have e1 : ∫ τ in (0 : ℝ)..t, drift B τ (p τ) x = ∫ τ in (0 : ℝ)..t, drift B τ (p (max τ 0)) x := intervalIntegral.integral_congr fun τ hτ => by
        rw [uIcc_of_le ht] at hτ
        simp only [max_eq_left hτ.1]
      have i1 : IntervalIntegrable (fun τ => (B.mat (symM B τ) *ᵥ q (max τ 0)) x) volume 0 t := ((continuous_apply x).comp hMq).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun τ => drift B τ (p (max τ 0)) x) volume 0 t := ((continuous_apply x).comp (continuous_drift_path hε hε1 hg hr hp')).intervalIntegrable _ _
      rw [e1, ← intervalIntegral.integral_sub i1 i2]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le ht] at hτ
      simp only [max_eq_left hτ.1]
    rw [hqe t ht x, h1, he t ht x, Pi.add_apply]
    ring
  have h1 (t : ℝ) (ht : 0 ≤ t) (x : TorusSite B.N) : HasDerivAt (fun t => y t x) ((B.mat (symM B t) *ᵥ y t) x + (B.mat (symM B t) *ᵥ n t) x) t := by
    refine ((hasDerivAt_primitive ((continuous_apply x).comp hMq) 0 t).const_add (k x)).congr_deriv ?_
    simp only [Function.comp_apply, max_eq_left ht, hyq ht, Matrix.mulVec_add, Pi.add_apply]
  have hd (t : ℝ) (x y : TorusSite B.N) : HasDerivAt (fun t => σ t x y) (deriv (fun s => σ s x y) t) t := ((hσ x y).differentiable one_ne_zero t).hasDerivAt
  have hG' (x y : TorusSite B.N) : Continuous fun t => (-B.mat (B.symG t * symM B t)) x y :=
    (continuous_mat (fun X hX => (continuous_symG hε hε1 hr hX).mul (continuous_symM hε hε1 hr hX)) x y).neg
  have h2 : B.mat (B.symG t) *ᵥ q t = B.mat (B.symG 0) *ᵥ k + pathIntegral (fun t => B.mat (B.symG t) * σ t) β t := by
    funext x
    have h0 : y 0 = k := funext fun x => by simp [y]
    have h3 := variation hε hε1 hr (continuous_mulVec (continuous_matM hε hε1 hr) hnc) h1 ht x
    rw [h0] at h3
    rw [Pi.add_apply, ← pathIntegral_assoc (c' := fun t => -B.mat (B.symG t * symM B t)) (σ' := fun t => Matrix.of fun x y => deriv (fun s => σ s x y) t) (hasDerivAt_matG hε hε1 hr) hG' hd
      (fun x y => (hσ x y).continuous_deriv le_rfl) hβ t x, pathIntegral_eq_mulVec (hasDerivAt_matG hε hε1 hr) hG' hnc, hyq ht, Matrix.mulVec_add, Pi.add_apply, h3]
    simp only [mat_mulVec_mulVec, Matrix.neg_mulVec, Pi.neg_apply, intervalIntegral.integral_neg]
    ring
  rw [← h2, symW_mulVec_symG hε hε1 hr]

end Phi44Eps.Proofs.LowerFree
