module

public import Phi44Eps.Defs.S20.Trial
public import Phi44Eps.Proofs.S20.Chain.Path
public import Phi44Eps.Proofs.S20.Identity.Tame
import Phi44Eps.Proofs.S20.Kernels.Levels
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The cubic function as a function on the space of paths

Paper `paper/phi44eps.tex`, e.lower.psi (line 8710) and e.lower.k (line 8704). The observations of a block are read as an element `q` of `C([0,1])`; `evalAt t q` is its value at the length `r_t`. The map `q ↦ (t ↦ u_t(x))` is linear and
continuous to `C([0,K-1])`, which is an algebra, and `ψ(x)` is a continuous linear functional of the cube. So `ψ(x)` is in the class of functions that are differentiated twice (`isTame_psi`), and its derivative is the formula of
`∂ψ(x)` (`fderiv_psi`).
-/

public section

open MeasureTheory Set
open scoped Matrix

namespace Phi44Eps.Proofs.LowerIdentity

open LowerChainPath

/-- The point of `[0,1]` that belongs to the length `r_t` in `[r_{K-1}, r_{-1}]`. -/
@[expose] noncomputable def lev (B : LowerBlock) (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one ((B.len t - B.len B.last) / (B.len (-1) - B.len B.last))

/-- The value of a path at the level `t`. -/
@[expose] noncomputable def evalAt (B : LowerBlock) (t : ℝ) : C(unitInterval, TorusSite B.N → ℝ) →L[ℝ] B.Fld := ContinuousMap.evalCLM ℝ (lev B t)

variable {B : LowerBlock}

theorem evalAt_apply (t : ℝ) (q : C(unitInterval, TorusSite B.N → ℝ)) : evalAt B t q = q (lev B t) := rfl

theorem continuous_len (B : LowerBlock) : Continuous B.len := by
  unfold LowerBlock.len
  fun_prop

theorem continuous_lev (B : LowerBlock) : Continuous (lev B) := continuous_projIcc.comp (((continuous_len B).sub continuous_const).div_const _)

theorem continuous_evalAt : Continuous fun p : ℝ × C(unitInterval, TorusSite B.N → ℝ) => evalAt B p.1 p.2 := by
  simp only [evalAt_apply]
  exact continuous_eval.comp (continuous_snd.prodMk ((continuous_lev B).comp continuous_fst))

theorem last_nonneg (hε : 0 < B.ε) : 0 ≤ B.last := by
  have h : 1 ≤ B.K := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hε _)).ne'
  have h1 : (1 : ℝ) ≤ B.K := by exact_mod_cast h
  rw [LowerBlock.last]
  linarith

theorem one_le_last (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) : 1 ≤ B.last := by
  have h : (1 : ℝ) < B.ε ^ (-(1 / 2) : ℝ) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε (by linarith) (by norm_num)
  have h2 : 2 ≤ B.K := by
    have h3 : 1 < B.K := by
      rw [LowerBlock.K, Nat.lt_ceil]
      exact_mod_cast h
    exact h3
  have h1 : (2 : ℝ) ≤ B.K := by exact_mod_cast h2
  rw [LowerBlock.last]
  linarith

theorem seg_lev (hr : 0 < B.r₀) {t : ℝ} (ht : t ∈ Icc (-1) B.last) : seg (B.len B.last) (B.len (-1)) (lev B t) = B.len t := by
  have h1 : B.len B.last ≤ B.len t := LowerKernel.len_anti hr ht.2
  have h2 : B.len t ≤ B.len (-1) := LowerKernel.len_anti hr ht.1
  rcases (h1.trans h2).eq_or_lt with h | h
  · rw [seg, h, sub_self, mul_zero, add_zero]
    exact le_antisymm (h ▸ h1) h2
  · have h3 : 0 < B.len (-1) - B.len B.last := sub_pos.2 h
    have h4 : (B.len t - B.len B.last) / (B.len (-1) - B.len B.last) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 h1) h3.le, (div_le_one h3).2 (by linarith)⟩
    rw [lev, projIcc_of_mem zero_le_one h4, seg, div_mul_cancel₀ _ h3.ne', add_sub_cancel]

/-! ### Continuity in the level -/

theorem continuous_symF (hε : 0 ≤ B.ε) (X : ℝ) : Continuous fun t => B.symF t X := by
  have hb : Continuous bump := Real.smoothTransition.continuous.comp (by fun_prop : Continuous fun x : ℝ => 2 - x)
  have hY : Continuous fun t => (B.Ξ * B.len t) ^ 2 * X := ((continuous_const.mul (continuous_len B)).pow 2).mul continuous_const
  have hα : 0 ≤ alphaExp B.ε / 2 := by rw [alphaExp]; positivity
  unfold LowerBlock.symF cubicProfile
  exact ((Real.continuous_exp.comp (hY.rpow_const fun _ => Or.inr hα).neg).mul (continuous_const.sub (hb.comp (continuous_const.mul hY)))).mul (hb.comp (hY.div_const _))

variable (hε : 0 < B.ε) (hε1 : B.ε ≤ 1 / 5) (hr : 0 < B.r₀)
include hε hε1 hr

/-- The entries of `d_t⁻¹ f_t` are continuous in `t`. -/
theorem continuous_entry (x y : TorusSite B.N) : Continuous fun t => (B.d t)⁻¹ * B.mat (B.symF t) x y := by
  have h1 : Continuous B.d := continuous_iff_continuousAt.2 fun t => (LowerKernel.hasDerivAt_d hε hε1 hr t).continuousAt
  refine (h1.inv₀ fun t => (LowerKernel.d_pos hε hε1 hr t).ne').mul ?_
  simp only [LowerBlock.mat, Matrix.circulant_apply, LowerBlock.op, torusLaplaceKernel]
  exact continuous_const.mul (continuous_finsetSum _ fun k _ => (continuous_symF hε.le _).mul continuous_const)

omit hε hε1 hr in
theorem u_apply (t : ℝ) (k : B.Fld) (x : TorusSite B.N) : B.u t k x = ∑ y, (B.d t)⁻¹ * B.mat (B.symF t) x y * k y := by
  simp only [LowerBlock.u, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem continuous_u (x : TorusSite B.N) : Continuous fun p : ℝ × B.Fld => B.u p.1 p.2 x := by
  simp only [u_apply]
  exact continuous_finsetSum _ fun y _ => ((continuous_entry hε hε1 hr x y).comp continuous_fst).mul ((continuous_apply y).comp continuous_snd)

/-- `|u_t(x)| ≤ K ‖h_t‖` for the levels of a compact interval. -/
theorem exists_u_bound (a b : ℝ) (x : TorusSite B.N) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ k : B.Fld, |B.u t k x| ≤ K * ‖k‖ := by
  choose K hK using fun y => (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (continuous_entry hε hε1 hr x y).continuousOn
  refine ⟨∑ y, |K y|, Finset.sum_nonneg fun y _ => abs_nonneg _, fun t ht k => ?_⟩
  rw [u_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [abs_mul]
  exact mul_le_mul ((hK y t ht).trans (le_abs_self _)) (norm_le_pi_norm k y) (abs_nonneg _) (abs_nonneg _)

omit hε1 in
theorem continuous_sigma : Continuous B.σ := by
  have hΞ : 0 < B.Ξ := Real.rpow_pos_of_pos hε _
  unfold LowerBlock.σ
  exact (continuous_const.mul ((continuous_len B).rpow_const fun t => Or.inl (B.len_pos hr t).ne')).mul
    ((continuous_const.mul (continuous_len B)).rpow_const fun t => Or.inl (mul_pos hΞ (B.len_pos hr t)).ne')

/-! ### The two linear maps -/

/-- `q ↦ (t ↦ u_t(x))` as a linear map to `C([0,K-1])`. -/
private theorem exists_uPath (x : TorusSite B.N) :
    ∃ T : C(unitInterval, TorusSite B.N → ℝ) →L[ℝ] C(Icc 0 B.last, ℝ), ∀ q (t : Icc 0 B.last), T q t = B.u t (evalAt B t q) x := by
  obtain ⟨K, hK, h⟩ := exists_u_bound hε hε1 hr 0 B.last x
  have hadd (t : ℝ) (k k' : B.Fld) : B.u t (k + k') x = B.u t k x + B.u t k' x := by simp only [u_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsmul (t a : ℝ) (k : B.Fld) : B.u t (a • k) x = a * B.u t k x := by
    simp only [u_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  refine ⟨LinearMap.mkContinuous
    { toFun := fun q => ⟨fun t => B.u t (evalAt B t q) x, (continuous_u hε hε1 hr x).comp (continuous_subtype_val.prodMk (continuous_evalAt.comp (continuous_subtype_val.prodMk continuous_const)))⟩
      map_add' := fun q q' => ContinuousMap.ext fun t => by
        change B.u t (evalAt B t (q + q')) x = B.u t (evalAt B t q) x + B.u t (evalAt B t q') x
        rw [map_add, hadd]
      map_smul' := fun a q => ContinuousMap.ext fun t => by
        change B.u t (evalAt B t (a • q)) x = a * B.u t (evalAt B t q) x
        rw [map_smul, hsmul] } K fun q => ?_, fun q t => rfl⟩
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => (h t t.2 _).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [evalAt_apply]
  exact q.norm_coe_le_norm _

omit hε1 in
/-- `f ↦ ∫₀^{K-1} σ_t f(t) dt` as a linear functional on `C([0,K-1])`. -/
private theorem exists_integral : ∃ I : C(Icc 0 B.last, ℝ) →L[ℝ] ℝ, ∀ f, I f = ∫ t in (0 : ℝ)..B.last, B.σ t * f (projIcc 0 B.last (last_nonneg hε) t) := by
  have hl := last_nonneg (B := B) hε
  have hσ := continuous_sigma hε hr
  have hc (f : C(Icc 0 B.last, ℝ)) : Continuous fun t => B.σ t * f (projIcc 0 B.last hl t) := hσ.mul (f.continuous.comp continuous_projIcc)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0 : ℝ)..B.last, B.σ t * f (projIcc 0 B.last hl t)
      map_add' := fun f f' => by
        rw [← intervalIntegral.integral_add ((hc f).intervalIntegrable _ _) ((hc f').intervalIntegrable _ _)]
        simp only [ContinuousMap.add_apply, mul_add]
      map_smul' := fun a f => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp only [ContinuousMap.smul_apply, smul_eq_mul]
        ring } (∫ t in (0 : ℝ)..B.last, |B.σ t|) fun f => ?_, fun f => rfl⟩
  rw [← intervalIntegral.integral_mul_const]
  refine intervalIntegral.norm_integral_le_of_norm_le hl (.of_forall fun t _ => ?_) ((hσ.abs.mul continuous_const).intervalIntegrable _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (abs_nonneg _)

private theorem exists_psi (x : TorusSite B.N) : ∃ (T : C(unitInterval, TorusSite B.N → ℝ) →L[ℝ] C(Icc 0 B.last, ℝ)) (I : C(Icc 0 B.last, ℝ) →L[ℝ] ℝ),
    (∀ q, B.psi (fun t => evalAt B t q) x = -(1 / 3) * I (T q * T q * T q)) ∧
      ∀ q b, I (T q * T q * T b) = ∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (evalAt B t q) x ^ 2 * B.u t (evalAt B t b) x := by
  obtain ⟨T, hT⟩ := exists_uPath hε hε1 hr x
  obtain ⟨I, hI⟩ := exists_integral hε hr
  have hl := last_nonneg (B := B) hε
  have hp {t : ℝ} (ht : t ∈ uIcc 0 B.last) : (projIcc 0 B.last hl t : ℝ) = t := by
    rw [uIcc_of_le hl] at ht
    rw [projIcc_of_mem hl ht]
  refine ⟨T, I, fun q => ?_, fun q b => ?_⟩
  · rw [LowerBlock.psi, hI]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [ContinuousMap.mul_apply, hT, hp ht]
    ring
  · rw [hI]
    refine intervalIntegral.integral_congr fun t ht => ?_
    simp only [ContinuousMap.mul_apply, hT, hp ht]
    ring

/-- `ψ(x)` is in the class of functions that are differentiated twice, as a function on `C([0,1])`. -/
theorem isTame_psi (x : TorusSite B.N) : IsTame fun q : C(unitInterval, TorusSite B.N → ℝ) => B.psi (fun t => evalAt B t q) x := by
  obtain ⟨T, I, h, -⟩ := exists_psi hε hε1 hr x
  simp only [h]
  exact ((((isTame_clm T).mul (isTame_clm T)).mul (isTame_clm T)).clm_comp I).const_mul _

/-- The derivative of `ψ(x)` in the direction `b` is `-∫₀^{K-1} σ_t u_t(x)² (d_t⁻¹ f_t b_t)(x) dt`. -/
theorem fderiv_psi (x : TorusSite B.N) (q b : C(unitInterval, TorusSite B.N → ℝ)) :
    fderiv ℝ (fun q : C(unitInterval, TorusSite B.N → ℝ) => B.psi (fun t => evalAt B t q) x) q b =
      -∫ t in (0 : ℝ)..B.last, B.σ t * B.u t (evalAt B t q) x ^ 2 * B.u t (evalAt B t b) x := by
  obtain ⟨T, I, h, h'⟩ := exists_psi hε hε1 hr x
  simp only [h]
  have h1 := T.hasFDerivAt (x := q)
  have h2 := (I.hasFDerivAt.comp q ((h1.mul h1).mul h1)).const_mul (-(1 / 3))
  have h3 : fderiv ℝ (fun q => -(1 / 3) * I (T q * T q * T q)) q = _ := h2.fderiv
  rw [h3, ← h']
  refine Eq.trans (show _ = -(1 / 3) * I (T q * T q * T b + T q * (T q * T b + T q * T b)) from rfl) ?_
  rw [show T q * T q * T b + T q * (T q * T b + T q * T b) = (3 : ℝ) • (T q * T q * T b) by
    ext t
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring, map_smul, smul_eq_mul]
  ring

end Phi44Eps.Proofs.LowerIdentity
