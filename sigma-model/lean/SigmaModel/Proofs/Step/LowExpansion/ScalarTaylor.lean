module

public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra
public import SigmaModel.Proofs.Step.LowExpansion.TaylorProduct

/-! Identification of evaluated formal scalar coefficients with ordinary Taylor coefficients
in LowExpansionParts (L1926, L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical
open scoped Topology

variable {X X' : Type} {n r : ℕ} {φ : Leg X X' → Amb n}

/-- The literal Taylor coefficients of a scalar function, through the required order. -/
structure TaylorRealization (φ : Leg X X' → Amb n) (r : ℕ)
    (f : ℝ → ℝ) (F : Formal X X') : Prop where
  smooth : ContDiffAt ℝ r f 0
  coeff : ∀ j ≤ r, (PowerSeries.coeff j F).HasEval φ ∧
    (PowerSeries.coeff j F).eval φ = (j.factorial : ℝ)⁻¹ * iteratedDeriv j f 0

namespace TaylorRealization

variable {f h : ℝ → ℝ} {F H : Formal X X'}

theorem congr (hf : TaylorRealization φ r f F) (he : f =ᶠ[𝓝 0] h) :
    TaylorRealization φ r h F := by
  refine ⟨hf.smooth.congr_of_eventuallyEq he.symm, fun j hj => ?_⟩
  obtain ⟨hs, he'⟩ := hf.coeff j hj
  exact ⟨hs, he'.trans (congrArg ((j.factorial : ℝ)⁻¹ * ·) (he.iteratedDeriv_eq j))⟩

theorem add (hf : TaylorRealization φ r f F) (hh : TaylorRealization φ r h H) :
    TaylorRealization φ r (f + h) (F + H) := by
  refine ⟨hf.smooth.add hh.smooth, fun j hj => ?_⟩
  rw [map_add]
  obtain ⟨hfa, hfe⟩ := hf.coeff j hj
  obtain ⟨hha, hhe⟩ := hh.coeff j hj
  obtain ⟨ha, he⟩ := hasEval_add hfa hha
  refine ⟨ha, ?_⟩
  rw [he, hfe, hhe, iteratedDeriv_add (hf.smooth.of_le (by exact_mod_cast hj))
    (hh.smooth.of_le (by exact_mod_cast hj))]
  ring

theorem mul (hf : TaylorRealization φ r f F) (hh : TaylorRealization φ r h H) :
    TaylorRealization φ r (f * h) (F * H) := by
  refine ⟨hf.smooth.mul hh.smooth, fun j hj => ?_⟩
  rw [PowerSeries.coeff_mul]
  let S := Finset.antidiagonal j
  have ha (p : ℕ × ℕ) (hp : p ∈ S) :
      (PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 H).HasEval φ := by
    have he := Finset.mem_antidiagonal.mp hp
    exact hasEval_mul (hf.coeff p.1 (by omega)).1 (hh.coeff p.2 (by omega)).1
  obtain ⟨hs, he⟩ := hasEval_sum S
    (fun p => PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 H) ha
  refine ⟨hs, ?_⟩
  rw [he, taylor_product_coeff f h 0 j (hf.smooth.of_le (by exact_mod_cast hj))
    (hh.smooth.of_le (by exact_mod_cast hj))]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := Finset.mem_antidiagonal.mp hp
  obtain ⟨hfa, hfe⟩ := hf.coeff p.1 (by omega)
  obtain ⟨hha, hhe⟩ := hh.coeff p.2 (by omega)
  rw [gramEval_mul hfa hha, hfe, hhe]

theorem smul (hf : TaylorRealization φ r f F) (a : ℝ) :
    TaylorRealization φ r (fun t => a • f t) (a • F) := by
  refine ⟨hf.smooth.const_smul a, fun j hj => ?_⟩
  rw [PowerSeries.coeff_smul]
  obtain ⟨ha, he⟩ := hf.coeff j hj
  obtain ⟨hs, hse⟩ := hasEval_smul a ha
  refine ⟨hs, ?_⟩
  change _ = (j.factorial : ℝ)⁻¹ * iteratedDeriv j (a • f) 0
  rw [hse, he, iteratedDeriv_const_smul_field]
  simp only [smul_eq_mul]
  ring

theorem sub (hf : TaylorRealization φ r f F) (hh : TaylorRealization φ r h H) :
    TaylorRealization φ r (f - h) (F - H) := by
  have he : f - h = f + (fun t => (-1 : ℝ) • h t) := by
    funext t
    simp [sub_eq_add_neg]
  rw [he, sub_eq_add_neg, ← neg_one_smul ℝ H]
  exact hf.add (hh.smul (-1))

theorem constant (F : Gram X X') (hF : F.HasEval φ) :
    TaylorRealization φ r (fun _ => F.eval φ) (PowerSeries.C F) := by
  refine ⟨contDiffAt_const, fun j _ => ?_⟩
  cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_C]
    exact ⟨hF, by simp⟩
  | succ j =>
    simpa [PowerSeries.coeff_succ_C, iteratedDeriv_const] using (hasEval_C (φ := φ) 0)

theorem zero : TaylorRealization φ r 0 0 := by
  have h := hasEval_C (φ := φ) 0
  have he : Gram.eval (0 : Gram X X') φ = 0 := by simpa using h.2
  change TaylorRealization φ r (fun _ => 0) 0
  have h' := constant (r := r) (0 : Gram X X') (by simpa using h.1)
  rw [he, map_zero] at h'
  exact h'

theorem one : TaylorRealization φ r 1 1 := by
  have h := hasEval_C (φ := φ) 1
  have h' := constant (r := r) (1 : Gram X X') (by simpa using h.1)
  have he : Gram.eval (1 : Gram X X') φ = 1 := by simpa using h.2
  change TaylorRealization φ r (fun _ => 1) 1
  simpa only [he, map_one] using h'

theorem parameter : TaylorRealization φ r (fun t => t) (formalG : Formal X X') := by
  refine ⟨contDiffAt_id, fun j _ => ?_⟩
  by_cases hj : j = 1
  · subst j
    simpa [formalG, iteratedDeriv_fun_id_zero] using (hasEval_C (φ := φ) 1)
  · simpa [formalG, PowerSeries.coeff_X, hj, iteratedDeriv_fun_id_zero] using
      (hasEval_C (φ := φ) 0)

theorem pow (hf : TaylorRealization φ r f F) (k : ℕ) :
    TaylorRealization φ r (f ^ k) (F ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (one (φ := φ) (r := r))
  | succ k ih => simpa only [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (F : ι → Formal X X')
    (h : ∀ i ∈ S, TaylorRealization φ r (f i) (F i)) :
    TaylorRealization φ r (∑ i ∈ S, f i) (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (φ := φ) (r := r))
  | insert i S hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end TaylorRealization

/-- Coefficientwise summation on an expression of finite support is literal finite addition. -/
theorem formalSum_eq_finset {ι : Type*} (F : ι → Formal X X') (S : Finset ι)
    (hF : ∀ i ∉ S, F i = 0) : formalSum F = ∑ i ∈ S, F i := by
  apply PowerSeries.ext
  intro j
  apply MvPowerSeries.ext
  intro m
  rw [formalSum, PowerSeries.coeff_mk]
  simp only [map_sum]
  change (∑' i, MvPowerSeries.coeff m (PowerSeries.coeff j (F i))) = _
  exact tsum_eq_sum fun i hi => by simp [hF i hi]

namespace TaylorRealization

theorem finiteSum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (F : ι → Formal X X')
    (h : ∀ i ∈ S, TaylorRealization φ r (f i) (F i)) (hz : ∀ i ∉ S, F i = 0) :
    TaylorRealization φ r (∑ i ∈ S, f i) (formalSum F) := by
  rw [formalSum_eq_finset F S hz]
  exact sum S f F h

end TaylorRealization

end SigmaModel.LowExpansionAux
