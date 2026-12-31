module

public import Phi44.Defs.S7b.ConditionalLaw
import Phi44.Proofs.S7b.Mix.Calculus
import Phi44.Proofs.S7b.Mix.Reference
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Gibbs.Moments
import Phi44.Proofs.S7b.HsBl.Scalar
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The third derivatives in the Taylor estimate of Proposition 7.9,
paper line 1277, using the admissible-energy bound at line 850. -/

open Finset
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {N : ℕ} [NeZero N]

/-- The Hessian entries of a smooth potential agree with its second partials. -/
public theorem cond_hessian_entry {W : TorusField N → ℝ} (hW : ContDiff ℝ 2 W)
    (z : TorusField N) (i j : TorusSite N) :
    sitePartial i (sitePartial j W) z = hessian W z i j := by
  rw [gibbs_secondPartial hW, hessian, Matrix.of_apply, derivEntry, iteratedFDeriv_two_apply]
  rfl

/-- Differentiate a Hessian entry to obtain the third derivative entry. -/
private theorem cond_third_entry {W : TorusField N → ℝ} (hW : ContDiff ℝ ∞ W)
    (z : TorusField N) (i j x : TorusSite N) :
    derivEntry 3 W z ![i, j, x] = sitePartial i (fun q => hessian W q j x) z := by
  rw [derivEntry, (hW.differentiable_iteratedFDeriv (m := 2) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)) z).iteratedFDeriv_succ_apply_left']
  have he : Fin.tail (fun a => (Pi.single (![i, j, x] a) 1 : TorusField N)) =
      fun a => Pi.single (![j, x] a) 1 := by
    funext a
    fin_cases a <;> rfl
  rw [he]
  rfl

private theorem cond_third_same {G H : TorusField N → ℝ}
    (hG : ContDiff ℝ ∞ G) (hH : ContDiff ℝ ∞ H) (a : TorusField N)
    (h : ∀ z, hessian G z = hessian H (z + a)) (z : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntry 3 G z xs = derivEntry 3 H (z + a) xs := by
  have he : xs = ![xs 0, xs 1, xs 2] := by ext i; fin_cases i <;> rfl
  rw [he, cond_third_entry hG, cond_third_entry hH]
  simp only [h, sitePartial]
  exact congrArg (fun D : TorusField N →L[ℝ] ℝ => D (Pi.single (xs 0) 1))
    (fderiv_comp_add_right (𝕜 := ℝ) (f := fun q => hessian H q (xs 1) (xs 2)) (x := z) a)

private theorem cond_third_const_hessian {G : TorusField N → ℝ}
    (hG : ContDiff ℝ ∞ G) (A : Matrix (TorusSite N) (TorusSite N) ℝ)
    (h : ∀ z, hessian G z = A) (z : TorusField N) (xs : Fin 3 → TorusSite N) :
    derivEntry 3 G z xs = 0 := by
  have he : xs = ![xs 0, xs 1, xs 2] := by ext i; fin_cases i <;> rfl
  rw [he, cond_third_entry hG]
  simp only [h, sitePartial, fderiv_fun_const, Pi.zero_apply, zero_apply]

private theorem cond_component_third {b : ℕ} [NeZero b] {m : ℕ} {K : AdmConstants} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {G : TorusField N → ℝ} (h : IsMixtureComponent K b m N ε₀ G) :
    ContDiff ℝ ∞ G ∧ ∀ z xs, |derivEntry 3 G z xs| ≤ ε₀ * env K.ϱ' 1 xs := by
  have hn (xs : Fin 3 → TorusSite N) : 0 ≤ env K.ϱ' 1 xs :=
    sum_nonneg fun _ _ => by rw [Pi.one_apply, one_mul]; positivity
  cases h with
  | shifted H ε a f hε hH =>
    have hr := hH.1.2.1
    obtain ⟨hG, hh⟩ := mix_shifted_derivatives hr a f
    refine ⟨hG.contDiff, fun z xs => ?_⟩
    rw [cond_third_same hG.contDiff hr.1 a hh]
    obtain ⟨w, hw, hfield⟩ := hH.1.2.2.2 (z + a)
    refine (hfield.2.1 xs).trans ?_
    have hEnv : env K.ϱ' (fun y => √(w y)) xs ≤ env K.ϱ' 1 xs := by
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (by simpa only [Real.sqrt_one, Pi.one_apply] using Real.sqrt_le_sqrt (hw y).2)
        (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hEnv hH.1.1.1.le).trans (mul_le_mul_of_nonneg_right hε (hn xs))
  | quadratic H ε a _ hH =>
    obtain ⟨hG, hh⟩ := mix_quadratic_derivatives (mix_hessian_isSymm hH.1.2.1.1 a)
    exact ⟨hG.contDiff, fun z xs => by
      rw [cond_third_const_hessian hG.contDiff _ hh, abs_zero]
      exact mul_nonneg hε₀ (hn xs)⟩
  | reference ν t hν ht =>
    have hS := mix_refPrecision_isSymm (N := N) b m (lt_of_lt_of_le (by norm_num) hν.1) ht.1
    obtain ⟨hG, hh⟩ := mix_quadratic_derivatives hS
    exact ⟨hG.contDiff, fun z xs => by
      rw [cond_third_const_hessian hG.contDiff _ hh, abs_zero]
      exact mul_nonneg hε₀ (hn xs)⟩

private theorem cond_mixture_third {b : ℕ} [NeZero b] {m : ℕ} {K : AdmConstants} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {V : TorusField N → ℝ} (hV : ContDiff ℝ ∞ V)
    (h : IsMixture K b m N ε₀ V) (z : TorusField N) (xs : Fin 3 → TorusSite N) :
    |derivEntry 3 V z xs| ≤ ε₀ * env K.ϱ' 1 xs := by
  classical
  obtain ⟨a, ha⟩ := h
  rw [_root_.convexHull_eq] at ha
  obtain ⟨ι, S, w, G, hw, hsum, hG, hEq⟩ := ha
  have he : (fun z => V z + a) = fun z => ∑ i ∈ S, w i • G i z := by
    rw [Finset.centerMass, hsum, inv_one, one_smul] at hEq
    exact hEq.symm.trans (funext fun z => Finset.sum_apply z S (fun i => w i • G i))
  have hg (i) (hi : i ∈ S) := cond_component_third hε₀ (hG i hi)
  have he' : derivEntry 3 V z xs = ∑ i ∈ S, w i * derivEntry 3 (G i) z xs := by
    let d (F : TorusField N → ℝ) := derivEntry 3 F z xs
    have hc : d (fun z => V z + a) = d V := by
      simp only [d, derivEntry]
      rw [fun_iteratedFDeriv_add_apply (hV.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).contDiffAt contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, add_zero]
    change d V = _
    rw [← hc, he]
    simp only [d, derivEntry]
    rw [iteratedFDeriv_fun_sum_apply (fun i hi =>
      (((hg i hi).1.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).const_smul (w i)).contDiffAt),
      _root_.sum_apply]
    exact sum_congr rfl fun i hi => by
      rw [iteratedFDeriv_const_smul_apply' ((hg i hi).1.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).contDiffAt]
      rfl
  rw [he']
  calc
    _ ≤ ∑ i ∈ S, |w i * derivEntry 3 (G i) z xs| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, w i * (ε₀ * env K.ϱ' 1 xs) := sum_le_sum fun i hi => by
      rw [abs_mul, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left ((hg i hi).2 z xs) (hw i hi)
    _ = _ := by rw [← sum_mul, hsum, one_mul]

/-- The block quadratic has zero third derivative, so the mixture bound
also applies to the conditional potential. -/
public theorem cond_potential_third {b n : ℕ} [NeZero b] [NeZero n] {m : ℕ} {K : AdmConstants} {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀) {V : TorusField (b * n) → ℝ} (hV : ContDiff ℝ ∞ V)
    (h : IsMixture K b m (b * n) ε₀ V) (p : TorusField n) (z : TorusField (b * n))
    (i j x : TorusSite (b * n)) :
    |sitePartial i (sitePartial j (sitePartial x (conditionalPotential b V p))) z| ≤
      ε₀ * env K.ϱ' 1 ![i, j, x] := by
  obtain ⟨hWs, hW⟩ := ordFive_potential_hessian hV p
  have he {G : TorusField (b * n) → ℝ} (hG : ContDiff ℝ ∞ G) :
      sitePartial j (sitePartial x G) = fun q => hessian G q j x :=
    funext fun q => cond_hessian_entry (hG.of_le (by simp)) q j x
  rw [he hWs]
  simp only [hW, Matrix.add_apply]
  have hd : Differentiable ℝ (fun q => hessian V q j x) := by
    rw [← he hV]
    exact (HsBl.partial_contDiff (HsBl.partial_contDiff hV (m := ∞) (by simp) x)
      (m := ∞) (by simp) j).differentiable (by simp)
  have he' : sitePartial i (fun q => hessian V q j x + ((blockAvg b n)ᵀ * blockAvg b n) j x) z =
      sitePartial i (fun q => hessian V q j x) z :=
    congrArg (fun D : TorusField (b * n) →L[ℝ] ℝ => D (Pi.single i 1)) ((hd z).hasFDerivAt.add_const _).fderiv
  rw [he', ← cond_third_entry hV]
  exact cond_mixture_third hε₀ hV h z ![i, j, x]

end Phi44.Proofs
