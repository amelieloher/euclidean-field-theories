module

public import Phi44.Defs.S8a.Symbols
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Parameter derivatives of the covariance symbol

The alias denominators of paper line 596 are affine in stiffness and mass.
The formulas below implement the differentiation in line 1727.
-/

open Filter
open scoped Topology ContDiff

namespace Phi44.Proofs.Symbols

/-- The coefficient of stiffness in an alias denominator (paper line 596). -/
@[expose] public noncomputable def stiffness (s : ℕ) (q : Fin 4 → ℝ)
    (k : Fin 4 → Fin s) : ℝ :=
  (s : ℝ) ^ 2 * omegaSymbol (aliasMomentum s q k) /
    (1 - omegaSymbol (aliasMomentum s q k) / 64)

public theorem aliasA_affine (s : ℕ) (q : Fin 4 → ℝ) (k : Fin 4 → Fin s) (ν t : ℝ) :
    aliasA s ν t q k = ν * stiffness s q k + t := by
  unfold aliasA stiffness
  ring

variable {b : ℕ} [NeZero b] (m : ℕ) (q : Fin 4 → ℝ)


omit [NeZero b] in
private theorem affine_nu (k : (Fin 4 → Fin (b ^ m))) (ν t : ℝ) :
    HasDerivAt (fun u => aliasA (b ^ m) u t q k) (stiffness (b ^ m) q k) ν := by
  simpa only [aliasA_affine, id_eq, one_mul] using (((hasDerivAt_id ν).mul_const (stiffness (b ^ m) q k)).add_const t)

omit [NeZero b] in
private theorem affine_mass (k : (Fin 4 → Fin (b ^ m))) (ν t : ℝ) :
    HasDerivAt (fun u => aliasA (b ^ m) ν u q k) 1 t := by
  simpa only [aliasA_affine, id_eq] using ((hasDerivAt_id t).const_add (ν * stiffness (b ^ m) q k))

omit [NeZero b] in
public theorem smooth_aliasA (k : (Fin 4 → Fin (b ^ m))) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => aliasA (b ^ m) p.1 p.2 q k) := by
  simp only [aliasA_affine]
  fun_prop

omit [NeZero b] in
public theorem smooth_cov {ν t : ℝ} (h : ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) ν t q k ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => refSymbol b m p.1 p.2 q) (ν, t) := by
  have ha (k : (Fin 4 → Fin (b ^ m))) := (smooth_aliasA m q k).contDiffAt (x := (ν, t))
  exact contDiffAt_const.add (ContDiffAt.sum fun k _ => contDiffAt_const.div (ha k) (h k))

private theorem inv_pow_deriv {g : ℝ → ℝ} {a x : ℝ} (hg : HasDerivAt g a x)
    (h : g x ≠ 0) (n : ℕ) :
    HasDerivAt (fun u => (g u ^ n)⁻¹) (-(n : ℝ) * a / g x ^ (n + 1)) x := by
  convert (hg.pow n).inv (pow_ne_zero n h) using 1
  cases n with
  | zero => simp
  | succ n =>
    push_cast
    simp only [Pi.pow_apply, pow_succ (g x) n, pow_succ (g x) (n + 1)]
    field_simp [h]

omit [NeZero b] in
private theorem nu_formula {ν t : ℝ} (h : ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) ν t q k ≠ 0) (j : ℕ) :
    iteratedDeriv j (fun u => refSymbol b m u t q) ν =
      (if j = 0 then tau b m else 0) +
        ∑ k : (Fin 4 → Fin (b ^ m)), (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ)) * (aliasA (b ^ m) ν t q k ^ (j + 1))⁻¹ := by
  induction j generalizing ν with
  | zero =>
    simp [refSymbol, div_eq_mul_inv]
  | succ j ih =>
    have he (k : (Fin 4 → Fin (b ^ m))) : ∀ᶠ u in 𝓝 ν, aliasA (b ^ m) u t q k ≠ 0 :=
      (affine_nu m q k ν t).continuousAt.eventually_ne (h k)
    have hne : ∀ᶠ u in 𝓝 ν, ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) u t q k ≠ 0 := Filter.eventually_all.mpr he
    have heq : (fun u => iteratedDeriv j (fun v => refSymbol b m v t q) u) =ᶠ[𝓝 ν]
        (fun u => (if j = 0 then tau b m else 0) +
          ∑ k : (Fin 4 → Fin (b ^ m)), (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ)) * (aliasA (b ^ m) u t q k ^ (j + 1))⁻¹) :=
      hne.mono fun _ hu => ih hu
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
      (inv_pow_deriv (affine_nu m q k ν t) (h k) (j + 1)).const_mul
        (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ))
    rw [iteratedDeriv_succ, ((hd.const_add _).congr_of_eventuallyEq heq).deriv]
    simp only [Nat.succ_ne_zero, ite_false, zero_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    ring

omit [NeZero b] in
/-- Each positive stiffness derivative has the coefficient from paper line 1727. -/
public theorem cov_nu_formula {ν t : ℝ} (h : ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) ν t q k ≠ 0) {j : ℕ}
    (hj : j ≠ 0) :
    iteratedDeriv j (fun u => refSymbol b m u t q) ν =
      ∑ k : (Fin 4 → Fin (b ^ m)), (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ)) * (aliasA (b ^ m) ν t q k ^ (j + 1))⁻¹ := by
  simpa only [ite_eq_right hj, zero_add] using nu_formula m q h j

omit [NeZero b] in
/-- Mass differentiation acts on each alias denominator, including after stiffness differentiation. -/
public theorem cov_mass_nu_formula {ν t : ℝ} (h : ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) ν t q k ≠ 0) (j : ℕ) :
    deriv (fun u => iteratedDeriv j (fun v => refSymbol b m v u q) ν) t =
      ∑ k : (Fin 4 → Fin (b ^ m)), (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ)) *
        (-(j + 1 : ℝ) / aliasA (b ^ m) ν t q k ^ (j + 2)) := by
  have he (k : (Fin 4 → Fin (b ^ m))) : ∀ᶠ u in 𝓝 t, aliasA (b ^ m) ν u q k ≠ 0 :=
    (affine_mass m q k ν t).continuousAt.eventually_ne (h k)
  have hne : ∀ᶠ u in 𝓝 t, ∀ k : (Fin 4 → Fin (b ^ m)), aliasA (b ^ m) ν u q k ≠ 0 := Filter.eventually_all.mpr he
  have heq : (fun u => iteratedDeriv j (fun v => refSymbol b m v u q) ν) =ᶠ[𝓝 t]
      (fun u => (if j = 0 then tau b m else 0) +
        ∑ k : (Fin 4 → Fin (b ^ m)), (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ)) * (aliasA (b ^ m) ν u q k ^ (j + 1))⁻¹) :=
    hne.mono fun _ hu => nu_formula m q hu j
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (inv_pow_deriv (affine_mass m q k ν t) (h k) (j + 1)).const_mul
      (aliasF (b ^ m) q k ^ 2 * (-stiffness (b ^ m) q k) ^ j * (j.factorial : ℝ))
  simpa only [Nat.cast_add, Nat.cast_one, mul_one] using
    ((hd.const_add _).congr_of_eventuallyEq heq).deriv

end Phi44.Proofs.Symbols
