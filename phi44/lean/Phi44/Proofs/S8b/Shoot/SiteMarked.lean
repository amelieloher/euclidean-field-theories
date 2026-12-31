module

public import Phi44.Proofs.S8b.Shoot.SiteParameter
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Phi44.Proofs.Foundations.Fnd.Cumul.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! A cumulant with one marked monomial is a field derivative of that
monomial's posterior mean. This gives the Gaussian coefficients of the
coupling and mass expansions by differentiation of polynomials. -/

namespace Phi44.Proofs

open MeasureTheory Finset

/-- Each observed-field derivative inserts a spin and contributes the
factor from the linear term in the site exponent. -/
public theorem shooting_site_marked_deriv (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass g : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g) (a : ℝ) (d k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t => ∫ s, a * s ^ d ∂singleSiteFirstPosterior mass g t) u =
      64 ^ k * jointCumulant (singleSiteFirstPosterior mass g u)
        (Fin.snoc (fun _ : Fin k => id) (fun s : ℝ => a * s ^ d)) := by
  let W (s : ℝ) := a * s ^ d
  let F (k : ℕ) : Fin (k + 1) → ℝ → ℝ := Fin.snoc (fun _ : Fin k => id) W
  let K (k : ℕ) (u : ℝ) := jointCumulant (singleSiteFirstPosterior mass g u) (F k)
  change iteratedDeriv k (fun t => ∫ s, W s ∂singleSiteFirstPosterior mass g t) u = 64 ^ k * K k u
  induction k generalizing u with
  | zero =>
    rw [iteratedDeriv_zero, pow_zero, one_mul]
    unfold K
    rw [jointCumulant_fin_one]
    rfl
  | succ k ih =>
    let c : Fin (k + 1) → ℝ := Fin.snoc (fun _ : Fin k => 1) a
    let e : Fin (k + 1) → ℕ := Fin.snoc (fun _ : Fin k => 1) d
    have hF : (fun i (s : ℝ) => c i * s ^ e i) = F k := by
      funext i s
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [c, e, F, Fin.snoc_last, W]
      · simp only [c, e, F, Fin.snoc_castSucc, one_mul, pow_one, id_eq]
    have hScale : Fin.cons (fun x : ℝ => -64 * x) (F k) =
        fun i s => (Fin.cons (α := fun _ => ℝ) (-64 : ℝ) (fun _ : Fin (k + 1) => 1) i) * (F (k + 1) i s) := by
      have hh : F (k + 1) = Fin.cons id (F k) := by
        dsimp only [F]
        rw [Fin.cons_snoc_eq_snoc_cons]
        congr 1
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      rw [hh]
      funext i s
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.cons_succ, one_mul]
    have hK : HasDerivAt (K k) (64 * K (k + 1) u) u := by
      have hd := (shooting_site_field_cumulant_deriv h hmass hg (by omega) c e (u := u)).2
      rw [hF, hScale, shooting_cumulant_scale, Fin.prod_univ_succ] at hd
      simpa only [Fin.cons_zero, Fin.cons_succ, prod_const_one, mul_one, neg_mul, neg_neg, K] using hd
    rw [iteratedDeriv_succ, funext ih]
    have hh := (hK.const_mul (64 ^ k)).deriv
    rw [hh, pow_succ, mul_assoc]

/-- At zero coupling the same formula can be read with the marked
monomial first, as in the two parameter differentiation rules. -/
public theorem shooting_site_marked_zero (hs : FirstObservationPosterior.site.Stmt)
    (h : JointCumulant.hasDerivWithinAt_family.Stmt)
    {mass : ℝ} (hmass : -1 ≤ mass) (a : ℝ) (d k : ℕ) (u : ℝ)
    (hM : HasJointMoments (singleSiteFirstPosterior mass 0 u)
      (Fin.cons (fun s : ℝ => a * s ^ d) (fun _ : Fin k => id))) :
    iteratedDeriv k (fun t => ∫ s, a * s ^ d ∂singleSiteFirstPosterior mass 0 t) u =
      64 ^ k * jointCumulant (singleSiteFirstPosterior mass 0 u)
        (Fin.cons (fun s : ℝ => a * s ^ d) (fun _ : Fin k => id)) := by
  rw [shooting_site_marked_deriv h hmass (le_refl 0)]
  congr 1
  let μ := singleSiteFirstPosterior mass 0 u
  have hmass' : -64 < mass := lt_of_lt_of_le (by norm_num) hmass
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (singleSiteFirstPosterior mass 0 u)
    rw [(hs.2 mass u hmass').2]
    infer_instance
  let F : Fin (k + 1) → ℝ → ℝ := Fin.cons (fun s => a * s ^ d) (fun _ : Fin k => id)
  have he := jointCumulantReindex ℝ (Fin (k + 1)) (Fin (k + 1)) μ F Fin.revPerm
    (by infer_instance) hM
  change jointCumulant μ (F ∘ Fin.rev) = jointCumulant μ F at he
  rw [show F = Fin.cons (fun s => a * s ^ d) (fun _ : Fin k => id) from rfl, Fin.cons_comp_rev] at he
  exact he

end Phi44.Proofs
