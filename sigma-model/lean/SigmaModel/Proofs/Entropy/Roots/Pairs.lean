module

public import SigmaModel.Statements.Entropy.Stable
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Paired real roots
P2:L5268–5270, `EntropyRootPairs`. Remove one positive root and its negative
with multiplicity, and normalize the quotient at zero.
-/

public section

namespace SigmaModel
namespace EntropyRootPairs

open Polynomial

private theorem factor_pair (q : Polynomial ℂ) (r : ℝ) (hr : 0 < r)
    (hq : q.eval 0 = 1) (he : ∀ z : ℂ, q.eval (-z) = q.eval z)
    (hz : q.eval (r : ℂ) = 0) :
    ∃ s : Polynomial ℂ, s.natDegree < q.natDegree ∧ s.eval 0 = 1 ∧
      (∀ z : ℂ, s.eval (-z) = s.eval z) ∧
      ∀ z : ℂ, q.eval z = (1 - z ^ 2 / (r : ℂ) ^ 2) * s.eval z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨u, hu⟩ := dvd_iff_isRoot.mpr hz
  have hu0 : u.eval (-(r : ℂ)) = 0 := by
    have h := he (r : ℂ)
    rw [hz, hu, eval_mul, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (by
      intro h'
      apply hr'
      linear_combination -h' / 2)
  obtain ⟨v, hv⟩ := dvd_iff_isRoot.mpr hu0
  let a : Polynomial ℂ := (X - C (r : ℂ)) * (X - C (-(r : ℂ)))
  have hqv : q = a * v := by rw [hu, hv, ← mul_assoc]
  have ha : a ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hav (z : ℂ) : a.eval z = z ^ 2 - (r : ℂ) ^ 2 := by
    simp [a]
    ring
  have hav' : a.comp (-X) = a := by
    apply Polynomial.funext
    intro z
    rw [eval_comp, eval_neg, eval_X, hav, hav]
    ring
  have hqev : q.comp (-X) = q := by
    apply Polynomial.funext
    intro z
    simpa [eval_comp] using he z
  have hvev : v.comp (-X) = v := by
    apply mul_left_cancel₀ ha
    calc
      a * v.comp (-X) = (a * v).comp (-X) := by rw [Polynomial.mul_comp, hav']
      _ = a * v := by rw [← hqv, hqev]
  let s := C (-((r : ℂ) ^ 2)) * v
  have hvne : v ≠ 0 := by
    intro hv0
    simp [hqv, hv0] at hq
  have hsne : -((r : ℂ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hr')
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · rw [hqv, natDegree_mul ha hvne, natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)]
    simp only [natDegree_X_sub_C, s, natDegree_mul (C_ne_zero.mpr hsne) hvne, natDegree_C]
    omega
  · rw [hqv, eval_mul, hav] at hq
    simpa [s] using hq
  · intro z
    have h := congrArg (eval z) hvev
    simp only [eval_comp, eval_neg, eval_X] at h
    simp [s, h]
  · intro z
    rw [hqv, eval_mul, hav]
    simp only [s, eval_mul, eval_C]
    field_simp
    ring

private theorem complex_pairs (q : Polynomial ℂ) (hq : q.eval 0 = 1)
    (he : ∀ z : ℂ, q.eval (-z) = q.eval z)
    (hr : ∀ z : ℂ, q.eval z = 0 → z.im = 0) :
    ∃ (k : ℕ) (r : Fin k → ℝ), (∀ i, 0 < r i) ∧
      ∀ z : ℂ, q.eval z = ∏ i, (1 - z ^ 2 / (r i : ℂ) ^ 2) := by
  by_cases hd : q.natDegree = 0
  · refine ⟨0, Fin.elim0, fun i => i.elim0, fun z => ?_⟩
    have hc := eq_C_of_natDegree_eq_zero hd
    rw [hc, eval_C] at hq ⊢
    simpa using hq
  have hqne : q ≠ 0 := by
    intro h
    simp [h] at hq
  obtain ⟨z, hz⟩ := Complex.exists_root (f := q) (by
    rw [degree_eq_natDegree hqne]
    exact_mod_cast Nat.pos_of_ne_zero hd)
  change q.eval z = 0 at hz
  have hzreal : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hr z hz)
  have hzre : z.re ≠ 0 := by
    intro h
    rw [hzreal, h, Complex.ofReal_zero, hq] at hz
    exact one_ne_zero hz
  let a := |z.re|
  have ha : 0 < a := abs_pos.mpr hzre
  have haz : q.eval (a : ℂ) = 0 := by
    rcases le_total 0 z.re with h | h
    · simpa [a, abs_of_nonneg h, ← hzreal] using hz
    · simpa [a, abs_of_nonpos h, he, ← hzreal] using hz
  obtain ⟨s, hsdeg, hs0, hse, hfactor⟩ := factor_pair q a ha hq he haz
  have hsr (w : ℂ) (hw : s.eval w = 0) : w.im = 0 := by
    apply hr w
    rw [hfactor, hw, mul_zero]
  obtain ⟨k, r, hpos, hprod⟩ := complex_pairs s hs0 hse hsr
  refine ⟨k + 1, Fin.cons a r, ?_, fun w => ?_⟩
  · intro i
    refine Fin.cases ha (fun j => hpos j) i
  · rw [Fin.prod_univ_succ, hfactor, hprod]
    simp
termination_by q.natDegree

end EntropyRootPairs

theorem EntropyRootPairs.proof : EntropyRootPairs.Stmt := by
  intro p hp he hr
  let q := p.map (algebraMap ℝ ℂ)
  have hq (z : ℂ) : q.eval z = Polynomial.aeval z p := by
    simp [q, Polynomial.eval_map, Polynomial.aeval_def]
  simp only [← hq]
  apply EntropyRootPairs.complex_pairs q
  · rw [hq, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hp]
    simp
  · simpa only [hq] using he
  · simpa only [hq] using hr

end SigmaModel

