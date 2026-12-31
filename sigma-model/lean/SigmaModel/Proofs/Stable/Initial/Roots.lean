module

public import SigmaModel.Statements.Stable.Lines
public import SigmaModel.Proofs.Bg.Complex.Roots.Laguerre

/-!
# Initial roots on longitudinal lines

Proof of `RotorInitialRoots.Stmt` (L6420–L6424).
-/

public section

namespace SigmaModel

open MvPolynomial

private theorem laguerre_aeval_root_positive {a : ℝ} (ha : 0 < a) (N : ℕ)
    {z : ℂ} (hz : Polynomial.aeval z (Bg.laguerreFactor a N) = 0) :
    ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) := by
  let p := Bg.laguerreFactor a N
  obtain ⟨hp, hd, hc, _, hpos⟩ := Bg.Laguerre.proof a N ha
  change p ≠ 0 at hp
  change p.natDegree = N at hd
  change p.roots.card = N at hc
  change Polynomial.aeval z p = 0 at hz
  have hs : p.Splits := Polynomial.splits_iff_card_roots.mpr (hc.trans hd.symm)
  rw [hs.eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact (Polynomial.leadingCoeff_ne_zero.mpr hp (by simpa using h)).elim
  · obtain ⟨w, hw, hw0⟩ := Multiset.prod_eq_zero_iff.mp h
      |> Multiset.mem_map.mp
    exact ⟨w, hpos w hw, sub_eq_zero.mp (by simpa using hw0)⟩

private theorem real_of_shifted_square {u b : ℝ} (hb : 0 < b) {s : ℂ}
    (hs : ((u : ℂ) + s) ^ 2 = (b : ℂ)) : s.im = 0 := by
  let z := (u : ℂ) + s
  have hi : 2 * z.re * z.im = 0 := by
    have h := congrArg Complex.im hs
    change (z ^ 2).im = ((b : ℂ)).im at h
    simp only [pow_two, Complex.mul_im, Complex.ofReal_im] at h
    linarith only [h]
  suffices h : z.im = 0 by simpa [z] using h
  rcases mul_eq_zero.mp hi with h | h
  · have hr : z.re = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    have h := congrArg Complex.re hs
    change (z ^ 2).re = ((b : ℂ)).re at h
    simp only [pow_two, Complex.mul_re, Complex.ofReal_re, hr, zero_mul, zero_sub] at h
    nlinarith only [h, hb, mul_self_nonneg z.im]
  · exact h

private theorem eval_site_factor {V : Type*} {d : ℕ} (i : V) (N : ℕ)
    (x : V × Fin (d + 1) → ℝ) (s : ℂ) :
    aeval (fun j => (x j : ℂ) + s * (rotorAxis V d j : ℂ))
        (rotorSiteFactor (d := d) i N 0) =
      Polynomial.aeval
        (((x (i, 0) : ℂ) + s) ^ 2 - ((∑ a : Fin d, x (i, a.succ) ^ 2 : ℝ) : ℂ))
        (Bg.laguerreFactor ((d + 1 : ℕ) / 2 : ℝ) N) := by
  rw [rotorSiteFactor, ← Polynomial.aeval_algHom_apply]
  congr 1
  simp [lorentzSquare, lorentzPair, rotorAxis, Fin.succ_ne_zero, pow_two]

theorem RotorInitialRoots.proof : RotorInitialRoots.Stmt := by
  intro d V _ N _ x s hs
  classical
  rw [rotorProduct, map_prod] at hs
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hs
  rw [eval_site_factor] at hi
  have ha : 0 < ((d + 1 : ℕ) / 2 : ℝ) := by positivity
  obtain ⟨r, hr, heq⟩ := laguerre_aeval_root_positive ha (N i) hi
  apply real_of_shifted_square (u := x (i, 0)) (b := r + ∑ a : Fin d, x (i, a.succ) ^ 2)
  · positivity
  · rw [Complex.ofReal_add]
    exact eq_add_of_sub_eq heq

end SigmaModel
