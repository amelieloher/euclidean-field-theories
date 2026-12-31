module

public import SigmaModel.Proofs.Stable.Collision.Coefficients
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.LinearCombination

/-!
# The longitudinal double root

For `RotorCollision.Stmt` at L6436. The polynomial divided difference at two
opposite roots extends to the derivative when the roots tend to zero.
The longitudinal restriction follows `SigmaModel/Proofs/Stable/Initial/Heat.lean`.
-/

public section

open Filter MvPolynomial Topology

namespace SigmaModel.RotorCollision

noncomputable section

variable {V : Type*} {d : ℕ}

private def axisLine (x : V × Fin (d + 1) → ℝ) : RotorPoly V d →ₐ[ℝ] Polynomial ℝ :=
  aeval fun j => Polynomial.C (x j) + Polynomial.C (rotorAxis V d j) * Polynomial.X

private theorem aeval_axisLine (x : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) (s : ℂ) :
    Polynomial.aeval s (axisLine x p) =
      aeval (fun j => (x j : ℂ) + s * (rotorAxis V d j : ℂ)) p := by
  unfold axisLine
  rw [comp_aeval_apply]
  apply congrArg (fun z : V × Fin (d + 1) → ℂ => aeval z p)
  funext j
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  rw [mul_comm s]

theorem upper_root_of_not_realAxisRoots {p : RotorPoly V d} (h : ¬p.RealAxisRoots) :
    ∃ (x : V × Fin (d + 1) → ℝ) (u : ℝ), 0 < u ∧
      aeval (fun j => (x j : ℂ) + (u : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) p = 0 := by
  unfold RotorPoly.RealAxisRoots at h
  push Not at h
  obtain ⟨y, s, hs, hsi⟩ := h
  let x (j : V × Fin (d + 1)) := y j + s.re * rotorAxis V d j
  have hs' : aeval (fun j => (x j : ℂ) + (s.im : ℂ) * Complex.I * (rotorAxis V d j : ℂ)) p
      = 0 := by
    have he (j : V × Fin (d + 1)) : (x j : ℂ) + (s.im : ℂ) * Complex.I * (rotorAxis V d j : ℂ)
        = (y j : ℂ) + s * (rotorAxis V d j : ℂ) := by
      rw [show (x j : ℂ) = (y j : ℂ) + (s.re : ℂ) * (rotorAxis V d j : ℂ) by
        simp only [x, Complex.ofReal_add, Complex.ofReal_mul],
        add_assoc, ← add_mul, Complex.re_add_im]
    simpa only [he] using hs
  rcases lt_or_gt_of_ne hsi with hn | hp
  · refine ⟨x, -s.im, neg_pos.mpr hn, ?_⟩
    rw [← aeval_axisLine] at hs' ⊢
    have hconj := congrArg (starRingEnd ℂ) hs'
    rw [← Polynomial.aeval_conj] at hconj
    simpa using hconj
  · exact ⟨x, s.im, hp, hs'⟩

private theorem axisLine_degree (x : V × Fin (d + 1) → ℝ) (p : RotorPoly V d) :
    (axisLine x p).natDegree ≤ p.totalDegree := by
  have hvar (j : V × Fin (d + 1)) : (axisLine x (X j)).natDegree ≤ 1 := by
    rw [axisLine, aeval_X]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  unfold axisLine at hvar ⊢
  rw [aeval_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum fun j _ =>
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m j) (hvar j)))
      |>.trans (le_totalDegree hm))

private theorem axisDeriv_apply [Fintype V] (p : RotorPoly V d) :
    rotorAxisDeriv d p = ∑ i : V, pderiv (i, (0 : Fin (d + 1))) p := by
  simp [rotorAxisDeriv, rotorPartial, LinearMap.sum_apply]

private theorem axisDeriv_X [Fintype V] (j : V × Fin (d + 1)) :
    rotorAxisDeriv d (X j : RotorPoly V d) = C (rotorAxis V d j) := by
  classical
  rw [axisDeriv_apply]
  by_cases h : j.2 = 0
  · obtain ⟨i, a⟩ := j
    change a = 0 at h
    subst a
    rw [Finset.sum_eq_single i]
    · simp [rotorAxis]
    · intro k _ hk
      exact pderiv_X_of_ne (fun hki => hk (congrArg Prod.fst hki).symm)
    · simp
  · simp only [rotorAxis, ite_eq_right h, map_zero]
    exact Finset.sum_eq_zero fun i _ =>
      pderiv_X_of_ne (fun hj => h (congrArg Prod.snd hj))

private theorem axisLine_derivative [Fintype V] (x : V × Fin (d + 1) → ℝ)
    (p : RotorPoly V d) :
    (axisLine x p).derivative = axisLine x (rotorAxisDeriv d p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [axisLine, axisDeriv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    have hmul : rotorAxisDeriv d (p * X j) =
        rotorAxisDeriv d p * X j + p * rotorAxisDeriv d (X j) := by
      simp only [axisDeriv_apply, pderiv_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
    have hj : (axisLine x (X j)).derivative = axisLine x (rotorAxisDeriv d (X j)) := by
      simp [axisDeriv_X, axisLine, Polynomial.derivative_mul]
    rw [map_mul, Polynomial.derivative_mul, hp, hj, hmul, map_add, map_mul, map_mul]

private theorem axisLine_eval_zero {p : RotorPoly V d} :
    (axisLine 0 p).eval 0 = eval 0 p := by
  change (Polynomial.aeval (0 : ℝ)) (axisLine 0 p) = aeval (0 : V × Fin (d + 1) → ℝ) p
  rw [axisLine, comp_aeval_apply]
  apply congrArg (fun y : V × Fin (d + 1) → ℝ => aeval y p)
  funext j
  simp

private theorem aeval_tendsto {p : ℕ → Polynomial ℝ} {q : Polynomial ℝ} {m : ℕ}
    (hp : ∀ i, (p i).natDegree ≤ m) (hq : q.natDegree ≤ m)
    (h : ∀ a, Tendsto (fun i => (p i).coeff a) atTop (𝓝 (q.coeff a)))
    {z : ℕ → ℂ} {v : ℂ} (hz : Tendsto z atTop (𝓝 v)) :
    Tendsto (fun i => Polynomial.aeval (z i) (p i)) atTop (𝓝 (Polynomial.aeval v q)) := by
  have he (P : Polynomial ℝ) (hP : P.natDegree ≤ m) (w : ℂ) :
      Polynomial.aeval w P = ∑ a ∈ Finset.range (m + 1), (P.coeff a : ℂ) * w ^ a := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP)]
    rfl
  simp only [he _ (hp _), he _ hq]
  exact tendsto_finsetSum _ fun a _ =>
    ((Complex.continuous_ofReal.tendsto _).comp (h a)).mul (hz.pow a)

private theorem opposite_roots_divX {P : Polynomial ℝ} {z : ℂ} (hz : z ≠ 0)
    (h₁ : Polynomial.aeval z P = 0) (h₂ : Polynomial.aeval (-z) P = 0) :
    Polynomial.aeval z P.divX + Polynomial.aeval (-z) P.divX = 0 := by
  have he (w : ℂ) := congrArg (Polynomial.aeval w) (Polynomial.X_mul_divX_add P)
  simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at he
  apply (mul_eq_zero.mp (show z * (_ + _) = 0 from ?_)).resolve_left hz
  have hp := he z
  have hm := he (-z)
  rw [h₁] at hp
  rw [h₂, neg_mul] at hm
  rw [mul_add]
  linear_combination hp - hm

theorem longitudinal_double_root [Fintype V] {p : ℕ → RotorPoly V d} {q : RotorPoly V d}
    {m : ℕ} (hp : ∀ i, (p i).totalDegree ≤ m) (hq : q.totalDegree ≤ m)
    (h : CoeffTendsto p q atTop) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hpos : ∀ i, 0 < u i)
    (hroot : ∀ i, aeval (fun j => ((u i : ℝ) : ℂ) * Complex.I * (rotorAxis V d j : ℂ))
      (p i) = 0) :
    eval 0 q = 0 ∧ eval 0 (rotorAxisDeriv d q) = 0 := by
  let P (i : ℕ) := axisLine 0 (p i)
  let Q := axisLine 0 q
  let z (i : ℕ) := (u i : ℂ) * Complex.I
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa [z] using ((Complex.continuous_ofReal.tendsto 0).comp hu).mul_const Complex.I
  have hP (i : ℕ) : (P i).natDegree ≤ m := (axisLine_degree _ _).trans (hp i)
  have hQ : Q.natDegree ≤ m := (axisLine_degree _ _).trans hq
  have hc (a : ℕ) : Tendsto (fun i => (P i).coeff a) atTop (𝓝 (Q.coeff a)) :=
    h.linear hp hq ((Polynomial.lcoeff ℝ a).comp (axisLine 0).toLinearMap)
  have h₁ (i : ℕ) : Polynomial.aeval (z i) (P i) = 0 := by
    simpa only [P, aeval_axisLine, Pi.zero_apply, Complex.ofReal_zero, zero_add, z] using hroot i
  have h₂ (i : ℕ) : Polynomial.aeval (-z i) (P i) = 0 := by
    have hconj := congrArg (starRingEnd ℂ) (h₁ i)
    rw [← Polynomial.aeval_conj] at hconj
    simpa [z] using hconj
  have hv := aeval_tendsto hP hQ hc hz
  have hv₀ : Polynomial.aeval (0 : ℂ) Q = 0 := by
    apply tendsto_nhds_unique hv
    simpa only [h₁] using tendsto_const_nhds
  have hd (a : ℕ) : Tendsto (fun i => (P i).divX.coeff a) atTop (𝓝 (Q.divX.coeff a)) := by
    simpa only [Polynomial.coeff_divX] using hc (a + 1)
  have hlim {w : ℕ → ℂ} (hw : Tendsto w atTop (𝓝 0)) :
      Tendsto (fun i => Polynomial.aeval (w i) (P i).divX) atTop
        (𝓝 (Polynomial.aeval (0 : ℂ) Q.divX)) :=
    aeval_tendsto (fun i => Polynomial.natDegree_divX_le.trans (hP i))
      (Polynomial.natDegree_divX_le.trans hQ) hd hw
  have hsum (i : ℕ) : Polynomial.aeval (z i) (P i).divX +
      Polynomial.aeval (-z i) (P i).divX = 0 :=
    opposite_roots_divX (mul_ne_zero (Complex.ofReal_ne_zero.mpr (hpos i).ne')
      Complex.I_ne_zero) (h₁ i) (h₂ i)
  have hzero := tendsto_nhds_unique
    ((hlim hz).add (hlim (by simpa only [neg_zero] using hz.neg)))
    (show Tendsto (fun i => Polynomial.aeval (z i) (P i).divX +
      Polynomial.aeval (-z i) (P i).divX) atTop (𝓝 0) by
        simpa only [hsum] using tendsto_const_nhds)
  have h₀ : Q.coeff 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_aeval_zero'] at hv₀
    exact Complex.ofReal_eq_zero.mp hv₀
  have h₁q : Q.coeff 1 = 0 := by
    rw [← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_divX] at hzero
    exact Complex.ofReal_eq_zero.mp (add_self_eq_zero.mp hzero)
  refine ⟨?_, ?_⟩
  · rw [← axisLine_eval_zero, ← Polynomial.coeff_zero_eq_eval_zero]
    exact h₀
  · rw [← axisLine_eval_zero, ← axisLine_derivative, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_derivative]
    simpa using h₁q

end

end SigmaModel.RotorCollision
