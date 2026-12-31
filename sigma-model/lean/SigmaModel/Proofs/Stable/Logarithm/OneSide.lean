module

public import SigmaModel.Proofs.Stable.Logarithm.Analytic
public import SigmaModel.Proofs.Stable.Logarithm.Rational
import SigmaModel.Proofs.Bg.Complex.Roots.Hurwitz
import SigmaModel.Proofs.Bg.Complex.Roots.LogDerivativeRoots
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# RotorLogOneSide

L6521–L6530. A real specialization gives a rational function with
nonnegative imaginary part, to which the one-variable pole bound applies.
-/

public section

open Complex Polynomial Filter Metric Set
open scoped Topology

namespace SigmaModel

open RotorLogarithm

private theorem eval_left (p : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    (MvPolynomial.aeval ![Polynomial.X, Polynomial.C w] p : ℂ[X]).eval z =
      rotorBiEval p z w := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotorBiEval]
  | add p q hp hq => simp [rotorBiEval, hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp_all [rotorBiEval]

private noncomputable def specialize (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) : ℝ[X] :=
  MvPolynomial.aeval ![Polynomial.C x, Polynomial.X] p

private theorem eval_right (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) (w : ℂ) :
    realPolyEval (specialize p x) w = rotorBiEval p (x : ℂ) w := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotorBiEval, specialize, realPolyEval]
  | add p q hp hq =>
    simpa only [rotorBiEval, specialize, realPolyEval, map_add, eval₂_add] using
      congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    fin_cases i <;> simp_all [rotorBiEval, specialize, realPolyEval, eval₂_mul]

private theorem biEval_continuous (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun q : ℂ × ℂ => rotorBiEval p q.1 q.2) :=
  continuous_iff_continuousAt.mpr fun q => (biEval_analytic p q).continuousAt

private theorem biEval_shift_limit (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) :
    TendstoLocallyUniformly (fun (t : ℝ) (z : ℂ) => rotorBiEval p ((x : ℂ) + (t : ℂ) * I) z)
      (fun w => rotorBiEval p (x : ℂ) w) (𝓝[>] (0 : ℝ)) := by
  let J : ℝ × ℂ → ℂ × ℂ := fun q => ((x : ℂ) + (q.1 : ℂ) * I, q.2)
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hBoth : Continuous (fun q : ℝ × ℂ => rotorBiEval p (J q).1 (J q).2) :=
    (biEval_continuous p).comp hJ
  let F (t : ℝ) : C(ℂ, ℂ) := by
    let j : ℂ → ℂ × ℂ := fun z => ((x : ℂ) + (t : ℂ) * I, z)
    have hj : Continuous j := continuous_const.prodMk continuous_id
    exact ⟨(fun q : ℂ × ℂ => rotorBiEval p q.1 q.2) ∘ j, (biEval_continuous p).comp hj⟩
  have hCont : Continuous F :=
    ContinuousMap.continuous_of_continuous_uncurry F hBoth
  have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hh := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp ht
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK => ?_
  simpa [F, Function.comp_def] using hh K hK

private theorem specialize_upper (p : MvPolynomial (Fin 2) ℝ) {x : ℝ}
    (hp : ∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval p z w ≠ 0)
    (hx : rotorBiEval p (x : ℂ) 0 ≠ 0) (w : ℂ) (hw : 0 < w.im) :
    rotorBiEval p (x : ℂ) w ≠ 0 := by
  have hFun (z : ℂ) : Differentiable ℂ (fun w => rotorBiEval p z w) :=
    fun w => (analytic_slice_right (biEval_analytic p (z, w))).differentiableAt
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  refine Bg.Hurwitz.proof (l := 𝓝[>] (0 : ℝ)) {z | 0 < z.im}
    (isOpen_lt continuous_const continuous_im)
    (fun (t : ℝ) (z : ℂ) => rotorBiEval p ((x : ℂ) + (t : ℂ) * I) z)
    (fun z => rotorBiEval p (x : ℂ) z) (fun t => hFun _)
    (biEval_shift_limit p x) ?_
    ⟨0, hx⟩ w hw
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) z hz
  apply hp _ _ _ hz
  simpa [Complex.add_im, Complex.mul_im] using ht

private theorem specialize_splits {q : ℝ[X]}
    (hn : ∀ z : ℂ, 0 < z.im → realPolyEval q z ≠ 0) : q.Splits := by
  have hw (z : ℂ) (P : ℝ[X]) : realPolyEval P (star z) = star (realPolyEval P z) := by
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      change eval₂ Complex.ofRealHom (star z) (p + q) = star (eval₂ Complex.ofRealHom z (p + q))
      rw [eval₂_add, eval₂_add, star_add]
      exact congrArg₂ (· + ·) hp hq
    | monomial n a => simp [realPolyEval, eval₂_monomial]
  refine (IsAlgClosed.splits (q.map Complex.ofRealHom)).of_splits_map_of_injective
    Complex.ofReal_injective fun z hz => ?_
  have hnz : realPolyEval q z = 0 := by
    simpa only [eval_map, realPolyEval, IsRoot.def] using isRoot_of_mem_roots hz
  have him : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · exact (hn (star z) (by simpa using neg_pos.mpr h) (by rw [hw, hnz, star_zero])).elim
    · exact h
    · exact (hn z h hnz).elim
  exact ⟨z.re, Complex.ext (by simp) (by simp [him])⟩

private theorem negative_logDeriv_im (p : MvPolynomial (Fin 2) ℝ) (x : ℝ) {w : ℂ}
    (hp : ∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval p z w ≠ 0)
    (hw : 0 < w.im) (hn : rotorBiEval p (x : ℂ) w ≠ 0) :
    0 ≤ (-(rotorBiEval (MvPolynomial.pderiv 0 p) (x : ℂ) w /
      rotorBiEval p (x : ℂ) w)).im := by
  let P : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C w] p
  have hP (z : ℂ) : P.eval z = rotorBiEval p z w := eval_left p z w
  have hder : P.derivative.eval (x : ℂ) = rotorBiEval (MvPolynomial.pderiv 0 p) (x : ℂ) w :=
    (P.hasDerivAt (x : ℂ)).deriv.symm.trans
      (by simpa only [hP] using (biEval_hasDeriv_left p (x : ℂ) w).deriv)
  have hPn : P.eval (x : ℂ) ≠ 0 := (hP _).symm ▸ hn
  have hP0 : P ≠ 0 := fun h => hPn (by simp [h])
  have hroot (z : ℂ) (hz : P.IsRoot z) : z.im ≤ 0 :=
    le_of_not_gt fun him => hp z w him hw ((hP z) ▸ hz)
  simpa only [hder, hP] using (Bg.LogDerivativeRoots.proof P hP0).1 hroot
    (x : ℂ) (by simp) hPn

private theorem one_variable (p : MvPolynomial (Fin 2) ℝ) {r : ℝ} (hr : 0 < r)
    (hp : ∀ z w : ℂ, 0 < z.im → 0 < w.im → rotorBiEval p z w ≠ 0)
    (hn : ∀ z w : ℂ, ‖z‖ ≤ r → ‖w‖ ≤ r → rotorBiEval p z w ≠ 0)
    (x : ℝ) (hx : |x| ≤ r / 2) :
    let R := rotorLogResponse (rotorBiEval p)
    R (x : ℂ) 0 = ((R (x : ℂ) 0).re : ℂ) ∧ 0 ≤ (R (x : ℂ) 0).re ∧
      ∀ w : ℂ, ‖w‖ ≤ r / 2 → ‖R (x : ℂ) w‖ ≤ 4 * (R (x : ℂ) 0).re := by
  let q := specialize p x
  let n := -specialize (MvPolynomial.pderiv 0 p) x
  have hq (w : ℂ) : realPolyEval q w = rotorBiEval p (x : ℂ) w := eval_right p x w
  have hxn : ‖(x : ℂ)‖ ≤ r := by simpa using hx.trans (half_le_self hr.le)
  have hD w (hw : ‖w‖ ≤ r) : realPolyEval q w ≠ 0 := (hq w).symm ▸ hn _ _ hxn hw
  have hH w (hw : 0 < w.im) : realPolyEval q w ≠ 0 := by
    rw [hq]
    exact specialize_upper p hp (hn _ _ hxn (by simpa using hr.le)) w hw
  have he (w : ℂ) : realPolyEval n w / realPolyEval q w =
      -(deriv (fun u => rotorBiEval p u w) (x : ℂ) / rotorBiEval p (x : ℂ) w) := by
    rw [(biEval_hasDeriv_left p (x : ℂ) w).deriv, hq]
    change realPolyEval (-specialize (MvPolynomial.pderiv 0 p) x) w / _ = _
    rw [show realPolyEval (-specialize (MvPolynomial.pderiv 0 p) x) w =
      -realPolyEval (specialize (MvPolynomial.pderiv 0 p) x) w from eval₂_neg _,
      eval_right, neg_div]
  let L := fun w => deriv (fun u => rotorBiEval p u w) (x : ℂ) / rotorBiEval p (x : ℂ) w
  have he' : (fun w => realPolyEval n w / realPolyEval q w) = -L := funext he
  have hi (w : ℂ) (hw : 0 < w.im) : 0 ≤ (realPolyEval n w / realPolyEval q w).im := by
    rw [he, (biEval_hasDeriv_left p (x : ℂ) w).deriv]
    exact negative_logDeriv_im p x hp hw ((hq w) ▸ hH w hw)
  have h := rational_deriv_bound (p := n) hr (specialize_splits hH) hH hi hD
  simpa only [he', deriv.neg, rotorLogResponse, L] using h

private theorem swap_poly_eval (p : MvPolynomial (Fin 2) ℝ) (z w : ℂ) :
    rotorBiEval (MvPolynomial.rename (Equiv.swap 0 1) p) z w = rotorBiEval p w z := by
  rw [rotorBiEval, MvPolynomial.aeval_rename]
  have hc : (![z, w] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![w, z] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [hc]
  rfl

theorem RotorLogOneSide.proof : RotorLogOneSide.Stmt := by
  intro p r hr hp hn
  let R := rotorLogResponse (rotorBiEval p)
  have hzero : |(0 : ℝ)| ≤ r / 2 := by simpa using (half_pos hr).le
  let q := MvPolynomial.rename (Equiv.swap 0 1) p
  have hq : rotorBiEval q = fun z w => rotorBiEval p w z :=
    funext fun z => funext fun w => swap_poly_eval p z w
  have hqs (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) : rotorBiEval q z w ≠ 0 := by
    rw [hq]
    exact hp _ _ hw hz
  have hqn (z w : ℂ) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) : rotorBiEval q z w ≠ 0 := by
    rw [hq]
    exact hn _ _ hw hz
  have he z w (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r) :
      rotorLogResponse (rotorBiEval q) w z = R z w := by
    rw [hq]
    exact swapped_response (v := (z, w)) (biEval_analytic p _) (hn _ _ hz hw)
  have h0 : ‖(0 : ℂ)‖ ≤ r := by simpa using hr.le
  have hz₀ := one_variable p hr hp hn 0 hzero
  refine ⟨by simpa using hz₀.2.1, fun x w hx hw => ?_⟩
  have hxr : ‖(x : ℂ)‖ ≤ r := by simpa using hx.trans (half_le_self hr.le)
  have hwr : ‖w‖ ≤ r := hw.trans (half_le_self hr.le)
  have hx0 : ‖(x : ℂ)‖ ≤ r / 2 := by simpa using hx
  have hq₀ := (one_variable q hr hqs hqn 0 hzero).2.2 (x : ℂ) hx0
  have hq₀' : ‖R (x : ℂ) 0‖ ≤ 4 * (R 0 0).re := by
    simpa only [Complex.ofReal_zero, he _ _ hxr h0, he _ _ h0 h0] using hq₀
  have hp₀' : ‖R 0 (x : ℂ)‖ ≤ 4 * (R 0 0).re := by
    simpa only [Complex.ofReal_zero] using hz₀.2.2 _ hx0
  have hb₁ := (one_variable p hr hp hn x hx).2.2 w hw
  have hb₂ := (one_variable q hr hqs hqn x hx).2.2 w hw
  change ‖R (x : ℂ) w‖ ≤ _ ∧ ‖R w (x : ℂ)‖ ≤ _
  rw [he _ _ hwr hxr, he _ _ h0 hxr] at hb₂
  constructor
  · linarith only [hb₁, Complex.re_le_norm (R (x : ℂ) 0), hq₀']
  · linarith only [hb₂, Complex.re_le_norm (R 0 (x : ℂ)), hp₀']

end SigmaModel
