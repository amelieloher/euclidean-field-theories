module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterJets
public import SigmaModel.Proofs.Drift.TorusMatch.PolynomialDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness and line interpolation for outer Gram polynomials, L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates

variable {X Y : Type} {d k : ℕ}

theorem outer_eval_congr {F : Gram X Y} (h : F.IsOuterLe k)
    {n n' : ℕ} (φ : Leg X Y → Amb n) (ψ : Leg X Y → Amb n')
    (hφ : ∀ x y, inner ℝ (φ (.out x)) (φ (.out y)) =
      inner ℝ (ψ (.out x)) (ψ (.out y))) : F.eval φ = F.eval ψ := by
  unfold Gram.eval
  apply tsum_congr
  intro m
  by_cases hm : MvPowerSeries.coeff m F = 0
  · simp [hm]
  · congr 1
    apply Finset.prod_congr rfl
    intro s hs
    obtain ⟨x,y,rfl⟩ := (h m hm).1 s hs
    simp only [letterEval,Sym2.lift_mk,hφ]

private theorem outer_eval_sum [Fintype Y] {F : Gram X Y} (h : F.IsOuterLe k)
    (v : Y → Amb d) :
    driftEvalFormalOuter F v =
      ∑ m ∈ (outer_finite_support h).toFinset, MvPowerSeries.coeff m F *
        m.prod (fun s a => letterEval (legValue (0 : Amb d) v 0) s ^ a) := by
  let S := (outer_finite_support h).toFinset
  have he : driftEvalFormalOuter F v = F.eval (legValue (0 : Amb d) v 0) := by
    unfold driftEvalFormalOuter
    apply outer_eval_congr h
    intro x y
    simp [legValue,PiLp.inner_apply,Fin.sum_univ_succ]
  rw [he]
  unfold Gram.eval
  apply tsum_eq_sum
  intro m hm
  have hz : MvPowerSeries.coeff m F = 0 := by
    by_contra hne
    exact hm ((Set.Finite.mem_toFinset _).mpr hne)
  simp [hz]

private theorem outer_letter_smooth [Fintype Y] {s : Sym2 (Leg X Y)} {r : WithTop ℕ∞}
    (hs : ∃ x y, s = s(Leg.out x, Leg.out y)) :
    ContDiff ℝ r (fun v : Y → Amb d =>
      letterEval (legValue (0 : Amb d) v 0) s) := by
  obtain ⟨x,y,rfl⟩ := hs
  simp only [letterEval,Sym2.lift_mk,legValue]
  exact ContDiff.inner ℝ
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) x).contDiff
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Y => Amb d) y).contDiff

theorem outer_eval_smooth [Fintype Y] {F : Gram X Y} (h : F.IsOuterLe k) :
    ContDiff ℝ (⊤ : ℕ∞) (driftEvalFormalOuter F : (Y → Amb d) → ℝ) := by
  rw [funext (outer_eval_sum (d := d) h)]
  apply ContDiff.sum
  intro m hm
  apply contDiff_const.mul
  unfold Finsupp.prod
  apply contDiff_prod
  intro s hs
  exact (outer_letter_smooth ((h m ((Set.Finite.mem_toFinset _).mp hm)).1 s hs)).pow _

theorem outer_eval_analytic [Fintype Y] {F : Gram X Y} (h : F.IsOuterLe k) :
    ContDiff ℝ ⊤ (driftEvalFormalOuter F : (Y → Amb d) → ℝ) := by
  rw [funext (outer_eval_sum (d := d) h)]
  apply ContDiff.sum
  intro m hm
  apply contDiff_const.mul
  unfold Finsupp.prod
  apply contDiff_prod
  intro s hs
  exact (outer_letter_smooth ((h m ((Set.Finite.mem_toFinset _).mp hm)).1 s hs)).pow _

private theorem outer_letter_curve {s : Sym2 (Leg X Y)}
    (hs : ∃ x y, s = s(Leg.out x, Leg.out y))
    (x v : Y → Amb d) :
    ParameterCurve 2 (fun t : ℝ => letterEval (legValue (0 : Amb d) (x+t • v) 0) s) := by
  obtain ⟨a,b,rfl⟩ := hs
  let P : Polynomial ℝ := Polynomial.C (inner ℝ (x a) (x b)) +
    Polynomial.C (inner ℝ (x a) (v b) + inner ℝ (v a) (x b))*Polynomial.X +
    Polynomial.C (inner ℝ (v a) (v b))*Polynomial.X^2
  refine ⟨P,?_,?_⟩
  · unfold P
    compute_degree
  · intro t
    simp [P,letterEval,legValue,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right]
    ring

private theorem curve_pow {D : ℕ} {f : ℝ → ℝ} (h : ParameterCurve D f) (r : ℕ) :
    ParameterCurve (D*r) (fun t => f t^r) := by
  obtain ⟨P,hP,h⟩ := h
  exact ⟨P^r, Polynomial.natDegree_pow_le.trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left r hP),
    fun t => by simp [h]⟩

private theorem curve_prod {A : Type} (S : Finset A) (D : A → ℕ)
    (f : A → ℝ → ℝ) (h : ∀ a ∈ S, ParameterCurve (D a) (f a)) :
    ParameterCurve (∑ a ∈ S, D a) (fun t => ∏ a ∈ S, f a t) := by
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using curve_const 1 0
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha,Finset.prod_insert ha]
    exact curve_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb =>
      h b (Finset.mem_insert_of_mem hb))

theorem outer_eval_curve [Fintype Y] {F : Gram X Y} (h : F.IsOuterLe k) (x v : Y → Amb d) :
    ParameterCurve (2*k) (fun t : ℝ => driftEvalFormalOuter F (x+t • v)) := by
  simp_rw [outer_eval_sum h]
  apply curve_sum
  intro m hm
  have hne : MvPowerSeries.coeff m F ≠ 0 := (Set.Finite.mem_toFinset _).mp hm
  have hp := curve_prod m.support (fun a => 2*m a)
    (fun a t => letterEval (legValue (0 : Amb d) (x+t • v) 0) a ^ m a)
    (fun a ha => curve_pow (outer_letter_curve ((h m hne).1 a ha) x v) _)
  have hc := curve_mul (curve_const (MvPowerSeries.coeff m F) 0) hp
  apply curve_mono hc
  simp only [zero_add,← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (h m hne).2

end SigmaModel.DriftTorusMatch
