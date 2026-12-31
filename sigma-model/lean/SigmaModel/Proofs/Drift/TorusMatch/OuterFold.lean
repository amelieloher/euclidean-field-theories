module

public import SigmaModel.Proofs.Drift.TorusMatch.OuterJets
import SigmaModel.Proofs.Tools.GramNorm.Evaluation
import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval
import Mathlib.Data.Finsupp.Basic

/-!
# Pushing forward bounded-degree outer coefficients to a finite site set,
L2238–L2241
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalBoundsEstimates WindowRetained

variable {X Y A B : Type}

private def pushLeg (f : Y → B) : Leg X Y → Leg A B
  | .pole => .pole
  | .noise _ => .pole
  | .out y => .out (f y)

private noncomputable def pushMonomial (f : Y → B) (m : Monomial X Y) : Monomial A B :=
  m.mapDomain (Sym2.map (pushLeg f))

private theorem pushMonomial_degree (f : Y → B) (m : Monomial X Y) :
    (pushMonomial (A := A) f m).sum (fun _ k => k) = m.sum (fun _ k => k) := by
  unfold pushMonomial
  rw [Finsupp.sum_mapDomain_index] <;> simp

private theorem pushMonomial_outer (f : Y → B) {m : Monomial X Y}
    (h : ∀ s ∈ m.support, ∃ x y, s = s(Leg.out x, Leg.out y)) :
    ∀ s ∈ (pushMonomial (A := A) f m).support, ∃ x y, s = s(Leg.out x, Leg.out y) := by
  intro s hs
  have hmem := Finsupp.mapDomain_support (f := Sym2.map (pushLeg f)) hs
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hmem
  obtain ⟨x,y,rfl⟩ := h a ha
  exact ⟨f x,f y,rfl⟩

private theorem pushMonomial_eval {n : ℕ} (f : Y → B) (m : Monomial X Y)
    (h : ∀ s ∈ m.support, ∃ x y, s = s(Leg.out x, Leg.out y))
    (c : ℝ) (e : Amb n) (v : B → Amb n) :
    Gram.eval (MvPowerSeries.monomial (pushMonomial (A := A) f m) c : Gram A B)
      (legValue e v 0) =
        c * m.prod (fun s k => letterEval (legValue (X := X) e (v ∘ f) 0) s ^ k) := by
  rw [← MvPolynomial.coe_monomial,eval_polynomial,MvPolynomial.eval_monomial]
  congr 1
  unfold pushMonomial
  rw [Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
  apply Finset.prod_congr rfl
  intro s hs
  obtain ⟨x,y,rfl⟩ := h s hs
  rfl

/-- Every absolutely summable outer Gram series can be pushed to another
site set. A noninjective projection retains the exponent multiplicities. -/
noncomputable def pushOuter (A : Type) (f : Y → B) (F : Gram X Y) : Gram A B :=
  gramSum fun m : Monomial X Y =>
    MvPowerSeries.monomial (pushMonomial (A := A) f m) (MvPowerSeries.coeff m F)

private theorem pushOuter_summand {F : Gram X Y} (f : Y → B) (m : Monomial X Y)
    (R : ℝ) (hR : 1 ≤ R) {k : ℕ} (hF : F.IsOuterLe k) :
    Gram.NormLe (X := A)
      (MvPowerSeries.monomial (pushMonomial (A := A) f m) (MvPowerSeries.coeff m F))
      (fun _ => R) (|MvPowerSeries.coeff m F| * R^(2*k)) := by
  have hh := normLe_monomial (ω := fun _ : Leg A B => R) (fun _ => by positivity)
    (pushMonomial (A := A) f m) (MvPowerSeries.coeff m F)
  apply normLe_mono hh
  by_cases hz : MvPowerSeries.coeff m F = 0
  · simp [hz]
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hletter (s : Sym2 (Leg A B)) : letterWeight (fun _ => R) s = R^2 := by
      induction s using Sym2.ind with
      | _ a b => simp [letterWeight,pow_two]
    unfold monomialWeight
    simp only [hletter, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [← Finset.mul_sum]
    change R^(2*((pushMonomial (A := A) f m).sum (fun _ k => k))) ≤ _
    rw [pushMonomial_degree]
    exact pow_le_pow_right₀ hR (Nat.mul_le_mul_left _ (hF m hz).2)

theorem pushOuter_degree (f : Y → B) {F : Gram X Y} {k : ℕ} (hF : F.IsOuterLe k) :
    (pushOuter A f F).IsOuterLe k := by
  intro m hm
  have hne : ∃ j : Monomial X Y, MvPowerSeries.coeff j F ≠ 0 ∧
      pushMonomial (A := A) f j = m := by
    by_contra hn
    apply hm
    change (∑' j : Monomial X Y, MvPowerSeries.coeff m
      (MvPowerSeries.monomial (pushMonomial (A := A) f j) (MvPowerSeries.coeff j F))) = 0
    rw [tsum_congr (g := fun _ => (0:ℝ)) ?_,tsum_zero]
    intro j
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with hj
    · by_contra h
      exact hn ⟨j,h,hj.symm⟩
    · rfl
  obtain ⟨j,hj,rfl⟩ := hne
  refine ⟨pushMonomial_outer f (hF j hj).1,?_⟩
  rw [pushMonomial_degree]
  exact (hF j hj).2

theorem pushOuter_eval {n k : ℕ} (f : Y → B) {F : Gram X Y}
    (hF : F.IsOuterLe k) (hs : Summable (fun m => |MvPowerSeries.coeff m F|))
    (e : Amb n) (v : B → Amb n) {R : ℝ} (hR : 1 ≤ R)
    (he : ‖e‖ ≤ R) (hv : ∀ b, ‖v b‖ ≤ R) :
    (pushOuter A f F).eval (legValue e v 0) =
      F.eval (legValue e (v ∘ f) 0) := by
  have hb (a : Leg A B) : ‖legValue e v 0 a‖ ≤ R := by
    cases a with
    | pole => exact he
    | out y => exact hv y
    | noise x => simpa [legValue] using zero_le_one.trans hR
  have h := Tools.gramEval_gramSum (ω := fun _ : Leg A B => R) (fun _ => by positivity)
    (fun m => pushOuter_summand (A := A) f m R hR hF) (hs.mul_right _)
    (legValue e v 0) hb
  rw [pushOuter,h.2.2]
  apply tsum_congr
  intro m
  by_cases hz : MvPowerSeries.coeff m F = 0
  · simp [hz,Gram.eval]
  · exact pushMonomial_eval f m (hF m hz).1 _ e v

end SigmaModel.DriftTorusMatch

