module

public import SigmaModel.Statements.Tilt.Moments

/-! Simultaneous uniform monomial tests on finite windows, P2:L5288–5298,L5424. -/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace SigmaModel.TiltMomentTransport

open Compact Stiff Cal Tilt

variable {r : Rules} {H : ℝ} {j : ℕ}

/-- A test on one admissible Cal experiment and anchor square. -/
abbrev TiltTest (j : ℕ) :=
  ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
    Reference D true → j ≤ s.J → Measure (Run s true) →
    s.LevelSite true (Fin.last s.J) → ℕ → Prop

private theorem uniform_and {P Q : TiltTest j}
    (hP : UniformTilts r H j P) (hQ : UniformTilts r H j Q) :
    UniformTilts r H j (fun s hs D E hj T o h => P s hs D E hj T o h ∧ Q s hs D E hj T o h) := by
  obtain ⟨a, b, c, ha, hb, hc, hP⟩ := hP
  obtain ⟨d, e, f, -, _, hf, hQ⟩ := hQ
  refine ⟨max a d, max b e, min c f, ha.trans_le (le_max_left _ _),
    hb.trans (le_max_left _ _), lt_min hc hf, ?_⟩
  intro s hs D hH hβ hj E hE hS o h hh hside T _ hk
  have hc' := hk.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_left c f) (sq_nonneg _)))
  have hf' := hk.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (min_le_right c f) (sq_nonneg _)))
  exact ⟨hP s hs D hH ((le_max_left _ _).trans hβ) hj E hE hS o h
      ((le_max_left _ _).trans hh) hside T hc',
    hQ s hs D hH ((le_max_right _ _).trans hβ) hj E hE hS o h
      ((le_max_right _ _).trans hh) hside T hf'⟩

/-- Finitely many uniform tests can be made to hold under common size and entropy thresholds. -/
theorem uniformTilts_finset {ι : Type*} (U : Finset ι) {P : ι → TiltTest j}
    (hP : ∀ a ∈ U, UniformTilts r H j (P a)) :
    UniformTilts r H j (fun s hs D E hj T o h => ∀ a ∈ U, P a s hs D E hj T o h) := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, H, 1, by simp, le_rfl, by norm_num, by simp⟩
  | @insert a U ha ih =>
    have h := uniform_and (hP a (Finset.mem_insert_self _ _))
      (ih fun b hb => hP b (Finset.mem_insert_of_mem hb))
    obtain ⟨h₀, β₀, ε, h₀pos, hβ, hε, hall⟩ := h
    refine ⟨h₀, β₀, ε, h₀pos, hβ, hε, fun s hs D hH hβs hj E hE hS o h hh hz T _ hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hall s hs D hH hβs hj E hE hS o h hh hz T hk
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h₁
    · exact h₂ b hb

/-- A monomial family chosen at the dimension of the rules. -/
noncomputable def testPolynomial {A : Finset (Site 0 0)} {d K : ℕ}
    (b : A × Fin d → Fin (K+1)) (n : ℕ) : MvPolynomial (A × Fin n) ℝ :=
  if h : n = d then ∏ l : A × Fin n, MvPolynomial.X l ^ (b (h ▸ l) : ℕ) else 0

/-- The spatial mean of each moment difference on the mapped laws is a polynomial
mean gap on the common source. -/
theorem monomial_gaps {Ω : Type*} [MeasurableSpace Ω] {R d n K : ℕ}
    {A : Finset (Site 0 0)} (hn : n = d) (P T : Measure Ω) (U : Finset (Site R R))
    (f : Site R R → Ω → EuclideanSpace ℝ (A × Fin n))
    (hf : ∀ x, Measurable (f x)) {δ : ℝ}
    (htest : ∀ b : A × Fin d → Fin (K+1),
      meanGap P T U (fun x z => MvPolynomial.eval (f x z) (testPolynomial b n)) ≤ δ)
    (a : A × Fin n → ℕ) (ha : ∀ l, a l ≤ K) :
    (∑ x : U, |(∫ v, ∏ l, v l ^ a l ∂T.map (f x.val)) -
      (∫ v, ∏ l, v l ^ a l ∂P.map (f x.val))|) / (Fintype.card U : ℝ) ≤ δ := by
  subst n
  let b (l : A × Fin d) : Fin (K+1) := ⟨a l, Nat.lt_succ_of_le (ha l)⟩
  have hm : Continuous (fun v : EuclideanSpace ℝ (A × Fin d) => ∏ l, v l ^ a l) :=
    continuous_finsetProd _ fun l _ => (PiLp.continuous_apply 2 _ l).pow (a l)
  simp only [integral_map (hf _).aemeasurable hm.aestronglyMeasurable, Fintype.card_coe,
    Finset.univ_eq_attach]
  rw [Finset.sum_attach U (fun x =>
    |(∫ z, ∏ l, f x z l ^ a l ∂T) - (∫ z, ∏ l, f x z l ^ a l ∂P)|)]
  simpa only [meanGap, testPolynomial, dite_true, MvPolynomial.eval_prod, MvPolynomial.eval_pow,
    MvPolynomial.eval_X, b] using htest b

end SigmaModel.TiltMomentTransport
