module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialGeometry
public import SigmaModel.Proofs.Spin.ActionExpansion.Templates
public import SigmaModel.Proofs.Spin.ActionExpansion.LocalRead
public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialProduct

/-!
# Expansion of one polynomial shape

L3477 keeps the degree-two and degree-four order-one terms. The other
three polynomial orders start at the squared inverse strength.
-/

@[expose] public section

namespace SigmaModel.SpinActionExpansion

noncomputable section

def shapeGram {G : Type} [AddCommGroup G] [Fintype G] {h n : ℕ}
    (T : Periods G) (e : Sph n) (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent)
    (x : G) (z : G × Fin n → ℝ) : PolyLeg h × PolyLeg h → ℝ :=
  localGram (tangentFieldCLM e (z ∘ shapeSelect T r c x))

def shapeEval {G : Type} [AddCommGroup G] [Fintype G] {h n : ℕ}
    (T : Periods G) (e : Sph n) (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent)
    (s : ℝ) (z : G × Fin n → ℝ) : ℝ :=
  ∑ x, gramPolynomial h (s • shapeGram T e r c x z)

theorem quadratic_shape_expansion (n : ℕ) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (r : Fin 1 → Site 0 0 × Site 0 0) (c : ShapeComponent),
      ∃ a : (Fin 2 → G × Fin n) → ℝ,
        (∀ η o, 0 ≤ η →
          spinWickIncident (fun i j => T.dist i.1 j.1) η o a ≤ B *
            Real.exp (4 * η * (match c with | .inl _ => templateRadius r | .inr _ => 1))) ∧
        ∀ s R, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
            ErrorLe (fun v => shapeEval T e r c s v - s * spinWickEval a v) z
              ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ 4)) := by
  let M := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨δ,C,B,hδ,hC,hB,H⟩ := sum_linear_templates (J := PolyLeg 1 × Fin n)
    (E := Amb n) (gramPolynomial_analyticAt 1) M hM
  let W := (Fintype.card (PolyLeg 1 × Fin n) : ℝ) ^ 3 * B
  refine ⟨δ,C,W+1,hδ,hC,by positivity,?_⟩
  intro G _ _ T e r c
  have hL : ‖tangentFieldCLM (J := PolyLeg 1) e‖ ≤ M :=
    (tangentFieldCLM_norm_le _).trans (by unfold M; linarith)
  obtain ⟨a,ha,herr⟩ := H Finset.univ (shapeSelect T r c) (fun _ => tangentFieldCLM e)
    (fun _ _ => hL) (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
  refine ⟨a,?_,?_⟩
  · intro η o hη
    let D := match c with | .inl _ => templateRadius r | .inr _ => 1
    have hi := ha (fun i j => T.dist i.1 j.1) η (2 * D) hη (shapeSelect_injective T r c)
      (fun x _ i j => shapeSelect_diameter T r c x i j) o
    simp only [one_mul, show η * (2 * (2 * D)) = 4 * η * D by ring] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_nonneg _))
  · intro s R hs hR hsmall z hz
    have he := herr s R hs hR hsmall z hz
    have hz0 : gramPolynomial 1 0 = 0 := by simp [gramPolynomial_one, gramRelative_zero]
    simpa only [shapeEval, shapeGram, hz0, sub_zero, one_mul, abs_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one] using he

theorem quartic_shape_expansion (n : ℕ) :
    ∃ δ C B : ℝ, 0 < δ ∧ 0 < C ∧ 0 < B ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (r : Fin 2 → Site 0 0 × Site 0 0) (c : ShapeComponent),
      ∃ a : (Fin 4 → G × Fin n) → ℝ,
        (∀ η o, 0 ≤ η →
          spinWickIncident (fun i j => T.dist i.1 j.1) η o a ≤ B *
            Real.exp (8 * η * (match c with | .inl _ => templateRadius r | .inr _ => 1))) ∧
        ∀ s R, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
            ErrorLe (fun v => shapeEval T e r c s v / s - s * spinWickEval a v) z
              ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ 6)) := by
  let M := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨δ,C,B,hδ,hC,hB,H⟩ := sum_analytic_templates (J := PolyLeg 2 × Fin n)
    (E := Amb n) (gramPolynomial_analyticAt 2) M hM
  let W := (Fintype.card (PolyLeg 2 × Fin n) : ℝ) ^ 5 * B
  refine ⟨δ,C,W+1,hδ,hC,by positivity,?_⟩
  intro G _ _ T e r c
  have hL : ‖tangentFieldCLM (J := PolyLeg 2) e‖ ≤ M :=
    (tangentFieldCLM_norm_le _).trans (by unfold M; linarith)
  obtain ⟨a,ha,herr⟩ := H Finset.univ (shapeSelect T r c) (fun _ => tangentFieldCLM e)
    (fun _ _ => hL) (fun _ => 1) 1 zero_le_one (fun _ _ => by norm_num)
  refine ⟨a,?_,?_⟩
  · intro η o hη
    let D := match c with | .inl _ => templateRadius r | .inr _ => 1
    have hi := ha (fun i j => T.dist i.1 j.1) η (2 * D) hη (shapeSelect_injective T r c)
      (fun x _ i j => shapeSelect_diameter T r c x i j) o
    simp only [one_mul, show η * (4 * (2 * D)) = 8 * η * D by ring] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_nonneg _))
  · intro s R hs hR hsmall z hz
    have he := herr s R hs hR hsmall z hz
    simpa only [shapeEval, shapeGram, gramPolynomial_two_zero, gramPolynomial_two_fderiv_zero,
      zero_apply, sub_zero, one_mul, abs_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_div] using he

theorem higher_shape_bound (n h : ℕ) (hh : 0 < h) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G) (e : Sph n)
        (r : Fin h → Site 0 0 × Site 0 0) (c : ShapeComponent),
        ∀ s R : ℝ, 0 < s → 1 ≤ R → s * ((1 + Real.sqrt n) ^ 2 * R) ^ 2 < δ →
          ∀ z, ‖z‖ ≤ R →
            ErrorLe (fun v => s ^ (2 - (h : ℤ)) * shapeEval T e r c s v) z
              ((Fintype.card G : ℝ) * (C * s ^ 2 * R ^ (2*h))) := by
  let M := 1 + Real.sqrt n
  have hM : 1 ≤ M := by unfold M; linarith [Real.sqrt_nonneg (n : ℝ)]
  obtain ⟨δ,C,hδ,hC,H⟩ := gramPolynomial_product_bound (J := PolyLeg h × Fin n)
    (E := Amb n) h hh M hM
  refine ⟨δ,C,hδ,hC,?_⟩
  intro G _ _ T e r c s R hs hR hsmall z hz
  have hL : ‖tangentFieldCLM (J := PolyLeg h) e‖ ≤ M :=
    (tangentFieldCLM_norm_le _).trans (by unfold M; linarith)
  have hlocal (x : G) : ErrorLe (fun v => gramPolynomial h (s • shapeGram T e r c x v))
      z (C * (s * R ^ 2) ^ h) := by
    let P := restrictCLM (shapeSelect (n := n) T r c x)
    have hp := restrictCLM_norm (shapeSelect (n := n) T r c x)
    have hz' := ((P.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hp)).trans hz
    have he := ErrorLe.comp P hp (H (tangentFieldCLM e) hL s R hs hR hsmall (P z) hz')
    have heq : (fun v => gramPolynomial h (s • shapeGram T e r c x v)) =
        (fun y => gramPolynomial h (s • localGram (tangentFieldCLM e y))) ∘ P := by
      funext v
      simp only [Function.comp_apply, P, restrictCLM_apply, shapeGram]
    rw [heq]
    exact he
  have he := (ErrorLe.sum Finset.univ (fun x _ => hlocal x)).smul (s ^ (2 - (h : ℤ)))
  have hscale : s ^ (2 - (h : ℤ)) * (s * R ^ 2) ^ h = s ^ 2 * R ^ (2*h) := by
    rw [zpow_sub₀ hs.ne', zpow_natCast, mul_pow, ← pow_mul]
    norm_num
    field_simp
  simp only [abs_of_nonneg (zpow_nonneg hs.le _), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at he
  unfold shapeEval
  refine he.mono (le_of_eq ?_)
  calc
    _ = (Fintype.card G : ℝ) * C * (s ^ (2 - (h : ℤ)) * (s * R ^ 2) ^ h) := by ring
    _ = _ := by rw [hscale]; ring

end

end SigmaModel.SpinActionExpansion

