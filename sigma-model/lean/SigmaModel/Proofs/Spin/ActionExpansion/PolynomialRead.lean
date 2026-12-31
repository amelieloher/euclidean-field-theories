module

public import SigmaModel.Proofs.Spin.ActionExpansion.PolynomialShape
public import SigmaModel.Proofs.Spin.ActionExpansion.ActionParts
public import SigmaModel.Proofs.Spin.ActionExpansion.Displacements
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry

/-!
# Readout of the compensated polynomials for SpinActionExpansion

L3260 and L3477. Express each symmetry term and each compensation term
as one local Gram template and fold it onto the fine torus.
-/

public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

open LocSiteSums

private theorem polyTerm_components {h n : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn sym r o q = ∑ c : ShapeComponent, shapeWeight sym r c *
      ∏ j : Fin h, inner ℝ
        (tangAt q o (o + toPlane (shapeOffset r c (.inr (j, 0)))))
        (tangAt q o (o + toPlane (shapeOffset r c (.inr (j, 1))))) := by
  classical
  rw [Fintype.sum_sum_type]
  unfold polyTermOn
  have hp (v : Site 0 0) : toPlane (toLattice v) = v := by cases v; rfl
  simp only [shapeWeight, shapeOffset, Sum.elim_inl, Sum.elim_inr, ite_true,
    one_ne_zero, ite_false, hp, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.mul_sum, div_eq_inv_mul]
  rw [sub_eq_add_neg]
  congr 1
  split_ifs with hh
  · subst h
    simp only [Fin.prod_univ_one, unitSquare, real_inner_self_eq_norm_sq]
    have hstep (j : Fin 2) : toPlane (unitStep j) = step 0 0 j := by
      fin_cases j <;> rfl
    have hneg (j : Fin 2) : toPlane (-unitStep j) = -step 0 0 j := by
      fin_cases j <;> rfl
    simp [hstep, hneg, sub_eq_add_neg, Fintype.sum_prod_type]
    ring
  · simp [hh]

private theorem read_shape {G : Type} [AddCommGroup G] [Fintype G] {h n : ℕ}
    (T : Periods G) (e : Sph n) (r : Fin h → Site 0 0 × Site 0 0)
    (c : ShapeComponent) (x : G) (z : G × Fin n → ℝ) (g σ : ℝ)
    (hσ : 0 < σ) (hclip : ∀ y, ‖spinChartProject e z y‖ ≤ σ ^ 20)
    (hsmall : ∀ y, ‖g • spinChartProject e z y‖ ≤ 1) :
    let q := fun y => spinChartReadAmbient e g σ z (T.proj (toLattice y))
    let o := toPlane (T.lift x)
    gramPolynomial h (g ^ 2 • shapeGram T e r c x z) =
      ∏ j : Fin h, inner ℝ
        (tangAt q o (o + toPlane (shapeOffset r c (.inr (j, 0)))))
        (tangAt q o (o + toPlane (shapeOffset r c (.inr (j, 1))))) := by
  intro q o
  let atSite (i : PolyLeg h) := x + T.proj (shapeOffset r c i)
  let u (i : PolyLeg h) := g • spinChartProject e z (atSite i)
  have hU : tangentGram u = g ^ 2 • shapeGram T e r c x z := by
    ext ⟨i,j⟩
    simp [tangentGram, u, atSite, shapeGram, localGram, tangentFieldCLM_apply,
      spinChartProject, shapeSelect, real_inner_smul_left, real_inner_smul_right, pow_two]
    ring
  rw [← hU, gramPolynomial_eq_relative u (by apply hsmall)]
  have hv (i : PolyLeg h) :
      (q (o + toPlane (shapeOffset r c i)) : Amb n) = Bg.spinGraphChart e (u i) := by
    have hpos : T.proj (toLattice (o + toPlane (shapeOffset r c i))) = atSite i := by
      simp [o, atSite, toLattice_add, toLattice_toPlane, map_add, T.proj_lift]
    simp only [q, hpos, spinChartReadAmbient, u]
    exact chartPoint_eq_graph e hσ _ (hclip _) (hsmall _)
  have h0 : (q o : Amb n) = Bg.spinGraphChart e (u (.inl ())) := by
    have he := hv (.inl ())
    have hzero : toPlane (0 : Lattice) = 0 := rfl
    simpa only [shapeOffset, Sum.elim_inl, hzero, add_zero] using he
  simp only [tangAt, tang, hv, h0]
  rfl

theorem folded_poly_read {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ}
    (T : Periods G) (K : StepRules) (i : ℕ) (σ b g : ℝ) (e : Sph n)
    (z : G × Fin n → ℝ) (hσ : 0 < σ)
    (hclip : ∀ y, ‖spinChartProject e z y‖ ≤ σ ^ 20)
    (hsmall : ∀ y, ‖g • spinChartProject e z y‖ ≤ 1) :
    spinActionFold T (polyPart K i σ b) (spinChartReadAmbient e g σ z) =
      ∑ p ∈ polyOrders, b ^ ((p.2 : ℤ) - p.1) *
        ∑ r ∈ cutTemplates σ p.2,
          if (∑ j, (euclNorm (toLattice (r j).1) + euclNorm (toLattice (r j).2))) ≤ σ ^ 5 then
            K.poly i p.1 p.2 r * ∑ c : ShapeComponent, shapeWeight K.sym r c *
              shapeEval T e r c (g ^ 2) z
          else 0 := by
  classical
  simp only [spinActionFold, polyPart, tsum_cutTemplates]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · simp only [← Finset.mul_sum, polyTerm_components, shapeEval]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [read_shape T e r c x z g σ hσ hclip hsmall]
  · simp

end

end SigmaModel.SpinActionExpansion
