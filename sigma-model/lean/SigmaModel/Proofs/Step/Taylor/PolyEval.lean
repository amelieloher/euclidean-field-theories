module

public import SigmaModel.Proofs.Tools.GramNorm.Evaluation
public import SigmaModel.Proofs.Step.FormalContraction.FamilyBounds
public import SigmaModel.Proofs.Step.PolynomialSums.Weights
public import SigmaModel.Proofs.Step.WindowRetained.PolynomialEval
public import SigmaModel.Proofs.Step.LowExpansion.EvalAlgebra

/-! Absolute evaluation of an output polynomial, ModelTaylor (L2081–L2088). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical FormalBoundsEstimates FormalContraction PolynomialSums

@[expose] noncomputable def gramSquare : Gram Lattice Lattice :=
  (1 / 4 : ℝ) • ∑ i : Fin 2,
    (letter (.out (unitStep i)) (.out (unitStep i)) +
      letter (.out (-unitStep i)) (.out (-unitStep i)))

@[expose] noncomputable def gramAtom (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) : Gram Lattice Lattice :=
  (sym.card : ℝ)⁻¹ • (∑ γ ∈ sym, ∏ i,
    letter (.out (toLattice (sqMap γ (r i).1))) (.out (toLattice (sqMap γ (r i).2)))) -
      compensation r • gramSquare

theorem gramAtom_norm (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (r : Fin h → Site 0 0 × Site 0 0) {R : ℝ} (hR : 1 ≤ R) :
    (gramAtom sym r).NormLe (fun _ => R) (R ^ (2 * h) + |compensation r| * R ^ 2) := by
  let ω : Leg Lattice Lattice → ℝ := fun _ => R
  have hω : ∀ a, 0 ≤ ω a := fun _ => zero_le_one.trans hR
  have hl (x y : Lattice) : (letter (.out x) (.out y)).NormLe ω (R ^ 2) := by
    simpa [ω, pow_two] using Tools.normLe_letter hω hR (.out x) (.out y)
  have hS : gramSquare.NormLe ω (R ^ 2) := by
    unfold gramSquare
    have H := normLe_sum (ω := ω)
      (F := fun i : Fin 2 => letter (.out (unitStep i)) (.out (unitStep i)) +
        letter (.out (-unitStep i)) (.out (-unitStep i)))
      (b := fun _ => R ^ 2 + R ^ 2) hω Finset.univ
      (fun i _ => normLe_add (hl (unitStep i) (unitStep i)) (hl (-unitStep i) (-unitStep i)))
    apply normLe_mono (normLe_smul H (1 / 4))
    norm_num
    ring_nf
    exact le_rfl
  have hP (γ : Bool × Bool × Bool) :
      (∏ i, (letter (.out (toLattice (sqMap γ (r i).1)))
        (.out (toLattice (sqMap γ (r i).2))))).NormLe ω (R ^ (2 * h)) := by
    have hh := norm_prod (ω := ω) (B := fun _ : Fin h => R ^ 2) hω Finset.univ
      (fun i _ => hl (toLattice (sqMap γ (r i).1))
        (toLattice (sqMap γ (r i).2)))
    simpa [← pow_mul] using hh
  have hA := normLe_sum (ω := ω) hω sym (fun γ _ => hP γ)
  have hA' : ((sym.card : ℝ)⁻¹ • (∑ γ ∈ sym, ∏ i,
      letter (.out (toLattice (sqMap γ (r i).1)))
        (.out (toLattice (sqMap γ (r i).2))))).NormLe ω (R ^ (2 * h)) := by
    apply normLe_mono (normLe_smul hA _)
    rw [abs_of_nonneg (by positivity), Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    by_cases hs : sym.card = 0
    · simp [hs]
      positivity
    · rw [inv_mul_cancel₀ (by exact_mod_cast hs), one_mul]
  exact normLe_sub hA' (normLe_smul hS _)

theorem polySeries_sum (sym : Finset (Bool × Bool × Bool)) {h : ℕ}
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) :
    polySeries sym a = gramSum fun r => a r • gramAtom sym r := by
  unfold polySeries gramAtom compensation gramSquare
  funext r
  split_ifs <;> simp

/-- The extracted polynomial series may be evaluated by summing its individual compensated terms. -/
theorem polySeries_eval_sum {n h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (a : (Fin h → Site 0 0 × Site 0 0) → ℝ) {σ N R : ℝ}
    (hσ : 0 ≤ σ) (ha : FamilyLe σ N a) (hR : 1 ≤ R)
    (φ : Leg Lattice Lattice → Amb n) (hφ : ∀ l, ‖φ l‖ ≤ R) :
    (polySeries sym a).HasEval φ ∧
      (polySeries sym a).eval φ = ∑' r, a r * (gramAtom sym r).eval φ := by
  obtain ⟨hs, hc⟩ := family_summable hσ ha
  let b := fun r => |a r| * (R ^ (2 * h) + |compensation r| * R ^ 2)
  have hb : Summable b := by
    simp only [b, mul_add, ← mul_assoc, ← abs_mul]
    exact (hs.mul_right _).add (hc.mul_right _)
  have hN (r : Fin h → Site 0 0 × Site 0 0) :
      (a r • gramAtom sym r).NormLe (fun _ => R) (b r) :=
    normLe_smul (gramAtom_norm sym r hR) _
  have H := Tools.gramEval_gramSum (fun _ => zero_lt_one.trans_le hR) hN hb φ hφ
  rw [polySeries_sum]
  refine ⟨H.1, H.2.2.trans ?_⟩
  apply tsum_congr
  intro r
  exact (LowExpansionAux.hasEval_smul _ (Tools.normLe_eval
    (gramAtom_norm sym r hR) φ hφ).1).2

/-- The evaluated atom is the compensated tangent polynomial in its external vectors. -/
theorem gramAtom_eval {n h : ℕ} (sym : Finset (Bool × Bool × Bool))
    (r : Fin h → Site 0 0 × Site 0 0) (φ : Leg Lattice Lattice → Amb n) :
    (gramAtom sym r).eval φ =
      (∑ γ ∈ sym, ∏ i, inner ℝ (φ (.out (toLattice (sqMap γ (r i).1))))
        (φ (.out (toLattice (sqMap γ (r i).2))))) / sym.card -
      compensation r * ((∑ i : Fin 2, (‖φ (.out (unitStep i))‖ ^ 2 +
        ‖φ (.out (-unitStep i))‖ ^ 2)) / 4) := by
  let L := fun x y : Lattice =>
    (MvPolynomial.X s(Leg.out x, Leg.out y) : MvPolynomial (Sym2 (Leg Lattice Lattice)) ℝ)
  let A : MvPolynomial (Sym2 (Leg Lattice Lattice)) ℝ :=
    (sym.card : ℝ)⁻¹ • (∑ γ ∈ sym, ∏ i,
      L (toLattice (sqMap γ (r i).1)) (toLattice (sqMap γ (r i).2))) -
      compensation r • ((1 / 4 : ℝ) • ∑ i : Fin 2,
        (L (unitStep i) (unitStep i) + L (-unitStep i) (-unitStep i)))
  have hcoe : (A : Gram Lattice Lattice) = gramAtom sym r := by
    change MvPolynomial.coeToMvPowerSeries.ringHom A = _
    simp only [A, MvPolynomial.smul_eq_C_mul, map_sub, map_mul, map_sum, map_prod, map_add,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
    simp [gramAtom, gramSquare, L, letter, letterPoly, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply]
  rw [← hcoe, WindowRetained.eval_polynomial]
  simp only [A, L, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_sub,
    MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_sum, MvPolynomial.eval_prod,
    MvPolynomial.eval_add, MvPolynomial.eval_X, letterEval, Sym2.lift_mk,
    real_inner_self_eq_norm_sq]
  ring

end SigmaModel.ModelTaylorAux
