module

public import Phi44Eps.Statements.S5.FiniteStatements
public import Phi44Eps.Defs.S6.Signs
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Multilinear
import Phi44Eps.Proofs.S5.SignApproximation.Limit
import Phi44Eps.Proofs.S5.Signs.Normalisation
import Phi44Eps.Proofs.S5.Signs.SignSum
import Phi44Eps.Proofs.S6.Bubble.Block
import Phi44Eps.Proofs.S6.Lower.Proof
import Phi44Eps.Proofs.S6.Upper.Proof

/-!
# The coupling and the bubble in a finite ferromagnet (paper, proof of Proposition 6.1, lines 1184–1201)

`ferro_bounds`: for a finite ferromagnet at zero field with a transitive symmetry group, with `G(y) = E[φ(u)φ(y)]`, `χ = ∑ G` and `S = ∑_{x₂,x₃,x₄} V₂(u,x₂,x₃,x₄)`,
`χ⁴/4 ≤ (1/(3g) + ∑ G²) S ≤ 12 χ⁴`. For `g < ∞` this is the limit `N → ∞` of the bounds for blocks of signs; for `g = ∞` the field is `√b σ`, and the factor `√b` cancels.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.Bubble

variable {X : Type} [Fintype X] {g : ℝ≥0∞} {b : ℝ} {J : Matrix X X ℝ}

/-! ### Quartic spins -/

private theorem prod_expBounded {ι : Type*} (Q : Finset ι) (x : ι → X) :
    ∃ C : ℝ, ∀ φ : X → ℝ, |∏ i ∈ Q, φ (x i)| ≤ C * Real.exp (C * ∑ y, |φ y|) := by
  refine ⟨(#Q : ℝ) + 1, fun φ => ?_⟩
  have h0 : 0 ≤ ∑ y, |φ y| := sum_nonneg fun _ _ => abs_nonneg _
  have h1 (i : ι) : |φ (x i)| ≤ Real.exp (∑ y, |φ y|) :=
    (single_le_sum (f := fun y => |φ y|) (fun _ _ => abs_nonneg _) (mem_univ (x i))).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [abs_prod]
  calc ∏ i ∈ Q, |φ (x i)| ≤ ∏ _i ∈ Q, Real.exp (∑ y, |φ y|) := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h1 i
    _ = Real.exp (#Q * ∑ y, |φ y|) := by rw [prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((#Q + 1) * ∑ y, |φ y|) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h0)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_left (Nat.cast_nonneg _))

variable [DecidableEq X]

private theorem tendsto_moment (h0 : 0 < g) (h1 : g < ⊤) (hJ : IsFerromagnetic J) {ι : Type*} (Q : Finset ι) (x : ι → X) :
    Tendsto (fun N : ℕ => ∫ σ, ∏ i ∈ Q, signBlockSpin g N σ (x i) ∂signLaw (blockMatrix g J N)) atTop (𝓝 (∫ φ, ∏ i ∈ Q, φ (x i) ∂ferroLaw g b J 0)) := by
  have h := ((signApproximation X g b h0 h1 J hJ).2 0 (fun φ => ∏ i ∈ Q, φ (x i)) (by fun_prop) (prod_expBounded Q x)).2.2
  have e (N : ℕ) : blockSignLaw g J 0 N = signLaw (blockMatrix g J N) := by
    rw [blockSignLaw]
    congr 1
    funext p
    simp
  simpa only [e] using h

private theorem tendsto_blockScale (g : ℝ≥0∞) : Tendsto (fun N : ℕ => N * blockScale g N ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => ((3 * g.toReal) ^ (-(1 / 4 : ℝ))) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).const_mul (((3 * g.toReal) ^ (-(1 / 4 : ℝ))) ^ 2)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [blockScale, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 4 : ℝ))) 2, ← Real.rpow_mul hN'.le, mul_left_comm]
  congr 1
  rw [show (-(1 / 2 : ℝ)) = 1 + -(3 / 4 : ℝ) * ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hN', Real.rpow_one]

private theorem tendsto_ratio : Tendsto (fun N : ℕ => (N : ℝ) / (N - 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => 1 + ((N : ℝ) - 1)⁻¹) atTop (𝓝 (1 + 0)) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_natCast_atTop_atTop)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

private theorem ferro_bounds_quartic (h0 : 0 < g) (h1 : g < ⊤) (hJ : IsFerromagnetic J) (hT : HasTransitiveSymmetry J) (u : X) :
    (∑ y, pairMoment (ferroLaw g b J 0) u y) ^ 4 / 4 ≤
        ((3 * g.toReal)⁻¹ + ∑ y, pairMoment (ferroLaw g b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw g b J 0) ![u, x₂, x₃, x₄] ∧
      ((3 * g.toReal)⁻¹ + ∑ y, pairMoment (ferroLaw g b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw g b J 0) ![u, x₂, x₃, x₄] ≤
        12 * (∑ y, pairMoment (ferroLaw g b J 0) u y) ^ 4 := by
  have hG (y : X) : Tendsto (fun N : ℕ => ∫ σ, signBlockSpin g N σ u * signBlockSpin g N σ y ∂signLaw (blockMatrix g J N)) atTop
      (𝓝 (pairMoment (ferroLaw g b J 0) u y)) := by
    simpa [Fin.prod_univ_two, pairMoment] using tendsto_moment (b := b) h0 h1 hJ univ ![u, y]
  have hS (x : Fin 4 → X) : Tendsto (fun N : ℕ => -jointCumulant (signLaw (blockMatrix g J N)) fun i σ => signBlockSpin g N σ (x i)) atTop
      (𝓝 (signedCumulant (ferroLaw g b J 0) x)) := by
    simp only [signedCumulant, Fintype.card_fin, Nat.reduceDiv, Nat.reduceSub, pow_one, neg_one_mul]
    exact (tendsto_finsetSum _ fun P _ => (tendsto_finsetProd _ fun Q _ => tendsto_moment h0 h1 hJ Q x).const_mul _).neg
  have hS' := tendsto_finsetSum univ fun x₂ _ => tendsto_finsetSum univ fun x₃ _ => tendsto_finsetSum univ fun x₄ _ => hS ![u, x₂, x₃, x₄]
  have hχ := ((tendsto_finsetSum univ fun y _ => hG y).pow 4)
  have hB := ((tendsto_finsetSum (univ.erase u) fun y _ => (hG y).pow 2).const_add (3 * g.toReal)⁻¹).add
    (tendsto_ratio.mul (((hG u).sub (tendsto_blockScale g)).pow 2))
  rw [sub_zero, one_mul, add_assoc, sum_erase_add _ _ (mem_univ u)] at hB
  have hev : ∀ᶠ N : ℕ in atTop, 2 ≤ N ∧ IsFerromagnetic (blockMatrix g J N) := by
    filter_upwards [eventually_ge_atTop 2, (signApproximation X g b h0 h1 J hJ).1] with N hN hp
    refine ⟨hN, Matrix.IsSymm.ext fun p q => ?_, fun p q _ => hp p q⟩
    simp only [blockMatrix, hJ.1.apply p.1 q.1, eq_comm (a := q.1)]
  constructor
  · exact le_of_tendsto_of_tendsto (hχ.div_const 4) (hB.mul hS') (hev.mono fun N h => (block_bounds h.2 hT h0 h1 h.1 u).1)
  · exact le_of_tendsto_of_tendsto (hB.mul hS') (hχ.const_mul 12) (hev.mono fun N h => (block_bounds h.2 hT h0 h1 h.1 u).2)

/-! ### The Ising model -/

omit [DecidableEq X] in
private theorem integral_ising (hb : 0 < b) {F : (X → ℝ) → ℝ} (hF : Continuous F) :
    ∫ φ, F φ ∂ferroLaw ⊤ b J 0 = ∫ σ, F (fun x => √b * σ x) ∂signLaw (b • J) := by
  rw [(isingNormalisation X b hb J 0).2, smul_zero]
  have hm : Measurable fun (σ : X → ℝ) x => √b * σ x := by fun_prop
  exact integral_map hm.aemeasurable hF.aestronglyMeasurable

omit [DecidableEq X] in
private theorem ferro_bounds_ising (hb : 0 < b) (hJ : IsFerromagnetic J) (hT : HasTransitiveSymmetry J) (u : X) :
    (∑ y, pairMoment (ferroLaw ⊤ b J 0) u y) ^ 4 / 4 ≤
        (∑ y, pairMoment (ferroLaw ⊤ b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw ⊤ b J 0) ![u, x₂, x₃, x₄] ∧
      (∑ y, pairMoment (ferroLaw ⊤ b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw ⊤ b J 0) ![u, x₂, x₃, x₄] ≤
        12 * (∑ y, pairMoment (ferroLaw ⊤ b J 0) u y) ^ 4 := by
  classical
  have hJb : IsFerromagnetic (b • J) := ⟨hJ.1.smul b, fun x y h => mul_nonneg hb.le (hJ.2 x y h)⟩
  have hTb : HasTransitiveSymmetry (b • J) := fun x y => by
    obtain ⟨τ, h1, h2⟩ := hT x y
    exact ⟨τ, h1, fun a c => by simp only [Matrix.smul_apply, h2]⟩
  have hG (y : X) : pairMoment (ferroLaw ⊤ b J 0) u y = b * signTwoPoint (b • J) u y := by
    rw [pairMoment, integral_ising hb (by fun_prop), signTwoPoint, ferroTwoPoint, ferroExpect, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change √b * σ u * (√b * σ y) = b * (σ u * σ y)
    rw [mul_mul_mul_comm, Real.mul_self_sqrt hb.le]
  have hV (x : Fin 4 → X) : signedCumulant (ferroLaw ⊤ b J 0) x = b ^ 2 * signedCumulant (signLaw (b • J)) x := by
    have h := (jointCumulantMultilinear _ (signLaw (b • J)) (Fin 4) Unit (fun _ _ => √b) (fun i _ σ => σ (x i))
      fun c Q => Signs.integrable_ferroLaw_top _ _ _ _).2
    simp only [univ_unique, sum_singleton, prod_const, card_univ, Fintype.card_fin] at h
    have e : jointCumulant (ferroLaw ⊤ b J 0) (fun i φ => φ (x i)) = jointCumulant (signLaw (b • J)) fun i σ => √b * σ (x i) := by
      unfold jointCumulant
      refine sum_congr rfl fun P _ => congrArg _ (prod_congr rfl fun Q _ => ?_)
      exact integral_ising hb (F := fun φ => ∏ i ∈ Q, φ (x i)) (by fun_prop)
    have hs : √b ^ 4 = b ^ 2 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hb.le]
    rw [signedCumulant, e, h, hs, signedCumulant]
    ring
  obtain ⟨-, hl⟩ := signBoundsLower X _ hJb hTb u
  have hu := signBoundsUpper X _ hJb hTb u
  have hB1 : 0 < ∑ q, signTwoPoint (b • J) u q ^ 2 := by
    refine sum_pos' (fun _ _ => sq_nonneg _) ⟨u, mem_univ _, ?_⟩
    have h1 : signTwoPoint (b • J) u u = 1 := by
      rw [signTwoPoint, ferroTwoPoint, Signs.ferroExpect_top]
      simp only [Signs.signField_mul_self zero_le_one, mul_one]
      exact div_self (Signs.sum_signWeight_pos _ _ _).ne'
    rw [h1]
    norm_num
  simp only [hG, hV, mul_pow, ← mul_sum]
  set χ := ∑ q, signTwoPoint (b • J) u q
  set B' := ∑ q, signTwoPoint (b • J) u q ^ 2
  set S' := ∑ v₂, ∑ v₃, ∑ v₄, signedCumulant (signLaw (b • J)) ![u, v₂, v₃, v₄]
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ hB1] at hu
  have hK : 0 ≤ b ^ 4 := by positivity
  constructor
  · calc _ = b ^ 4 * (χ ^ 4 / 4) := by ring
      _ ≤ b ^ 4 * (B' * S') := mul_le_mul_of_nonneg_left (by linarith) hK
      _ = _ := by ring
  · calc _ = b ^ 4 * (S' * B') := by ring
      _ ≤ b ^ 4 * (12 * χ ^ 4) := mul_le_mul_of_nonneg_left hu hK
      _ = _ := by ring

omit [DecidableEq X] in
/-- **The coupling and the bubble in a finite ferromagnet** with a transitive symmetry group. -/
theorem ferro_bounds (hgb : IsFerroParam g b) (hJ : IsFerromagnetic J) (hT : HasTransitiveSymmetry J) (u : X) :
    (∑ y, pairMoment (ferroLaw g b J 0) u y) ^ 4 / 4 ≤
        (((3 * g)⁻¹).toReal + ∑ y, pairMoment (ferroLaw g b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw g b J 0) ![u, x₂, x₃, x₄] ∧
      (((3 * g)⁻¹).toReal + ∑ y, pairMoment (ferroLaw g b J 0) u y ^ 2) * ∑ x₂, ∑ x₃, ∑ x₄, signedCumulant (ferroLaw g b J 0) ![u, x₂, x₃, x₄] ≤
        12 * (∑ y, pairMoment (ferroLaw g b J 0) u y) ^ 4 := by
  classical
  rcases eq_or_ne g ⊤ with rfl | hg
  · have e : ((3 * (⊤ : ℝ≥0∞))⁻¹).toReal = 0 := by simp
    rw [e, zero_add]
    exact ferro_bounds_ising (hgb.2 rfl) hJ hT u
  · have e : ((3 * g)⁻¹).toReal = (3 * g.toReal)⁻¹ := by simp [ENNReal.toReal_inv, ENNReal.toReal_mul]
    rw [e]
    exact ferro_bounds_quartic hgb.1 hg.lt_top hJ hT u

end Phi44Eps.Proofs.Bubble
