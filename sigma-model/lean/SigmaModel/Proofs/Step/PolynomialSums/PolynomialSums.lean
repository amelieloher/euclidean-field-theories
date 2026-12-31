module

public import SigmaModel.Proofs.Step.PolynomialSums.Spins
public import SigmaModel.Proofs.Step.PolynomialSums.Weights

/-!
# FormalPolynomialSums (L1917, L1943, L1962–L1963)

The uniform coefficient bounds permit summation against the corrected family weights, including the
compensating unit square of L1070–L1072.
-/

public section

namespace SigmaModel

open PolynomialSums

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']

private theorem uniform_poly_average (I : FormalInput G G') (o : G) {h : ℕ}
    (hrel : UniformVec (I.relative o)) :
    Uniform (fun r : Fin h → Site 0 0 × Site 0 0 =>
      ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
        formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2)))) := by
  let D (γ : Bool × Bool × Bool) (i : Fin h)
      (r : Fin h → Site 0 0 × Site 0 0) :=
    formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2))
  have hD (γ : Bool × Bool × Bool) (i : Fin h) : Uniform (D γ i) :=
    uniform_dot (uniform_vec_reindex hrel
      (fun r : Fin h → Site 0 0 × Site 0 0 => sqMap γ (r i).1))
      (uniform_vec_reindex hrel (fun r : Fin h → Site 0 0 × Site 0 0 => sqMap γ (r i).2))
  have hP (γ : Bool × Bool × Bool) : Uniform (fun r => ∏ i, D γ i r) :=
    uniform_prod Finset.univ (D γ) (fun i _ => hD γ i)
  have hS : Uniform (fun r => ∑ γ ∈ I.sym, ∏ i, D γ i r) :=
    uniform_sum I.sym (fun γ r => ∏ i, D γ i r) (fun γ _ => hP γ)
  exact uniform_smul hS (bounded_const ((I.sym.card : ℝ)⁻¹))

omit [AddCommGroup G] [AddCommGroup G'] in
private theorem weighted_coefficient_summable {ι : Type*} {a : ι → ℝ}
    {F : ι → Formal G G'} (ha : Summable fun r => |a r|) (hF : Uniform F)
    (j : ℕ) (m : Monomial G G') :
    Summable (fun r => |MvPowerSeries.coeff m (PowerSeries.coeff j (a r • F r))|) := by
  obtain ⟨C, _, hF⟩ := hF j m
  apply (ha.mul_right C).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro r
  simp only [PowerSeries.coeff_smul, MvPowerSeries.coeff_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hF r) (abs_nonneg _)

private theorem polynomial_summable (I : FormalInput G G') (o : G) {h : ℕ}
    {a : (Fin h → Site 0 0 × Site 0 0) → ℝ}
    (hrel : UniformVec (I.relative o)) (ha : Summable fun r => |a r|)
    (hc : Summable fun r => |a r * compensation r|) :
    Formal.SummableThrough 7 (fun r => a r • I.polyAt o r) := by
  let F (r : Fin h → Site 0 0 × Site 0 0) : Formal G G' :=
    ((I.sym.card : ℝ)⁻¹) • (∑ γ ∈ I.sym, ∏ i,
      formalDot (I.relative o (sqMap γ (r i).1)) (I.relative o (sqMap γ (r i).2)))
  have he (r : Fin h → Site 0 0 × Site 0 0) :
      a r • I.polyAt o r = a r • F r - (a r * compensation r) • I.square o := by
    simp only [FormalInput.polyAt, F, compensation]
    split_ifs <;> simp [smul_sub, mul_smul]
  intro j _ m
  have hF := weighted_coefficient_summable ha (uniform_poly_average I o hrel) j m
  have hS := weighted_coefficient_summable hc (uniform_const (I.square o)) j m
  simp only [he, map_sub]
  exact (hF.of_abs.sub hS.of_abs).abs

theorem FormalPolynomialSums.proof : FormalPolynomialSums.Stmt := by
  intro G G' _ _ I c B σ hc hσ _ _ hsmall hbox o p hp
  obtain ⟨ha, hcomp⟩ := family_summable (hσ p).le (hbox p hp)
  exact polynomial_summable I o (uniform_relative I o hc.le hsmall) ha hcomp

end SigmaModel
