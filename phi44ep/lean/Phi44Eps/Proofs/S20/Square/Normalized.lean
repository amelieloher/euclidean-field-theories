module

public import Phi44Eps.Statements.S20.GainStatements
import Phi44Eps.Proofs.S20.Square.Gaussian
import Phi44Eps.Proofs.S20.Square.Comparison
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Comparison to a Gaussian pair with bounded variance

The variables in line 9010 are normalized by their length scales and weights.
The Gaussian means and the fourth moments of the two differences are small.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Phi44Eps.Proofs.LowerSquare

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private theorem centred_fourth {X : Ω → ℝ} (h : HasGaussianLaw X P)
    (hm : ∫ ω, X ω ∂P = 0) :
    Integrable (fun ω => X ω ^ 4) P ∧ ∫ ω, X ω ^ 4 ∂P = 3 * Var[X; P] ^ 2 := by
  have hp : HasGaussianLaw (fun ω => (X ω, X ω)) P :=
    h.map_fun ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ))
  have hw := wick_pair hp hm hm
  rw [covariance_self h.aemeasurable] at hw
  have he : (fun ω => X ω ^ 2 * X ω ^ 2) = fun ω => X ω ^ 4 := by
    funext ω
    ring
  rw [he] at hw
  exact ⟨hw.1, hw.2.trans (by ring)⟩

private theorem shifted_error [IsProbabilityMeasure P] {U X : Ω → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hUm : AEMeasurable U P) (hXm : AEMeasurable X P)
    (hD : Integrable (fun ω => |U ω - X ω| ^ 4) P)
    (hD' : ∫ ω, |U ω - X ω| ^ 4 ∂P ≤ δ ^ 4)
    (hm : |∫ ω, X ω ∂P| ≤ δ) :
    Integrable (fun ω => ((U ω - X ω + ∫ z, X z ∂P) / δ) ^ 4) P ∧
      ∫ ω, ((U ω - X ω + ∫ z, X z ∂P) / δ) ^ 4 ∂P ≤ 32 := by
  let m := ∫ z, X z ∂P
  let D := fun ω => ((U ω - X ω + m) / δ) ^ 4
  let M := fun ω => 16 * (δ ^ 4)⁻¹ * (|U ω - X ω| ^ 4 + |m| ^ 4)
  have hM : Integrable M P := (hD.add (integrable_const _)).const_mul _
  have hpoint (ω : Ω) : D ω ≤ M ω := by
    let b := |U ω - X ω|
    let c := |m|
    let a := max b c
    have hb : b ≤ a := le_max_left _ _
    have hc : c ≤ a := le_max_right _ _
    have ha : 0 ≤ a := (abs_nonneg _).trans hb
    have hbc : a ^ 4 ≤ b ^ 4 + c ^ 4 := by
      rcases max_cases b c with ⟨h, -⟩ | ⟨h, -⟩ <;> change max b c ^ 4 ≤ _ <;>
        rw [h] <;> linarith [show 0 ≤ b ^ 4 by positivity, show 0 ≤ c ^ 4 by positivity]
    have hsum : |U ω - X ω + m| ≤ 2 * a := (abs_add_le _ _).trans (by linarith)
    dsimp only [D, M]
    rw [div_pow, div_eq_mul_inv, show (U ω - X ω + m) ^ 4 = |U ω - X ω + m| ^ 4 by
      rw [← abs_pow, abs_of_nonneg (by positivity)]]
    have h4 : |U ω - X ω + m| ^ 4 ≤ 16 * (b ^ 4 + c ^ 4) := by
      calc _ ≤ (2 * a) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hsum _
        _ = 16 * a ^ 4 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hbc (by norm_num)
    calc _ ≤ (16 * (b ^ 4 + c ^ 4)) * (δ ^ 4)⁻¹ := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by dsimp only [b, c]; ring
  have hI : Integrable D P := hM.mono'
    ((((hUm.sub hXm).add_const m).div_const δ).pow_const 4).aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (by dsimp only [D]; positivity)]; exact hpoint ω)
  refine ⟨hI, (integral_mono hI hM hpoint).trans ?_⟩
  have hm4 : |m| ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hm 4
  change (∫ ω, 16 * (δ ^ 4)⁻¹ * (|U ω - X ω| ^ 4 + |m| ^ 4) ∂P) ≤ _
  rw [integral_const_mul, integral_add hD (integrable_const _), integral_const, probReal_univ, one_smul]
  calc
    _ ≤ 16 * (δ ^ 4)⁻¹ * (δ ^ 4 + δ ^ 4) := mul_le_mul_of_nonneg_left
        (add_le_add hD' hm4) (by positivity)
    _ = _ := by field_simp; norm_num

/-- The normalized error in line 9010, using fourth moments of the differences. -/
theorem normalized_comparison {U V X Y : Ω → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 3) (hG : HasGaussianLaw (fun ω => (X ω, Y ω)) P)
    (hUm : AEMeasurable U P) (hVm : AEMeasurable V P)
    (hU : Integrable (fun ω => |U ω - X ω| ^ 4) P)
    (hV : Integrable (fun ω => |V ω - Y ω| ^ 4) P)
    (hU' : ∫ ω, |U ω - X ω| ^ 4 ∂P ≤ δ ^ 4)
    (hV' : ∫ ω, |V ω - Y ω| ^ 4 ∂P ≤ δ ^ 4)
    (hx : |∫ ω, X ω ∂P| ≤ δ) (hy : |∫ ω, Y ω ∂P| ≤ δ)
    (hvx : Var[X; P] ≤ 1) (hvy : Var[Y; P] ≤ 1) :
    Integrable (fun ω => U ω ^ 2 * V ω ^ 2) P ∧
      |(∫ ω, U ω ^ 2 * V ω ^ 2 ∂P) -
        (Var[X; P] * Var[Y; P] + 2 * cov[X, Y; P] ^ 2)| ≤ 5950 * δ := by
  have := hG.isProbabilityMeasure
  let mx := ∫ ω, X ω ∂P
  let my := ∫ ω, Y ω ∂P
  let a := fun ω => X ω - mx
  let b := fun ω => Y ω - my
  let d := fun ω => (U ω - X ω + mx) / δ
  let e := fun ω => (V ω - Y ω + my) / δ
  have hC : HasGaussianLaw (fun ω => (a ω, b ω)) P := gaussian_sub_const hG (mx, my)
  have ha0 : ∫ ω, a ω ∂P = 0 := by
    simp only [a, integral_sub hG.fst.integrable (integrable_const mx), integral_const, probReal_univ, one_smul, mx, sub_self]
  have hb0 : ∫ ω, b ω ∂P = 0 := by
    simp only [b, integral_sub hG.snd.integrable (integrable_const my), integral_const, probReal_univ, one_smul, my, sub_self]
  have hv1 : Var[a; P] = Var[X; P] := variance_sub_const hG.fst.aemeasurable.aestronglyMeasurable mx
  have hv2 : Var[b; P] = Var[Y; P] := variance_sub_const hG.snd.aemeasurable.aestronglyMeasurable my
  have hc : cov[a, b; P] = cov[X, Y; P] := by
    dsimp only [a, b]
    rw [covariance_sub_const_left hG.fst.integrable, covariance_sub_const_right hG.snd.integrable]
  obtain ⟨ha, ha4⟩ := centred_fourth hC.fst ha0
  obtain ⟨hb, hb4⟩ := centred_fourth hC.snd hb0
  obtain ⟨hd, hd4⟩ := shifted_error hδ hUm hG.fst.aemeasurable hU hU' hx
  obtain ⟨he, he4⟩ := shifted_error hδ hVm hG.snd.aemeasurable hV hV' hy
  have hdm : AEMeasurable d P := ((hUm.sub hG.fst.aemeasurable).add_const mx).div_const δ
  have hem : AEMeasurable e P := ((hVm.sub hG.snd.aemeasurable).add_const my).div_const δ
  obtain ⟨hab, hab'⟩ := wick_pair hC ha0 hb0
  have h := fourth_comparison hδ.le hδ' ha hb hd he hC.fst.aemeasurable hC.snd.aemeasurable hdm hem hab
  have hUeq : (fun ω => (a ω + δ * d ω) ^ 2 * (b ω + δ * e ω) ^ 2) = fun ω => U ω ^ 2 * V ω ^ 2 := by
    funext ω
    dsimp only [a, b, d, e]
    field_simp
    ring
  rw [hUeq, hab', hv1, hv2, hc] at h
  have h1 : (∫ ω, a ω ^ 4 ∂P) ≤ 3 := by
    rw [ha4, hv1]
    nlinarith [variance_nonneg X P, sq_nonneg (Var[X; P] - 1)]
  have h2 : (∫ ω, b ω ^ 4 ∂P) ≤ 3 := by
    rw [hb4, hv2]
    nlinarith [variance_nonneg Y P, sq_nonneg (Var[Y; P] - 1)]
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ 85 * δ * (3 + 3 + 32 + 32) := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add h1 h2) hd4) he4) (by positivity)
    _ = _ := by ring

end Phi44Eps.Proofs.LowerSquare
