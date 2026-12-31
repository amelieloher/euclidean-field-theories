module

public import SigmaModel.Proofs.Exp.IntegralBase.Absorb
public import SigmaModel.Proofs.Exp.IntegralBase.DrawCount
public import SigmaModel.Statements.Exp.Scales

/-! Exponential cost of auxiliary draws in SelectionIntegralBase, L1566–L1578. -/

public section

namespace SigmaModel.IntegralBase

open Classical in
theorem draw_absorb {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')
    (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T') (hM : X.g.side ≤ X.M)
    (C : Finset (StepLabel G G')) (hC : X.ValidSel C) (C₀ Km Kf K S Kb : ℝ)
    (hC₀ : 0 ≤ C₀) (hKm : 1 ≤ Km) (hKf : 1 ≤ Kf) (hK : 1 ≤ K)
    (hCK : C₀ ≤ K) (hKmK : 2*Km ≤ K) (hKfK : Kf ≤ K) (hS : 1 ≤ S)
    (hKb : (X.g.block.card : ℝ) ≤ Kb) (hSK : 4*Km*67^2*(Kb+1) ≤ S)
    (hlarge : X.toStepData.IsLarge 1 S)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J) :
    let B := X.selections.support C
    let m := StepOn.patternOf C
    (Fintype.card (X.drawn B m → Option X.g.block) : ℝ) *
      Real.exp (-X.p^2/Km * m.card) *
      Real.exp (-X.p^2/Kf * (failures C).card) *
      (∏ l ∈ C, bareEnvelope C₀ w N l) ≤ ∏ l ∈ C, labelBound K X.p w N l := by
  classical
  intro B m
  have hcount := drawn_card_le X hg hc hM B m
  have hm : (X.drawn B m).card * (X.g.block.card+1) ≤
      (X.p^2/(2*Km)) * (m.card : ℝ) := by
    have hp : 0 ≤ X.p := zero_le_one.trans hlarge.one_le_p
    have hM0 : 0 ≤ (X.M : ℝ) := by positivity
    have hpM : S*(X.M : ℝ) ≤ X.p := by simpa using hlarge.cost
    have hpM' : S * (X.M : ℝ)^2 ≤ X.p^2 := calc
      _ ≤ (S * (X.M : ℝ))^2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hS (by norm_num)) (by positivity)
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hpM _
    have hfactor : 2*(67*(X.M : ℝ))^2*(Kb+1) ≤ X.p^2/(2*Km) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Km)).mpr
      calc
        _ = (4*Km*67^2*(Kb+1)) * (X.M : ℝ)^2 := by ring
        _ ≤ S * (X.M : ℝ)^2 := by gcongr
        _ ≤ _ := hpM'
    have hc' : ((X.drawn B m).card : ℝ) ≤ 2*(67*(X.M : ℝ))^2*m.card := by
      exact_mod_cast hcount
    have hKb' : 0 ≤ Kb := (Nat.cast_nonneg _).trans hKb
    calc
      _ ≤ (2*(67*(X.M : ℝ))^2*m.card)*(Kb+1) := by gcongr
      _ = (2*(67*(X.M : ℝ))^2*(Kb+1))*m.card := by ring
      _ ≤ _ := by gcongr
  have hdraw := draw_decay hKm hKmK hm
  have hdraw' : (Fintype.card (X.drawn B m → Option X.g.block) : ℝ) *
      Real.exp (-X.p^2/Km * m.card) ≤ Real.exp (-X.p^2/K*m.card) := by
    simpa [Fintype.card_fun,Fintype.card_option,Fintype.card_coe] using hdraw
  have hfail : Real.exp (-X.p^2/Kf * (failures C).card) ≤
      Real.exp (-X.p^2/K * (failures C).card) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div]
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (div_le_div_of_nonneg_left (sq_nonneg X.p) (by linarith) hKfK)) (by positivity)
  calc
    _ ≤ Real.exp (-X.p^2/K*m.card) * Real.exp (-X.p^2/K*(failures C).card) *
          (∏ l ∈ C, bareEnvelope C₀ w N l) := by
      have hn := Finset.prod_nonneg (fun l (_ : l ∈ C) => bareEnvelope_nonneg hC₀ hw hN l)
      gcongr
    _ = Real.exp (-X.p^2/K * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) *
        ∏ l ∈ C, bareEnvelope C₀ w N l := by
      rw [← Real.exp_add,mark_card X hC]
      congr 2
      ring
    _ ≤ _ := label_product_absorb C C₀ K X.p hC₀ hK hCK w hw N hN

end SigmaModel.IntegralBase

