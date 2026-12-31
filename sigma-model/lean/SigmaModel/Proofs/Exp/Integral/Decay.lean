module

public import SigmaModel.Proofs.Exp.Integral.Factors
public import SigmaModel.Proofs.Exp.Integral.Pattern
public import SigmaModel.Statements.Exp.Scales

/-! Absorbing the finite draw multiplicity into the compulsory factor, L1572–L1577. -/

public section

namespace SigmaModel.ExpIntegral

open Classical

private theorem rare_product {G G' : Type} (C : Finset (StepLabel G G')) (a : ℝ) :
    (∏ l ∈ C, if l.IsMark ∨ isFailure l then Real.exp a else 1) =
      Real.exp (a * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) := by
  have he : (C.filter fun l => l.IsMark ∨ isFailure l) =
      C.filter StepLabel.IsMark ∪ failures C := by
    ext l
    simp [failures, and_or_left]
  have hd : Disjoint (C.filter StepLabel.IsMark) (failures C) := by
    rw [Finset.disjoint_left]
    intro l hl hr
    have hm := (Finset.mem_filter.mp hl).2
    have hf := (Finset.mem_filter.mp hr).2
    cases l <;> simp_all [isFailure, StepLabel.IsMark]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← Real.exp_nat_mul]
  rw [he, Finset.card_union_of_disjoint hd]
  push_cast
  ring

private theorem product_bound {G G' : Type} (C : Finset (StepLabel G G'))
    (K p : ℝ) (hK : 1 ≤ K) (hK₀ : Real.exp 1 ≤ K)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J) :
    Real.exp (-p^2/K * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) *
      ∏ l ∈ C, amplitude w N l ≤ ∏ l ∈ C, labelBound K p w N l := by
  rw [← rare_product, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro l hl
    apply mul_nonneg _ (amplitude_nonneg hw hN l)
    split <;> positivity
  · intro l hl
    cases l <;> simp [labelBound, amplitude, StepLabel.IsMark, isFailure]
    · exact le_mul_of_one_le_left (hN ..) hK
    · exact mul_le_mul_of_nonneg_right hK₀ (pow_nonneg (hw ..) _)

/-- Absorb a finite family of choices into an exponential budget. -/
private theorem draw_decay {d bcount marks : ℕ} {p K K' : ℝ}
    (hK : 1 ≤ K) (hK' : 2*K ≤ K')
    (hc : (d : ℝ) * (bcount+1) ≤ p^2/(2*K) * marks) :
    ((bcount+1 : ℕ) : ℝ)^d * Real.exp (-p^2/K * marks) ≤
      Real.exp (-p^2/K' * marks) := by
  have he : ((bcount+1 : ℕ) : ℝ)^d ≤ Real.exp ((d : ℝ)*(bcount+1)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      push_cast
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hden : p^2/K' ≤ p^2/(2*K) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hK'
  have hsum : p^2/(2*K) + p^2/(2*K) = p^2/K := by
    field_simp
    ring
  rw [neg_div, neg_div]
  calc
    _ ≤ p^2/(2*K) * marks + -(p^2/K) * marks := add_le_add hc le_rfl
    _ = -(p^2/(2*K)) * marks := by rw [← hsum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hden) (by positivity)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']
variable (X : StepOn 𝕜 n G G')

theorem draw_budget {D Km S Kb : ℝ} (hKm : 1 ≤ Km) (hS : 1 ≤ S)
    (hKb : (X.g.block.card : ℝ) ≤ Kb) (hSK : 2*Km*D*24^2*(Kb+1) ≤ S)
    (hlarge : X.toStepData.IsLarge 1 S)
    (B : Finset G') (m : Finset (Mark G G'))
    (hdraw : ((X.drawn B m).card : ℝ) ≤ D * 24^2 * (X.M : ℝ)^2 * m.card) :
    (X.drawn B m).card * (X.g.block.card + 1 : ℝ) ≤
      X.p^2/(2*Km) * m.card := by
  have hKb0 : 0 ≤ Kb := (Nat.cast_nonneg _).trans hKb
  have hpM : S*(X.M : ℝ) ≤ X.p := by simpa using hlarge.cost
  have hpM' : S * (X.M : ℝ)^2 ≤ X.p^2 := calc
    _ ≤ (S * (X.M : ℝ))^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hS (by norm_num)) (by positivity)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hpM _
  have hfactor : D*24^2*(X.M : ℝ)^2*(Kb+1) ≤ X.p^2/(2*Km) := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*Km)).mpr
    calc
      _ = (2*Km*D*24^2*(Kb+1)) * (X.M : ℝ)^2 := by ring
      _ ≤ S * (X.M : ℝ)^2 := mul_le_mul_of_nonneg_right hSK (sq_nonneg _)
      _ ≤ _ := hpM'
  calc
    _ ≤ (D*24^2*(X.M : ℝ)^2*m.card)*(Kb+1) :=
      mul_le_mul hdraw (by linarith) (by positivity) ((Nat.cast_nonneg _).trans hdraw)
    _ = (D*24^2*(X.M : ℝ)^2*(Kb+1))*m.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)

theorem absorb {C : Finset (StepLabel G G')} (hC : X.ValidSel C)
    {K Km Kf : ℝ} (hKm : 1 ≤ Km) (hKf : 1 ≤ Kf) (hK : 1 ≤ K)
    (hKmK : 2*Km ≤ K) (hKfK : Kf ≤ K) (hK₀ : Real.exp 1 ≤ K)
    (w : TermKind → G' → Finset G' → ℝ) (hw : ∀ κ o P, 0 ≤ w κ o P)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (hN : ∀ P J, 0 ≤ N P J)
    (B : Finset G')
    (hb : (X.drawn B (StepOn.patternOf C)).card * (X.g.block.card + 1 : ℝ) ≤
      X.p^2/(2*Km) * (StepOn.patternOf C).card) :
    (Fintype.card (X.drawn B (StepOn.patternOf C) → Option X.g.block) : ℝ) *
      Real.exp (-X.p^2/Km * (StepOn.patternOf C).card) *
      Real.exp (-X.p^2/Kf * (failures C).card) *
      (∏ l ∈ C, amplitude w N l) ≤ ∏ l ∈ C, labelBound K X.p w N l := by
  have hd := draw_decay hKm hKmK hb
  have hdraw : (Fintype.card (X.drawn B (StepOn.patternOf C) → Option X.g.block) : ℝ) *
      Real.exp (-X.p^2/Km * (StepOn.patternOf C).card) ≤
        Real.exp (-X.p^2/K * (StepOn.patternOf C).card) := by
    simpa [Fintype.card_fun, Fintype.card_option, Fintype.card_coe] using hd
  have hfail : Real.exp (-X.p^2/Kf * (failures C).card) ≤
      Real.exp (-X.p^2/K * (failures C).card) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    exact mul_le_mul_of_nonneg_right (neg_le_neg
      (div_le_div_of_nonneg_left (sq_nonneg X.p) (by linarith) hKfK)) (by positivity)
  calc
    _ ≤ Real.exp (-X.p^2/K*(StepOn.patternOf C).card) *
          Real.exp (-X.p^2/K*(failures C).card) *
          (∏ l ∈ C, amplitude w N l) := by
      have hn := Finset.prod_nonneg (fun l (_ : l ∈ C) => amplitude_nonneg hw hN l)
      gcongr
    _ = Real.exp (-X.p^2/K * ((C.filter StepLabel.IsMark).card + (failures C).card : ℝ)) *
        ∏ l ∈ C, amplitude w N l := by
      rw [← Real.exp_add, mark_card X hC]
      congr 2
      ring
    _ ≤ _ := product_bound C K X.p hK hK₀ w hw N hN

end SigmaModel.ExpIntegral
