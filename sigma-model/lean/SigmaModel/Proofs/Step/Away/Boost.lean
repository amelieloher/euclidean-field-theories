module

public import SigmaModel.Proofs.Step.Away.LowAlgebra
public import SigmaModel.Proofs.Step.Away.PolynomialTail
public import SigmaModel.Statements.Exp.AssemblyWeights

/-! Multipliers on long low-order labels (LowAway, L2008–L2010). -/

public section

namespace SigmaModel.Away

open Classical Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] noncomputable def kindBoost (κ : TermKind) (o : G') (P : Finset G') : ℝ :=
  match κ with
  | .loc | .mat _ | .poly _ => longBoost X (.term κ o P 0)
  | _ => 1

@[expose] noncomputable def labelBoost : StepLabel G G' → ℝ
  | .term κ o P r => kindBoost X κ o P ^ (r.val+1)
  | _ => 1

theorem kindBoost_ge_one (hb : 1 ≤ X.b) (κ : TermKind) (o : G') (P : Finset G') :
    1 ≤ kindBoost X κ o P := by
  cases κ <;> simp only [kindBoost, longBoost]
  all_goals first | exact le_rfl | split_ifs <;> first | exact one_le_pow₀ hb | exact le_rfl

theorem labelBoost_ge_one (hb : 1 ≤ X.b) (l : StepLabel G G') : 1 ≤ labelBoost X l := by
  cases l <;> first | exact le_rfl | exact one_le_pow₀ (kindBoost_ge_one X hb _ _ _)

theorem boosted_labelBound (K : ℝ) (w : TermKind → G' → Finset G' → ℝ)
    (N : Finset G → Finset (EdgeOf G) → ℝ) (l : StepLabel G G') :
    labelBoost X l * labelBound K X.p w N l =
      labelBound K X.p (fun κ o P => kindBoost X κ o P * w κ o P) N l := by
  cases l <;> simp [labelBoost, labelBound, mul_pow]
  ring

private theorem low_order_label {c : Tuple (Finset (StepLabel G G'))}
    (h : X.selections.tupleOrder c < 6) {i : Fin (c.1+1)} {l : StepLabel G G'}
    (hl : l ∈ c.2 i) : l.order < 6 := by
  have h₁ := Finset.single_le_sum (f := fun l : StepLabel G G' => l.order)
    (fun l _ => Nat.zero_le _) hl
  have h₂ := Finset.single_le_sum (f := fun i => ∑ l ∈ c.2 i, l.order)
    (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
  exact (h₁.trans h₂).trans_lt h

private theorem order_four_singleton {c : Tuple (Finset (StepLabel G G'))}
    (h : X.selections.tupleOrder c < 6) (hb : ∀ i, X.selections.IsBase (c.2 i))
    {i : Fin (c.1+1)} {l : StepLabel G G'} (hl : l ∈ c.2 i) (ho : 4 ≤ l.order) :
    c = ⟨0, fun _ => {l}⟩ := by
  have htwo (j : Fin (c.1+1)) : 2 ≤ ∑ a ∈ c.2 j, a.order := by
    obtain ⟨⟨a,ha⟩⟩ := (hb j).1.nonempty
    exact (order_ge_two X a).trans (Finset.single_le_sum
      (f := fun a : StepLabel G G' => a.order) (fun _ _ => Nat.zero_le _) ha)
  have hfour : 4 ≤ ∑ a ∈ c.2 i, a.order := ho.trans
    (Finset.single_le_sum (fun a _ => Nat.zero_le a.order) hl)
  have hcount : 2*(c.1+1)+2 ≤ X.selections.tupleOrder c := by
    calc
      _ = ∑ j : Fin (c.1+1), (2 + if j = i then 2 else 0) := by
        simp [Finset.sum_add_distrib, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
        change (2 + if j = i then 2 else 0) ≤ ∑ a ∈ c.2 j, a.order
        by_cases he : j = i
        · subst j
          simpa using hfour
        · simpa [he] using htwo j
  obtain ⟨k,f⟩ := c
  change 2*(k+1)+2 ≤ X.selections.tupleOrder ⟨k,f⟩ at hcount
  have hk : k = 0 := by omega
  subst k
  have hi : i = 0 := by
    apply Fin.ext
    have hi := i.isLt
    change i.val < 1 at hi
    change i.val = 0
    omega
  subst i
  have hs : (∑ a ∈ f 0, a.order) < 6 := by
    simpa [Selections.tupleOrder, StepOn.selections] using h
  have hsing : f 0 = {l} := by
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      by_contra hne
      have hsub : ({a,l} : Finset (StepLabel G G')) ⊆ f 0 := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun a _ _ => Nat.zero_le a.order)
      rw [Finset.sum_pair hne] at hsum
      have h₂ := order_ge_two X a
      change 2 ≤ a.order at h₂
      omega
    · rintro rfl
      exact hl
  congr
  funext i
  rw [Fin.eq_zero i, hsing]

/-- A low order away tuple without the smooth singleton has a long label
of one of the three ordinary kinds on which the strength multiplier acts. -/
theorem selector_boost (hb : 1 ≤ X.b) (c : Tuple (Finset (StepLabel G G')))
    (hbase : ∀ i, X.selections.IsBase (c.2 i))
    (h : lowNonSmooth X c ∧ ∃ i l, l ∈ c.2 i ∧ longLabel X l) :
    X.b^2 ≤ ∏ i, ∏ l ∈ c.2 i, labelBoost X l := by
  obtain ⟨hlo,i,l,hl,hbad⟩ := h
  have horder := low_order_label X hlo.1 hl
  have hmult : X.b^2 ≤ labelBoost X l := by
    cases l with
    | term κ o P r =>
      have hb' : longLabel X (.term κ o P 0) :=
        (longLabel_term X κ κ o P r 0).mp hbad
      cases κ with
      | loc | mat | poly =>
        simp only [labelBoost, kindBoost, longBoost, hb', ite_true]
        exact le_self_pow₀ (one_le_pow₀ hb) (Nat.succ_ne_zero _)
      | smooth =>
        change (r.val+1)*4 < 6 at horder
        have hr : r = 0 := Fin.ext (by omega)
        subst r
        have hc := order_four_singleton X hlo.1 hbase hl
          (by norm_num [StepLabel.order, TermKind.order])
        exact (hlo.2 ⟨o,P,hc⟩).elim
      | res | tail =>
        change (r.val+1)*6 < 6 at horder
        omega
    | _ => simp [StepLabel.order] at horder
  have hinner : labelBoost X l ≤ ∏ a ∈ c.2 i, labelBoost X a := by
    rw [← Finset.mul_prod_erase _ _ hl]
    exact le_mul_of_one_le_right (zero_le_one.trans (labelBoost_ge_one X hb l))
      (Finset.one_le_prod₀ fun a _ => labelBoost_ge_one X hb a)
  refine hmult.trans (hinner.trans ?_)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun a _ =>
    zero_le_one.trans (labelBoost_ge_one X hb a))
    (Finset.one_le_prod₀ fun j _ => Finset.one_le_prod₀ fun a _ => labelBoost_ge_one X hb a)

end SigmaModel.Away
