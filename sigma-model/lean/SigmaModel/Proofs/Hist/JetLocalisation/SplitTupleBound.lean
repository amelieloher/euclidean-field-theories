module

public import SigmaModel.Proofs.Hist.JetLocalisation.SplitPolynomial

/-! The two-side comparison for one marked insertion tuple, P2:L2278–2282. -/

public section

namespace SigmaModel.HistoryJetLocalisation

open Hist Compact HistoryInsertionSmallness HistoryJetInsertion

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R] {d : StepData X Y (Site R R) J n}
  {C c₀ cPath α M M₀ β₀ : ℝ} {P sStar s : ℕ} {r : State X Y n}
  {I : Fin m → X ⊕ Y} {v : Fin m → Amb n} {γ : d.Collection} {E : Set d.Word}
  {A D T V S U : Finset (Fin m)} {P₁ : Finpartition T} {P₂ : Finpartition V}
  {g : P₁.parts → d.Word} {f : P₂.parts → d.Word}

private theorem exponent_drop (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r)
    {η : d.Collection} (hη : Inserted d r η) {Z : Finset (Finset (Fin m))}
    (x : Z → d.Word) (hx : insertionAllowed d x E (shortHistory d M s) r I η) :
    d.exponent r (insertMany d x η) - d.exponent r η ≤
      -(c₀ * d.b) * ∑ j : Z, ((x j).1.count : ℝ) := by
  have hdrop := (insertMany_support hp.drop x hη hx).2
  unfold StepData.exponent
  linarith [mul_le_mul_of_nonneg_left hdrop (zero_le_one.trans hp.rules.positive.2.1)]

private theorem tuple_weight_drop
    (hp : PointData d C P c₀ cPath α sStar M₀ β₀ r) (hI : admissibleJet I)
    (hv : ∀ i, ‖v i‖ ≤ 1) {η : d.Collection} {Z : Finset (Finset (Fin m))}
    (g : Z → d.Word) (hg : insertionAllowed d g E (shortHistory d M s) r I η)
    (x : Z → Site R R) (hx : ∀ j, x j ∈ jetSites d I j.val) :
    Real.exp (-(c₀ * d.b) * ∑ j : Z, ((g j).1.count : ℝ)) *
      |∏ j : Z, subsetJet (d.localWeight (g j)) r I v j.val| ≤
        ∏ j, siteWeight c₀ (x j) (g j) := by
  classical
  let k : ℝ := ∑ j : Z, ((g j).1.count : ℝ)
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hm : m ≤ 9 := by rcases hI.2 with h | h <;> omega
  have hW : |∏ j : Z, subsetJet (d.localWeight (g j)) r I v j.val| ≤ Real.exp (M₀ * k) := by
    rw [Finset.abs_prod, show k = _ from rfl, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ =>
      hp.weight (g j) (hg.1 j).1 _ _ _ ((Finset.card_le_univ j.val).trans (by simpa using hm))
        (fun _ => hv _)
  have he : (∏ j, siteWeight c₀ (x j) (g j)) = Real.exp (-(c₀ / 2) * d.b * k) := by
    unfold k
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => ite_eq_left ((hg.1 j).2.2.2.2.1 (hx j))
  refine (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, he, Real.exp_le_exp]
  have hlog := Real.log_nonneg (one_le_growth hp.rules.positive.1)
  linarith [mul_le_mul_of_nonneg_right hp.absorb hk, mul_nonneg hlog hk]

private theorem merge_tuple_prod {W : Type*} [CommMonoid W] (h : Disjoint T V)
    (P₁ : Finpartition T) (P₂ : Finpartition V) (F : (mergePartitions h P₁ P₂).parts → W) :
    (∏ K, F K) = (∏ K : P₁.parts, F (mergePartEquiv h P₁ P₂ (.inl K))) *
      ∏ K : P₂.parts, F (mergePartEquiv h P₁ P₂ (.inr K)) := by
  rw [← Fintype.prod_sum_type (fun K : P₁.parts ⊕ P₂.parts => F (mergePartEquiv h P₁ P₂ K))]
  exact (Fintype.prod_equiv (mergePartEquiv h P₁ P₂) _ _ (fun K => by cases K <;> rfl)).symm

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
private theorem merge_tuple_count (h : Disjoint T V) (P₁ : Finpartition T) (P₂ : Finpartition V)
    (g : P₁.parts → d.Word) (f : P₂.parts → d.Word) :
    (∑ j : (mergePartitions h P₁ P₂).parts, ((mergeTuples h P₁ P₂ (g, f) j).1.count : ℝ)) =
      (∑ j : P₁.parts, ((g j).1.count : ℝ)) + ∑ j : P₂.parts, ((f j).1.count : ℝ) := by
  let F := Sum.elim (fun j : P₁.parts => ((g j).1.count : ℝ))
    (fun j : P₂.parts => ((f j).1.count : ℝ))
  refine (Fintype.sum_equiv (mergePartEquiv h P₁ P₂) F _ (fun j => by
    cases j <;> simp [F])).symm.trans ?_
  exact Fintype.sum_sum_type F

theorem ShortSeparation.tuple_factorisation
    (H : ShortSeparation d C P c₀ cPath α sStar M M₀ β₀ s r I v A D γ)
    (hs : sStar ≤ s) (hS : S ⊆ A) (hU : U ⊆ D) (hT : T ⊆ A) (hV : V ⊆ D)
    (h : Disjoint T V) (P₁ : Finpartition T) (P₂ : Finpartition V)
    (g : P₁.parts → d.Word) (f : P₂.parts → d.Word)
    (x : (mergePartitions h P₁ P₂).parts → Site R R) (hx : ∀ j, x j ∈ jetSites d I j.val) :
    let D₀ := shortJetBound C d.b P M s
    let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
    |labelledIntegrand E (shortHistory d M s) r I v (shortCollection d E r M s I γ)
        (S ∪ U) (mergePartitions h P₁ P₂) (mergeTuples h P₁ P₂ (g, f)) -
      labelledIntegrand E (shortHistory d M s) r I v (sideCollection d E r M s I A γ) S P₁ g *
      labelledIntegrand E (shortHistory d M s) r I v (sideCollection d E r M s I D γ) U P₂ f| ≤
      partitionCount * D₀ ^ 10 * (9 + 2 * L) * Real.exp (-α * s) *
        ∏ j, siteWeight c₀ (x j) (mergeTuples h P₁ P₂ (g, f) j) := by
  classical
  let η := shortCollection d E r M s I γ
  let η₁ := sideCollection d E r M s I A γ
  let η₂ := sideCollection d E r M s I D γ
  let z := mergeTuples h P₁ P₂ (g, f)
  let D₀ := shortJetBound C d.b P M s
  let L := C * d.b ^ (P + 1) * (Compact.neighbourhood (jetSites d I Finset.univ) (s / 8)).card
  have hb := zero_le_one.trans H.rules.positive.2.1
  have hC := zero_le_one.trans H.rules.positive.1
  have hD := one_le_shortJetBound (d := d) (P := P) (s := s)
    H.rules.positive.1 H.rules.positive.2.1 H.scalePos
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hC (pow_nonneg hb _)) (Nat.cast_nonneg _)
  have hD' : 0 ≤ (partitionCount : ℝ) * D₀ ^ 10 :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hD) _)
  have hdom : insertionAllowed d z E (shortHistory d M s) r I η ↔
      insertionAllowed d g E (shortHistory d M s) r I η₁ ∧
      insertionAllowed d f E (shortHistory d M s) r I η₂ :=
    H.toSplitDomain.insertionAllowed_split hT hV h P₁ P₂ g f
  by_cases hz : insertionAllowed d z E (shortHistory d M s) r I η
  · have B := H.toSplitDomain.splitInsertions H.point.base hT hV h P₁ P₂ g f hz
    obtain ⟨a, ha, -⟩ := exists_slots_of_allowed z
      (active_shortCollection E M s I H.point.base H.valid).2.1 hz
    have hz' := insertMany_merge h P₁ P₂ g f η a ha
    let a₀ := d.exponent r (insertMany d z η) - d.exponent r η
    let a₁ := d.exponent r (insertMany d g η₁) - d.exponent r η₁
    let a₂ := d.exponent r (insertMany d f η₂) - d.exponent r η₂
    let J₀ := exponentialPolynomial (fun q => d.exponent q (insertMany d z η)) r I v (S ∪ U)
    let J₁ := exponentialPolynomial (fun q => d.exponent q (insertMany d g η₁)) r I v S
    let J₂ := exponentialPolynomial (fun q => d.exponent q (insertMany d f η₂)) r I v U
    let W := ∏ j, subsetJet (d.localWeight (z j)) r I v j.val
    let W₁ := ∏ j, subsetJet (d.localWeight (g j)) r I v j.val
    let W₂ := ∏ j, subsetJet (d.localWeight (f j)) r I v j.val
    let k := ∑ j, ((z j).1.count : ℝ)
    have hW : W = W₁ * W₂ := by
      unfold W W₁ W₂ z
      rw [merge_tuple_prod h P₁ P₂]
      simp only [mergeTuples_inl, mergeTuples_inr, mergePartEquiv_inl_val, mergePartEquiv_inr_val]
    have hη := short_support H.point.drop H.point.base H.valid (E := E) (I := I)
      (M := M) (s := s)
    have hη₁ : Inserted d r η₁ := short_support H.point.drop H.point.base H.valid
    have hη₂ : Inserted d r η₂ := short_support H.point.drop H.point.base H.valid
    have ha₀ : a₀ ≤ -(c₀ * d.b) * k := exponent_drop H.point hη z hz
    have ha' : a₁ + a₂ ≤ -(c₀ * d.b) * k := by
      unfold k z
      rw [merge_tuple_count h P₁ P₂ g f, mul_add]
      exact add_le_add (exponent_drop H.point hη₁ g B.left)
        (exponent_drop H.point hη₂ f B.right)
    have he : |a₀ - (a₁ + a₂)| ≤ (2 * L) * Real.exp (-α * s) := by
      unfold a₀ z
      rw [hz']
      exact B.increment_estimate H.toSplitDomain H.point hs
    have hp := H.split_polynomial_sub B hS hU
    have hJ : |J₀ - J₁ * J₂| ≤ (partitionCount * D₀ ^ 10) * (9 * Real.exp (-α * s)) := by
      unfold J₀ z
      rw [hz']
      exact hp.2
    have h := insertion_factor_sub_le ha₀ ha' (Real.exp_nonneg _) (mul_nonneg two_pos.le hL)
      hD' hJ hp.1 he (tuple_weight_drop H.point H.admissible H.direction z hz x hx)
    unfold labelledIntegrand
    rw [ite_eq_left hz, ite_eq_left B.left, ite_eq_left B.right]
    change |Real.exp a₀ * J₀ * W -
      Real.exp a₁ * J₁ * W₁ * (Real.exp a₂ * J₂ * W₂)| ≤ _
    rw [show Real.exp a₁ * J₁ * W₁ * (Real.exp a₂ * J₂ * W₂) =
      Real.exp (a₁ + a₂) * (J₁ * J₂) * W by rw [Real.exp_add, hW]; ring]
    exact h
  · have hf' := not_and_or.mp (fun hc => hz (hdom.mpr hc))
    unfold labelledIntegrand
    rw [ite_eq_right hz]
    have hpos : 0 ≤ (partitionCount : ℝ) * D₀ ^ 10 * (9 + 2 * L) * Real.exp (-α * s) *
        ∏ j, siteWeight c₀ (x j) (z j) :=
      mul_nonneg (mul_nonneg (mul_nonneg hD' (by linarith)) (Real.exp_nonneg _))
        (Finset.prod_nonneg fun _ _ => siteWeight_nonneg _ _ _)
    rcases hf' with hn | hn
    · rw [ite_eq_right hn, zero_mul, sub_zero, abs_zero]
      exact hpos
    · rw [ite_eq_right hn, mul_zero, sub_zero, abs_zero]
      exact hpos

end SigmaModel.HistoryJetLocalisation
