module

public import SigmaModel.Proofs.Step.Away.LowGeometry
public import SigmaModel.Proofs.Exp.LogTuples.Proof
public import SigmaModel.Proofs.Step.RawAway.Bounds

/-! Isolating the low-order away subseries after removal of the old smooth singleton
(L2008–L2012). -/

public section

namespace SigmaModel.Away

open Classical Bg.Polymer

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

@[expose] def smoothSingleton (c : Tuple (Finset (StepLabel G G'))) : Prop :=
  ∃ o P, c = ⟨0, fun _ => {StepLabel.term .smooth o P 0}⟩

theorem singleton_low {c : Tuple (Finset (StepLabel G G'))}
    (h : smoothSingleton c) : X.selections.tupleOrder c < 6 := by
  obtain ⟨o,P,rfl⟩ := h
  simp [Selections.tupleOrder, StepOn.selections, StepLabel.order, TermKind.order]

theorem order_ge_two (l : StepLabel G G') : 2 ≤ X.selections.order l := by
  cases l with
  | term κ o P r =>
    change 2 ≤ (r.val+1)*κ.order
    have h : 2 ≤ κ.order := by cases κ <;> simp [TermKind.order]
    exact h.trans (le_mul_of_one_le_left (by omega) (by omega))
  | _ => norm_num [StepOn.selections, StepLabel.order]

/-- The complement of the smooth singleton in the low-order expansion. -/
@[expose] def lowNonSmooth (c : Tuple (Finset (StepLabel G G'))) : Prop :=
  X.selections.tupleOrder c < 6 ∧ ¬ smoothSingleton c

private theorem summand_split (o : G') (P : Finset G') (E : Finset (EdgeOf G'))
    (c : Tuple (Finset (StepLabel G G'))) (q : Config G' n) :
    X.selections.smoothSummand X.T' (fun c => X.selections.tupleOrder c < 6) o P E c q -
      X.selections.smoothSummand X.T' (smoothSingleton) o P E c q =
      X.selections.smoothSummand X.T' (lowNonSmooth X) o P E c q := by
  by_cases hs : smoothSingleton c
  · have hl := singleton_low X hs
    simp [Selections.smoothSummand, lowNonSmooth, hs, hl]
  · simp [Selections.smoothSummand, lowNonSmooth, hs]

theorem remove_smooth_singleton
    (habs : ∀ sel o P E q, (∀ f ∈ E, ‖X.T'.diff q f‖ < 4*X.u') →
      Summable fun c => ‖X.selections.smoothSummand X.T' sel o P E c q‖) :
    X.lowOut - X.smoothSingles = X.selections.smoothPart X.T' X.u' (lowNonSmooth X) := by
  funext o P E q
  change X.selections.smoothPart X.T' X.u' (fun c => X.selections.tupleOrder c < 6) o P E q -
    X.selections.smoothPart X.T' X.u' (smoothSingleton) o P E q = _
  unfold Selections.smoothPart
  split_ifs with h
  · rw [neg_sub_neg, ← neg_sub, ← (habs _ _ _ _ _ h).of_norm.tsum_sub
      (habs _ _ _ _ _ h).of_norm]
    congr 1
    exact tsum_congr fun c => summand_split X o P E c q
  · simp

/-- A nonzero low-order contribution outside the gather ball contains at least one
label with support diameter exceeding half the ball radius. -/
theorem away_selector_eq
    (hl : X.selections.IsLocal X.T' X.u')
    (bad : StepLabel G G' → Prop)
    (hbad : ∀ l, ¬ bad l → ∀ x ∈ X.supp l, ∀ y ∈ X.supp l,
      (X.T'.graphDist x y : ℝ) ≤ (X.M' : ℝ)/2) :
    (X.selections.smoothPart X.T' X.u' (lowNonSmooth X)).away X.T' X.M' =
      (X.selections.smoothPart X.T' X.u' (fun c => lowNonSmooth X c ∧
        ∃ i l, l ∈ c.2 i ∧ bad l)).away X.T' X.M' := by
  funext o P E q
  unfold TermFamily.away
  by_cases hin : P ⊆ X.T'.ball X.M' o ∧ E ⊆ X.T'.bondsIn (X.T'.ball X.M' o)
  · simp [hin]
  rw [ite_eq_right hin, ite_eq_right hin]
  unfold Selections.smoothPart
  split_ifs with hq
  · congr 1
    apply tsum_congr
    intro c
    by_cases hb : ∃ i l, l ∈ c.2 i ∧ bad l
    · simp [Selections.smoothSummand, hb]
    · have hz : X.selections.smoothSummand X.T' (lowNonSmooth X) o P E c q = 0 := by
        by_contra hne
        have he : (∀ i, X.selections.IsBase (c.2 i)) ∧ lowNonSmooth X c ∧
            X.selections.tupleSupp c = P ∧ X.selections.tupleGraphOf X.T' c = E := by
          by_contra h
          exact hne (by simp [Selections.smoothSummand, h])
        unfold Selections.smoothSummand at hne
        rw [ite_eq_left he] at hne
        have ha : X.selections.tupleAnchor c o ≠ 0 := by
          intro h
          apply hne
          simp [h]
        have hconn : (tupleGraph X.selections.support c).Connected := by
          by_contra h
          apply hne
          simp [Selections.tupleWeight, Bg.Mayer.ursell_disconnected _ h]
        have hd (i : Fin (c.1+1)) l (h : l ∈ c.2 i) := hbad l
          (fun hl => hb ⟨i,l,h,hl⟩)
        have hinside := low_key_inside X.selections X.T' X.u' hl X.M'
          (order_ge_two X) c o he.2.1.1 he.1 hconn ha hd
        exact hin (he.2.2.1 ▸ he.2.2.2 ▸ hinside)
      rw [hz]
      simp [Selections.smoothSummand, hb]
  · rfl

end SigmaModel.Away

