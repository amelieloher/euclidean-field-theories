module

public import SigmaModel.Statements.Exp.Log

/-!
# Rescaling the marked selections for LogCoverBounds (L1721–L1741)

One factor of the requested multiplier is present in every joined cover member.
-/

public section

namespace SigmaModel.LogCover

open Bg.Polymer
open Classical

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]

omit [AddCommGroup G] in
private theorem components_singleton {supp : Λ → Finset G} {C : Finset Λ}
    (hc : connected supp C) : components supp C = {C} := by
  have key (x : Λ) (hx : x ∈ C) : component supp C x = C := by
    ext y
    simp only [component, Finset.mem_filter]
    exact ⟨And.left, fun hy => ⟨hy, hx, hy, hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩⟩⟩
  ext D
  simp only [components, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact key x hx
  · rintro rfl
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨x, hx, key x hx⟩

/-- The factor is constant on spin configurations and multiplicative over components. -/
noncomputable def componentMultiplier (S : Selections 𝕜 n G Λ) (θ : ℝ) (C : Finset Λ) : 𝕜 :=
  ∏ A ∈ components S.supp C, if S.IsMember A then (θ : 𝕜) else 1

/-- Rescale every connected marked selection by the same positive scalar. -/
@[expose] noncomputable def scaled (S : Selections 𝕜 n G Λ) (θ : ℝ) : Selections 𝕜 n G Λ :=
  { S with weight := fun C V => componentMultiplier S θ C * S.weight C V }

omit [AddCommGroup G] in
private theorem factor_connected (S : Selections 𝕜 n G Λ) (θ : ℝ) (C : Finset Λ)
    (h : connected S.supp C) : componentMultiplier S θ C = if S.IsMember C then (θ : 𝕜) else 1 := by
  simp [componentMultiplier, components_singleton h]

omit [AddCommGroup G] in
theorem scaled_base (S : Selections 𝕜 n G Λ) (θ : ℝ) {C : Finset Λ} (h : S.IsBase C) :
    (scaled S θ).weight C = S.weight C := by
  have hn : ¬ S.IsMember C := fun hm => by simpa [h.2.2] using hm.2.2
  funext V
  simp [scaled, factor_connected S θ C h.1, hn]

theorem scaled_member (S : Selections 𝕜 n G Λ) (T : Periods G) (u θ : ℝ)
    {C : Finset Λ} (h : S.IsMember C) (V : Config G n) :
    (scaled S θ).member T u C V = (θ : 𝕜) * S.member T u C V := by
  unfold Selections.member
  change (if S.test T u V C then componentMultiplier S θ C * S.weight C V else 0) = _
  rw [factor_connected S θ C h.1, ite_eq_left h]
  split_ifs <;> simp

theorem scaled_local {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}
    (hL : S.IsLocal T u) (θ : ℝ) : (scaled S θ).IsLocal T u := by
  refine ⟨hL.supp_nonempty, hL.sites, hL.outs_sub, hL.anchor_mem, hL.anchor_nonneg,
    hL.anchor_sum, hL.valid_iff, ?_, ?_, ?_, ?_⟩
  · intro V D hv ht
    change componentMultiplier S θ D * S.weight D V =
      ∏ C ∈ components S.supp D, componentMultiplier S θ C * S.weight C V
    rw [Finset.prod_mul_distrib, hL.weight_prod V D hv ht]
    congr 1
    unfold componentMultiplier
    apply Finset.prod_congr rfl
    intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
    have hc : connected S.supp (component S.supp D x) := by
      rw [connected, SimpleGraph.connected_iff]
      have hxself : x ∈ component S.supp D x :=
        Finset.mem_filter.mpr ⟨hx, hx, hx, SimpleGraph.Reachable.refl _⟩
      refine ⟨fun a b => ?_, ⟨⟨x, hxself⟩⟩⟩
      have ha := (Finset.mem_filter.mp a.property).2
      have hb := (Finset.mem_filter.mp b.property).2
      obtain ⟨hxa, ha, hreachA⟩ := ha
      obtain ⟨hxb, hb, hreachB⟩ := hb
      have lift (y : D) (hr : ((overlapGraph S.supp).induce (D : Set Λ)).Reachable
          ⟨x, hx⟩ y) : ∃ hy : y.val ∈ component S.supp D x,
          ((overlapGraph S.supp).induce
            (component S.supp D x : Set Λ)).Reachable ⟨x, hxself⟩ ⟨y.val, hy⟩ := by
        rw [SimpleGraph.reachable_iff_reflTransGen] at hr
        induction hr with
        | refl => exact ⟨hxself, SimpleGraph.Reachable.refl _⟩
        | @tail y z path adj ih =>
          obtain ⟨hy, hry⟩ := ih
          have hrz : ((overlapGraph S.supp).induce (D : Set Λ)).Reachable ⟨x, hx⟩ z := by
            rw [SimpleGraph.reachable_iff_reflTransGen]
            exact path.tail adj
          have hz : z.val ∈ component S.supp D x :=
            Finset.mem_filter.mpr ⟨z.property, hx, z.property, hrz⟩
          have ha : ((overlapGraph S.supp).induce
              (component S.supp D x : Set Λ)).Adj ⟨y.val, hy⟩ ⟨z.val, hz⟩ :=
            SimpleGraph.induce_adj.mpr (SimpleGraph.induce_adj.mp adj)
          exact ⟨hz, hry.trans ha.reachable⟩
      exact (lift ⟨a.val, ha⟩ hreachA).choose_spec.symm.trans
        (lift ⟨b.val, hb⟩ hreachB).choose_spec
    rw [components_singleton hc, Finset.prod_singleton]
  · intro C hv q q' h
    exact congrArg (componentMultiplier S θ C * ·) (hL.isLocal C hv h)
  · intro C
    exact measurable_const.mul (hL.measurable C)
  · intro C g V
    change componentMultiplier S θ C * S.weight C (rotConfig g V) = _
    rw [hL.invariant]
    rfl

theorem scaled_bounds {S : Selections 𝕜 n G Λ} {T : Periods G} {u θ Q X : ℝ}
    {r M m : ℕ} {a t : Λ → ℝ} (hB : S.HasBounds T u r M Q X m a)
    (hQ : 0 ≤ Q) (hX : 0 ≤ X) (hθ : 1 ≤ θ) (ht : ∀ l, 1 ≤ t l)
    (hm : ∀ C, S.IsMember C → θ ≤ ∏ l ∈ C, t l) :
    (scaled S θ).HasBounds T u r M Q X m (fun l => t l * a l) := by
  have hta (l : Λ) : 0 ≤ t l * a l := mul_nonneg (zero_le_one.trans (ht l)) (hB.nonneg l)
  have hp (C : Finset Λ) : ∏ l ∈ C, a l ≤ ∏ l ∈ C, t l * a l :=
    Finset.prod_le_prod₀ (fun l _ => hB.nonneg l)
      (fun l _ => le_mul_of_one_le_left (hB.nonneg l) (ht l))
  have hn (C : Finset Λ) : 0 ≤ Q *
      (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m :=
    mul_nonneg hQ (pow_nonneg (add_nonneg hX
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) _)
  refine ⟨hta, ?_, ?_, ?_, ?_⟩
  · intro l hl
    exact hB.conn l fun h => hl (by simp [h])
  · intro C hc V hv k A
    change S.IsBase C at hc
    simpa only [scaled_base S θ hc] using hB.smooth C hc V hv k A
  · intro C hc o ho
    change S.IsBase C at hc
    obtain ⟨b, hb, hj⟩ := hB.jet C hc o ho
    rw [scaled_base S θ hc]
    exact ⟨b, hb.trans (mul_le_mul_of_nonneg_left (hp C) (hn C)), hj⟩
  · intro C hc V hv
    change S.IsMember C at hc
    have hw := hB.value C hc V hv
    change ‖componentMultiplier S θ C * S.weight C V‖ ≤ _
    rw [factor_connected S θ C hc.1, ite_eq_left hc, norm_mul, RCLike.norm_ofReal,
      abs_of_nonneg (zero_le_one.trans hθ)]
    change θ * ‖S.weight C V‖ ≤
      Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m * ∏ l ∈ C, t l * a l
    rw [Finset.prod_mul_distrib]
    refine (mul_le_mul_of_nonneg_left hw (zero_le_one.trans hθ)).trans ?_
    calc
      _ = Q * (X + ∑ l ∈ C, (T.load M (S.supp l) : ℝ)) ^ m *
          (θ * ∏ l ∈ C, a l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hm C hc) (Finset.prod_nonneg fun l _ => hB.nonneg l))
        (hn C)

private theorem scaled_smoothSummand (S : Selections 𝕜 n G Λ) (T : Periods G) (θ : ℝ)
    (sel : Tuple (Finset Λ) → Prop) (o : G) (P : Finset G) (E : Finset (EdgeOf G))
    (c : Tuple (Finset Λ)) (V : Config G n) :
    (scaled S θ).smoothSummand T sel o P E c V = S.smoothSummand T sel o P E c V := by
  unfold Selections.smoothSummand
  change (if (∀ i, S.IsBase (c.2 i)) ∧ sel c ∧ S.tupleSupp c = P ∧
      S.tupleGraphOf T c = E then
      (S.tupleAnchor c o : 𝕜) * (scaled S θ).tupleWeight c V else 0) = _
  split_ifs with h
  · congr 1
    unfold Selections.tupleWeight
    change ((factorialWeight c * ursell (tupleGraph S.support c) : ℝ) : 𝕜) *
      (∏ i, (scaled S θ).weight (c.2 i) V) = _
    congr 1
    exact Finset.prod_congr rfl fun i _ => congrFun (scaled_base S θ (h.1 i)) V
  · rfl

theorem scaled_corr (S : Selections 𝕜 n G Λ) (T : Periods G) (u θ : ℝ)
    (l : Selections.CorrKey G) (V : Config G n) :
    (scaled S θ).corr T u l V = S.corr T u l V := by
  unfold Selections.corr Selections.smoothOut Selections.smoothPart
  simp only [scaled_smoothSummand]

omit [AddCommGroup G] in
theorem joined_has_member {S : Selections 𝕜 n G Λ}
    {D : Finset (Selections.CorrKey G ⊕ Finset Λ)} (h : S.IsJoined D) :
    D.toRight.Nonempty := by
  obtain ⟨⟨x, hx⟩⟩ := h.1.nonempty
  cases x with
  | inl l =>
    obtain ⟨C, hC, _⟩ := h.2.2.2 l (Finset.mem_toLeft.mpr hx)
    exact ⟨C, hC⟩
  | inr C => exact ⟨C, Finset.mem_toRight.mpr hx⟩

theorem scaled_cover_norm (S : Selections 𝕜 n G Λ) (T : Periods G) (u θ : ℝ)
    (hθ : 1 ≤ θ) (P : Finset G) (J : Finset (EdgeOf G))
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (V : Config G n) :
    θ * ‖S.coverSummand T u P J D V‖ ≤ ‖(scaled S θ).coverSummand T u P J D V‖ := by
  unfold Selections.coverSummand
  change θ * ‖(if S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
    D.toRight.biUnion S.outsOf = J then _ else 0 : 𝕜)‖ ≤
    ‖(if S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
      D.toRight.biUnion S.outsOf = J then _ else 0 : 𝕜)‖
  split_ifs with h
  · simp only [norm_prod]
    let w (x : Selections.CorrKey G ⊕ Finset Λ) :=
      ‖Sum.elim (fun l => S.corr T u l V) (fun C => S.member T u C V) x‖
    let w' (x : Selections.CorrKey G ⊕ Finset Λ) :=
      ‖Sum.elim (fun l => (scaled S θ).corr T u l V)
        (fun C => (scaled S θ).member T u C V) x‖
    change θ * (∏ x ∈ D, w x) ≤ ∏ x ∈ D, w' x
    obtain ⟨C, hC⟩ := joined_has_member h.1
    have hCD := Finset.mem_toRight.mp hC
    have hr (A : Finset Λ) (hA : Sum.inr A ∈ D) :
        w' (Sum.inr A) = θ * w (Sum.inr A) := by
      simp only [w, w', Sum.elim_inr, scaled_member S T u θ
        (h.1.2.2.1 A (Finset.mem_toRight.mpr hA)), norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (zero_le_one.trans hθ)]
    have hle (x : Selections.CorrKey G ⊕ Finset Λ) (hx : x ∈ D) : w x ≤ w' x := by
      cases x with
      | inl l => simp [w, w', scaled_corr]
      | inr A => rw [hr A hx]; exact le_mul_of_one_le_left (norm_nonneg _) hθ
    rw [← Finset.mul_prod_erase D w hCD, ← Finset.mul_prod_erase D w' hCD, hr C hCD,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun x hx => hle x (Finset.mem_of_mem_erase hx)))
      (mul_nonneg (zero_le_one.trans hθ) (norm_nonneg _))
  · simp

end SigmaModel.LogCover

