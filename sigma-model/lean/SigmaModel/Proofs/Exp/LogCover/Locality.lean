module

public import SigmaModel.Statements.Exp.Assembly
public import SigmaModel.Proofs.Loc.Difference.FootprintGeometry
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Locality and geometry of the cover in LogCoverBounds (L1714–L1719, L1750)

The local tests, the background corrections and the overlap components supply the regularity
properties of signed weights.
-/

public section

namespace SigmaModel.LogCover

open Bg.Polymer
open Classical
open MeasureTheory

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G Λ : Type} [AddCommGroup G]
variable {S : Selections 𝕜 n G Λ} {T : Periods G} {u : ℝ}

private theorem endpoints {P : Finset G} {e : EdgeOf G} (he : e ∈ T.bondsIn P) :
    e.1 ∈ P ∧ T.tip e ∈ P := by
  simpa [Periods.bondsIn] using he

private theorem norm_diff_eq {P : Finset G} {e : EdgeOf G}
    (he : e.1 ∈ P ∧ T.tip e ∈ P) {V W : Config G n} (h : ∀ x ∈ P, V x = W x) :
    ‖T.diff V e‖ = ‖T.diff W e‖ := by
  simp only [Periods.diff, h e.1 he.1, h (T.tip e) he.2]

private theorem norm_diff_rot (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G n)
    (e : EdgeOf G) : ‖T.diff (rotConfig g V) e‖ = ‖T.diff V e‖ := by
  simp only [Periods.diff, rotConfig, rotSpin, ← map_sub, LinearIsometryEquiv.norm_map]

private theorem measurable_norm_diff (e : EdgeOf G) :
    Measurable (fun V : Config G n => ‖T.diff V e‖) := by
  unfold Periods.diff
  exact ((measurable_subtype_coe.comp (measurable_pi_apply (T.tip e))).sub
    (measurable_subtype_coe.comp (measurable_pi_apply e.1))).norm

private theorem selection_endpoints (hL : S.IsLocal T u) {C : Finset Λ}
    {e : EdgeOf G} (he : e ∈ S.graph T C ∨ e ∈ S.outsOf C) :
    e.1 ∈ S.support C ∧ T.tip e ∈ S.support C := by
  have hg : e ∈ S.graph T C := by
    rcases he with he | he
    · exact he
    · obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨l, hl, hL.outs_sub l he⟩
  obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp hg
  exact ⟨Finset.mem_biUnion.mpr ⟨l, hl, (endpoints he).1⟩,
    Finset.mem_biUnion.mpr ⟨l, hl, (endpoints he).2⟩⟩

private theorem test_measurable (C : Finset Λ) :
    MeasurableSet {V : Config G n | S.test T u V C} := by
  have hconst : Measurable (fun _ : Config G n => u) := measurable_const
  have h1 : MeasurableSet {V : Config G n | ∀ e ∈ S.outsOf C, u < ‖T.diff V e‖} := by
    have heq : {V : Config G n | ∀ e ∈ S.outsOf C, u < ‖T.diff V e‖} =
        ⋂ e ∈ S.outsOf C, {V : Config G n | u < ‖T.diff V e‖} := by
      ext V
      simp
    rw [heq]
    exact Finset.measurableSet_biInter _ fun e _ =>
      measurableSet_lt hconst (measurable_norm_diff (T := T) e)
  have h2 : MeasurableSet {V : Config G n | ∀ e ∈ S.graph T C,
      u < ‖T.diff V e‖ → e ∈ S.outsOf C} := by
    have heq : {V : Config G n | ∀ e ∈ S.graph T C,
        u < ‖T.diff V e‖ → e ∈ S.outsOf C} =
        ⋂ e ∈ S.graph T C, {V : Config G n | u < ‖T.diff V e‖ → e ∈ S.outsOf C} := by
      ext V
      simp
    rw [heq]
    apply Finset.measurableSet_biInter
    intro e _
    by_cases he : e ∈ S.outsOf C
    · simp [he]
    · simpa [he, not_lt] using
        measurableSet_le (measurable_norm_diff (T := T) e) hconst
  exact h1.inter h2

private theorem member_measurable (hL : S.IsLocal T u) (C : Finset Λ) :
    Measurable (S.member T u C) := by
  unfold Selections.member
  exact Measurable.ite (test_measurable C) (hL.measurable C) measurable_const

private theorem member_local (hL : S.IsLocal T u) {C : Finset Λ} (hc : S.IsMember C) :
    DependsOn (S.member T u C) (S.support C : Set G) := by
  intro V W h
  have eq1 (e : EdgeOf G) (he : e ∈ S.outsOf C) :
      ‖T.diff V e‖ = ‖T.diff W e‖ := norm_diff_eq (selection_endpoints hL (Or.inr he)) h
  have eq2 (e : EdgeOf G) (he : e ∈ S.graph T C) :
      ‖T.diff V e‖ = ‖T.diff W e‖ := norm_diff_eq (selection_endpoints hL (Or.inl he)) h
  have ht : S.test T u V C ↔ S.test T u W C := by
    constructor
    · intro hv
      exact ⟨fun e he => eq1 e he ▸ hv.1 e he,
        fun e he hl => hv.2 e he ((eq2 e he).symm ▸ hl)⟩
    · intro hw
      exact ⟨fun e he => (eq1 e he).symm ▸ hw.1 e he,
        fun e he hl => hw.2 e he (eq2 e he ▸ hl)⟩
  unfold Selections.member
  rw [ht, hL.isLocal C hc.2.1 h]

private theorem member_invariant (hL : S.IsLocal T u) (C : Finset Λ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G n) :
    S.member T u C (rotConfig g V) = S.member T u C V := by
  have ht : S.test T u (rotConfig g V) C ↔ S.test T u V C := by
    simp only [Selections.test, norm_diff_rot]
  unfold Selections.member
  rw [ht, hL.invariant]

private theorem chord_measurable (E : Finset (EdgeOf G)) (v : ℝ) :
    MeasurableSet {V : Config G n | ∀ e ∈ E, ‖T.diff V e‖ < v} := by
  have heq : {V : Config G n | ∀ e ∈ E, ‖T.diff V e‖ < v} =
      ⋂ e ∈ E, {V : Config G n | ‖T.diff V e‖ < v} := by
    ext V
    simp
  rw [heq]
  exact Finset.measurableSet_biInter _ fun e _ =>
    measurableSet_lt (measurable_norm_diff (T := T) (n := n) e)
      (show Measurable (fun _ : Config G n => v) from measurable_const)

private theorem smooth_measurable [Countable Λ] (hL : S.IsLocal T u)
    (o : G) (P : Finset G) (E : Finset (EdgeOf G)) :
    Measurable (S.smoothOut T u o P E) := by
  unfold Selections.smoothOut Selections.smoothPart
  apply Measurable.ite (chord_measurable E (4 * u))
  · apply Measurable.neg
    apply Measurable.tsum
    intro c
    unfold Selections.smoothSummand
    split_ifs with h
    · unfold Selections.tupleWeight
      exact measurable_const.mul (measurable_const.mul
        (Finset.measurable_prod _ fun i _ => hL.measurable (c.2 i)))
    · exact measurable_const
  · exact measurable_const

private theorem corr_measurable [Countable Λ] (hL : S.IsLocal T u)
    (l : Selections.CorrKey G) : Measurable (S.corr T u l) := by
  unfold Selections.corr
  have hm : MeasurableSet {V : Config G n | T.Short u l.2 V} := by
    have heq : {V : Config G n | T.Short u l.2 V} =
        ⋂ e ∈ l.2, {V : Config G n | ‖T.diff V e‖ ≤ u} := by
      ext V
      simp [Periods.Short]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun e _ =>
      measurableSet_le (measurable_norm_diff (T := T) (n := n) e)
        (show Measurable (fun _ : Config G n => u) from measurable_const)
  exact (NormedSpace.exp_continuous.measurable.comp
    (Measurable.ite hm (Finset.measurable_sum _ fun o _ => smooth_measurable hL o l.1 l.2)
      measurable_const)).sub measurable_const

private theorem corr_support {r M : ℕ} {s B : ℝ}
    (hF : (S.smoothOut T u).IsRegular T r M u s B)
    (l : Selections.CorrKey G) (V : Config G n) (h : S.corr T u l V ≠ 0) :
    T.sites l.2 ⊆ l.1 ∧ T.Connected l.1 := by
  have hex : ∃ o ∈ l.1, S.smoothOut T u o l.1 l.2 ≠ 0 := by
    by_contra! hn
    have hz : ∑ o ∈ l.1, S.smoothOut T u o l.1 l.2 V = 0 :=
      Finset.sum_eq_zero fun o ho => by rw [hn o ho]; rfl
    apply h
    simp [Selections.corr, hz]
  obtain ⟨o, _, ho⟩ := hex
  exact (hF.supp o l.1 l.2 ho).2

private theorem corr_local {r M : ℕ} {s B : ℝ}
    (hF : (S.smoothOut T u).IsRegular T r M u s B) (l : Selections.CorrKey G) :
    DependsOn (S.corr T u l) (l.1 : Set G) := by
  intro V W h
  by_cases hs : T.sites l.2 ⊆ l.1
  · have heq (e : EdgeOf G) (he : e ∈ l.2) : ‖T.diff V e‖ = ‖T.diff W e‖ :=
      norm_diff_eq ⟨hs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
        hs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))⟩ h
    have ht : T.Short u l.2 V ↔ T.Short u l.2 W := by
      exact ⟨fun hv e he => heq e he ▸ hv e he, fun hw e he => (heq e he).symm ▸ hw e he⟩
    have hsum : ∑ o ∈ l.1, S.smoothOut T u o l.1 l.2 V =
        ∑ o ∈ l.1, S.smoothOut T u o l.1 l.2 W :=
      Finset.sum_congr rfl fun o _ => hF.isLocal o l.1 l.2 (fun x hx => h x (hs hx))
    simp only [Selections.corr, ht, hsum]
  · have hz (q : Config G n) : S.corr T u l q = 0 := by
      by_contra hn
      exact hs (corr_support hF l q hn).1
    rw [hz, hz]

private theorem corr_invariant {r M : ℕ} {s B : ℝ}
    (hF : (S.smoothOut T u).IsRegular T r M u s B) (l : Selections.CorrKey G)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G n) :
    S.corr T u l (rotConfig g V) = S.corr T u l V := by
  have ht : T.Short u l.2 (rotConfig g V) ↔ T.Short u l.2 V := by
    simp only [Periods.Short, norm_diff_rot]
  unfold Selections.corr
  simp only [ht, hF.invariant]

private theorem support_connected {I : Type} (supp : I → Finset G) (D : Finset I)
    (hc : connected supp D) (hconn : ∀ i ∈ D, T.Connected (supp i)) :
    T.Connected (supportUnion supp D) := by
  apply LocRegionDifference.connected_biUnion_of_paths T D supp
    (fun a b => ¬ Disjoint (supp a) (supp b)) hconn
  · exact fun a b h => Finset.not_disjoint_iff.mp h
  · intro i hi j hj
    have h := hc.preconnected ⟨i, hi⟩ ⟨j, hj⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    have hstep : ((overlapGraph supp).induce (D : Set I)).Adj ≤
        Function.onFun (fun a b => a ∈ D ∧ b ∈ D ∧ ¬ Disjoint (supp a) (supp b))
          (fun (a : D) => a.val) := by
      intro a b hab
      refine ⟨a.property, b.property, ?_⟩
      have hadj := (SimpleGraph.fromRel_adj _ _ _).mp (SimpleGraph.induce_adj.mp hab)
      exact hadj.2.elim id (fun hr hd => hr hd.symm)
    exact Relation.ReflTransGen.lift (fun (a : D) => a.val) hstep _ _ h

private theorem member_connected {r M m : ℕ} {Q X : ℝ} {a : Λ → ℝ}
    (hB : S.HasBounds T u r M Q X m a) {C : Finset Λ} (hc : S.IsMember C)
    (V : Config G n) (hn : S.member T u C V ≠ 0) : T.Connected (S.support C) := by
  have ht : S.test T u V C := by
    by_contra h
    exact hn (by simp [Selections.member, h])
  have hw : S.weight C V ≠ 0 := by
    simpa only [Selections.member, ite_eq_left ht] using hn
  apply support_connected S.supp C hc.1
  intro l hl
  apply hB.conn l
  intro ha
  have hzero := Finset.prod_eq_zero hl ha
  have hb := hB.value C hc V ht
  rw [hzero, mul_zero] at hb
  exact hw (norm_le_zero_iff.mp hb)

theorem cover_measurable [Countable Λ] (hL : S.IsLocal T u) (P : Finset G)
    (J : Finset (EdgeOf G)) : Measurable (S.coverOut T u P J) := by
  let _ : Countable G := T.countable
  unfold Selections.coverOut
  apply Measurable.tsum
  intro D
  unfold Selections.coverSummand
  split_ifs
  · apply Finset.measurable_prod
    intro x _
    cases x with
    | inl l => exact corr_measurable hL l
    | inr C => exact member_measurable hL C
  · exact measurable_const

theorem cover_local {r M : ℕ} {s B : ℝ} (hL : S.IsLocal T u)
    (hF : (S.smoothOut T u).IsRegular T r M u s B) (P : Finset G)
    (J : Finset (EdgeOf G)) : DependsOn (S.coverOut T u P J) (P : Set G) := by
  intro V W h
  unfold Selections.coverOut
  apply tsum_congr
  intro D
  unfold Selections.coverSummand
  split_ifs with hd
  · apply Finset.prod_congr rfl
    intro x hx
    have hsub : S.joinSupp x ⊆ P := by
      rw [← hd.2.1]
      exact Finset.subset_biUnion_of_mem _ hx
    cases x with
    | inl l => exact corr_local hF l (fun y hy => h y (hsub hy))
    | inr C =>
      exact member_local hL (hd.1.2.2.1 C (Finset.mem_toRight.mpr hx))
        (fun y hy => h y (hsub hy))
  · rfl

theorem cover_invariant {r M : ℕ} {s B : ℝ} (hL : S.IsLocal T u)
    (hF : (S.smoothOut T u).IsRegular T r M u s B) (P : Finset G)
    (J : Finset (EdgeOf G)) (g : Amb n ≃ₗᵢ[ℝ] Amb n) (V : Config G n) :
    S.coverOut T u P J (rotConfig g V) = S.coverOut T u P J V := by
  unfold Selections.coverOut
  apply tsum_congr
  intro D
  unfold Selections.coverSummand
  split_ifs
  · apply Finset.prod_congr rfl
    intro x _
    cases x with
    | inl l => exact corr_invariant hF l g V
    | inr C => exact member_invariant hL C g V
  · rfl

private theorem summand_active {r M m : ℕ} {s B Q X : ℝ} {a : Λ → ℝ}
    (hL : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hF : (S.smoothOut T u).IsRegular T r M u s B)
    (P : Finset G) (J : Finset (EdgeOf G))
    (D : Finset (Selections.CorrKey G ⊕ Finset Λ)) (V : Config G n)
    (hn : S.coverSummand T u P J D V ≠ 0) :
    J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J, u < ‖T.diff V e‖ := by
  have hd : S.IsJoined D ∧ supportUnion S.joinSupp D = P ∧
      D.toRight.biUnion S.outsOf = J := by
    by_contra h
    exact hn (by simp only [Selections.coverSummand, ite_eq_right h])
  have hprod : ∀ x ∈ D,
      Sum.elim (fun l => S.corr T u l V) (fun C => S.member T u C V) x ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (by simpa only [Selections.coverSummand, ite_eq_left hd] using hn)
  have hs (C : Finset Λ) (hC : C ∈ D.toRight) : S.test T u V C := by
    by_contra ht
    exact hprod (Sum.inr C) (Finset.mem_toRight.mp hC)
      (by simp only [Sum.elim_inr, Selections.member, ite_eq_right ht])
  have hsites (e : EdgeOf G) (he : e ∈ J) : e.1 ∈ P ∧ T.tip e ∈ P := by
    rw [← hd.2.2] at he
    obtain ⟨C, hC, he⟩ := Finset.mem_biUnion.mp he
    have hsub : S.support C ⊆ P := by
      rw [← hd.2.1]
      exact Finset.subset_biUnion_of_mem S.joinSupp (Finset.mem_toRight.mp hC)
    have h := selection_endpoints hL (Or.inr he)
    exact ⟨hsub h.1, hsub h.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨x, hx⟩⟩ := hd.1.1.nonempty
    have hex : D.toRight.Nonempty := by
      cases x with
      | inl l =>
        obtain ⟨C, hC, _⟩ := hd.1.2.2.2 l (Finset.mem_toLeft.mpr hx)
        exact ⟨C, hC⟩
      | inr C => exact ⟨C, Finset.mem_toRight.mpr hx⟩
    obtain ⟨C, hC⟩ := hex
    obtain ⟨e, he⟩ := (hd.1.2.2.1 C hC).2.2
    exact ⟨e, hd.2.2 ▸ Finset.mem_biUnion.mpr ⟨C, hC, he⟩⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hsites e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hsites e he).2
  · rw [← hd.2.1]
    apply support_connected S.joinSupp D hd.1.1
    intro x hx
    cases x with
    | inl l => exact (corr_support hF l V (hprod _ hx)).2
    | inr C =>
      exact member_connected hB (hd.1.2.2.1 C (Finset.mem_toRight.mpr hx)) V (hprod _ hx)
  · intro e he
    rw [← hd.2.2] at he
    obtain ⟨C, hC, he⟩ := Finset.mem_biUnion.mp he
    exact (hs C hC).1 e he

theorem cover_active {r M m : ℕ} {s B Q X : ℝ} {a : Λ → ℝ}
    (hL : S.IsLocal T u) (hB : S.HasBounds T u r M Q X m a)
    (hF : (S.smoothOut T u).IsRegular T r M u s B)
    (P : Finset G) (J : Finset (EdgeOf G)) (V : Config G n)
    (hn : S.coverOut T u P J V ≠ 0) :
    J.Nonempty ∧ T.sites J ⊆ P ∧ T.Connected P ∧ ∀ e ∈ J, u < ‖T.diff V e‖ := by
  have hex : ∃ D, S.coverSummand T u P J D V ≠ 0 := by
    by_contra! h
    exact hn (by simp only [Selections.coverOut, h, tsum_zero])
  obtain ⟨D, hD⟩ := hex
  exact summand_active hL hB hF P J D V hD

end SigmaModel.LogCover
