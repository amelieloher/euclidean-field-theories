module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The number of vertex sets reached from a given set

A general count used by `CalTraceCover` (P2:L4618–4625). In a directed graph whose out-degrees
are at most `Δ`, the sets of at most `t` vertices all of which are reached, inside the set, from
vertices of `I` are at most `2 ^ (|I| + Δ t)`. No connectedness of the whole set is asked.
-/

public section

namespace SigmaModel.CalTraceCover

variable {V : Type*} (r : V → V → Prop)

/-- Every vertex of `S` is reached from a vertex of `B ∩ S` by a path inside `S`. -/
@[expose] def Reached (B S : Finset V) : Prop :=
  ∀ u ∈ S, ∃ b ∈ B, b ∈ S ∧
    Relation.ReflTransGen (fun a c => a ∈ S ∧ c ∈ S ∧ r a c) b u

variable {r} [DecidableEq V]

/-- Removing a vertex `v` of `S`, its out-neighbours become new sources. -/
private theorem reached_erase {B X S N : Finset V} (hS : Disjoint S X) (h : Reached r B S)
    (v : V) (hN : ∀ w, r v w → w ∈ N) :
    Reached r ((B.erase v ∪ N) \ insert v X) (S.erase v) := by
  have hsrc : ∀ b, b ∈ S → b ≠ v → b ∈ B.erase v ∪ N →
      b ∈ (B.erase v ∪ N) \ insert v X := by
    intro b hb hbv hbN
    refine Finset.mem_sdiff.mpr ⟨hbN, fun hc => ?_⟩
    rcases Finset.mem_insert.mp hc with hc | hc
    · exact hbv hc
    · exact Finset.disjoint_left.mp hS hb hc
  intro u hu
  obtain ⟨huv, huS⟩ := Finset.mem_erase.mp hu
  obtain ⟨b, hbB, hbS, hpath⟩ := h u huS
  clear hu huS
  induction hpath with
  | refl =>
    exact ⟨b, hsrc b hbS huv (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huv, hbB⟩)),
      Finset.mem_erase.mpr ⟨huv, hbS⟩, .refl⟩
  | @tail c e _ hce ih =>
    by_cases hc : c = v
    · have he : e ∈ N := hN e (hc ▸ hce.2.2)
      exact ⟨e, hsrc e hce.2.1 huv (Finset.mem_union_right _ he),
        Finset.mem_erase.mpr ⟨huv, hce.2.1⟩, .refl⟩
    · obtain ⟨b', h1, h2, h3⟩ := ih hc
      exact ⟨b', h1, h2, h3.tail ⟨Finset.mem_erase.mpr ⟨hc, hce.1⟩,
        Finset.mem_erase.mpr ⟨huv, hce.2.1⟩, hce.2.2⟩⟩

variable [Fintype V] [DecidableRel r]

/-- The weighted sum over the reached sets which avoid `X`. -/
private theorem sum_reached_le (Δ : ℕ) (hΔ : ∀ v, (Finset.univ.filter (r v)).card ≤ Δ) :
    ∀ (m : ℕ) (B X : Finset V), (Finset.univ \ X).card = m → Disjoint B X →
      ∀ F : Finset (Finset V), (∀ S ∈ F, Disjoint S X ∧ Reached r B S) →
        ∑ S ∈ F, ((2 : ℝ) ^ Δ)⁻¹ ^ S.card ≤ 2 ^ B.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro B X hm hBX F hF
    set x : ℝ := ((2 : ℝ) ^ Δ)⁻¹ with hx
    have hx0 : 0 ≤ x := by positivity
    rcases B.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · have hsub : F ⊆ {∅} := by
        intro S hS
        refine Finset.mem_singleton.mpr (Finset.eq_empty_of_forall_notMem fun u hu => ?_)
        obtain ⟨b, hb, -⟩ := (hF S hS).2 u hu
        simp at hb
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => pow_nonneg hx0 _).trans ?_
      simp
    have hvX : v ∉ X := Finset.disjoint_left.mp hBX hv
    have hlt : (Finset.univ \ insert v X).card < m := by
      rw [← hm]
      refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff subset_rfl (Finset.subset_insert _ _),
        fun h => ?_⟩
      have := h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩)
      exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)
    obtain ⟨k, hk⟩ : ∃ k, B.card = k + 1 := ⟨B.card - 1, by
      have := Finset.card_pos.mpr ⟨v, hv⟩; omega⟩
    have hkB : (B.erase v).card = k := by
      rw [Finset.card_erase_of_mem hv, hk, Nat.add_sub_cancel]
    have hout : ∑ S ∈ F.filter (fun S => v ∉ S), x ^ S.card ≤ 2 ^ k := by
      rw [← hkB]
      refine ih _ hlt (B.erase v) (insert v X) rfl ?_ _ fun S hS => ?_
      · refine Finset.disjoint_insert_right.mpr ⟨Finset.notMem_erase _ _, ?_⟩
        exact hBX.mono_left (Finset.erase_subset _ _)
      obtain ⟨hSF, hvS⟩ := Finset.mem_filter.mp hS
      refine ⟨Finset.disjoint_insert_right.mpr ⟨hvS, (hF S hSF).1⟩, fun u hu => ?_⟩
      obtain ⟨b, hbB, hbS, hpath⟩ := (hF S hSF).2 u hu
      exact ⟨b, Finset.mem_erase.mpr ⟨fun h => hvS (h ▸ hbS), hbB⟩, hbS, hpath⟩
    let B' := (B.erase v ∪ Finset.univ.filter (r v)) \ insert v X
    have hB' : B'.card ≤ k + Δ :=
      (Finset.card_le_card Finset.sdiff_subset).trans
        ((Finset.card_union_le _ _).trans (by have := hΔ v; omega))
    have hin : ∑ S ∈ F.filter (fun S => v ∈ S), x ^ S.card ≤ x * 2 ^ (k + Δ) := by
      let G := (F.filter fun S => v ∈ S).image fun S => S.erase v
      have hinj : Set.InjOn (fun S : Finset V => S.erase v)
          (F.filter fun S => v ∈ S : Set (Finset V)) := by
        intro S hS T hT h
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT).2]
        exact congrArg (insert v) h
      have e : ∑ S ∈ F.filter (fun S => v ∈ S), x ^ S.card = x * ∑ T ∈ G, x ^ T.card := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [← pow_succ', Finset.card_erase_add_one (Finset.mem_filter.mp hS).2]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hx0
      refine (ih _ hlt B' (insert v X) rfl Finset.sdiff_disjoint G fun T hT => ?_).trans
        (pow_le_pow_right₀ one_le_two hB')
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hSF, -⟩ := Finset.mem_filter.mp hS
      refine ⟨?_, reached_erase (hF S hSF).1 (hF S hSF).2 v fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      exact Finset.disjoint_insert_right.mpr
        ⟨Finset.notMem_erase _ _, (hF S hSF).1.mono_left (Finset.erase_subset _ _)⟩
    have hxk : x * 2 ^ (k + Δ) = 2 ^ k := by
      rw [hx, pow_add]
      field_simp
    rw [← Finset.sum_filter_add_sum_filter_not F (fun S => v ∈ S), hk, pow_succ]
    linarith

/-- With out-degrees at most `Δ`, the sets of at most `t` vertices reached from `I` inside the
set are at most `2 ^ (|I| + Δ t)`. -/
theorem card_reached_le (Δ t : ℕ) (hΔ : ∀ v, (Finset.univ.filter (r v)).card ≤ Δ)
    (I : Finset V) (F : Finset (Finset V)) (hF : ∀ S ∈ F, Reached r I S ∧ S.card ≤ t) :
    F.card ≤ 2 ^ (I.card + Δ * t) := by
  have h := sum_reached_le Δ hΔ _ I ∅ rfl (Finset.disjoint_empty_right _) F
    fun S hS => ⟨Finset.disjoint_empty_right _, (hF S hS).1⟩
  have h1 : (F.card : ℝ) * ((2 : ℝ) ^ Δ)⁻¹ ^ t ≤ 2 ^ I.card := by
    refine le_trans ?_ h
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum F _ _ fun S hS => ?_
    exact pow_le_pow_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) (hF S hS).2
  rw [inv_pow, ← pow_mul, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← pow_add] at h1
  exact_mod_cast h1

end SigmaModel.CalTraceCover
