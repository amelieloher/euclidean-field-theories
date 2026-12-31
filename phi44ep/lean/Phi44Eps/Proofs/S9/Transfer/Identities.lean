module

public import Phi44Eps.Proofs.S9.Transfer.FunctionalBounds
public import Phi44Eps.Proofs.S9.Transfer.Path

/-!
# The terms of Itô's formula for the truncated source

The derivatives of `z ↦ ∂ˡT(z_0)[z₁,…,z_l]` in the directions of the drift and of the responses, and the second derivative with the covariance of the noise, at the values `z = ψ(k,w₁,…,w_l)`.
-/

public section

open Finset

namespace Phi44Eps.Proofs.Transfer

variable {l : ℕ} {Λ : Finset Site}

/-- The coordinates of the source and of the directions, multiplied by `ψ`. -/
@[expose] def state (Λ : Finset Site) (ψ : Site → ℝ) (k : Field) (w : Fin l → Field) : Coord l Λ → ℝ := fun p => ψ p.2 * match p.1 with
  | none => k p.2
  | some j => w j p.2

theorem embed_state_none {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (k : Field) (w : Fin l → Field) : embed (state Λ ψ k w) none = cutField ψ k := by
  funext x
  by_cases h : x ∈ Λ
  · simp [embed, h, state, cutField]
  · simp [embed, h, cutField, hψ x h]

theorem embed_state_some {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (k : Field) (w : Fin l → Field) (j : Fin l) : embed (state Λ ψ k w) (some j) = cutField ψ (w j) := by
  funext x
  by_cases h : x ∈ Λ
  · simp [embed, h, state, cutField]
  · simp [embed, h, cutField, hψ x h]

theorem finite_cutField {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (h : Field) : (cutField ψ h).support.Finite :=
  Λ.finite_toSet.subset fun x hx => by
    by_contra h'
    exact hx (by simp only [cutField, hψ x h', zero_mul])

/-- The value at the state. -/
theorem jetFun_state (T : SourceJet) {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (k : Field) (w : Fin l → Field) : jetFun T l Sum.inl (state Λ ψ k w) = T l (cutField ψ k) fun i => cutField ψ (w i) := by
  simp only [jetFun, slot, embed_state_none hψ, embed_state_some hψ]

/-- Expansion of one direction with support in `Λ`. -/
theorem expand_direction {T : SourceJet} (hT : IsSourceJet T) {n : ℕ} (hn : 1 ≤ n) {h : Field} (hh : IsSource h) {v : Fin n → Field} (hv : ∀ i, (v i).support.Finite) (i : Fin n) {u : Field} (hu : ∀ x, x ∉ Λ → u x = 0) :
    T n h (Function.update v i u) = ∑ x : Λ, u x * T n h (Function.update v i (Pi.single (x : Site) 1)) := by
  have e : u = ∑ x ∈ Λ, u x • (Pi.single x (1 : ℝ) : Field) := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    by_cases hy : y ∈ Λ
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, hu y hy]
  conv_lhs => rw [e]
  rw [jet_expand_one hT hn hh hv i Λ u, ← Finset.sum_coe_sort Λ fun x => u x * T n h (Function.update v i (Pi.single x 1))]

theorem snoc_eq_update {n : ℕ} (v : Fin n → Field) (u : Field) : snoc v u = Function.update (snoc v 0) (Fin.last n) u := (Fin.update_snoc_last ..).symm

theorem finite_snoc {n : ℕ} {v : Fin n → Field} (hv : ∀ i, (v i).support.Finite) {u : Field} (hu : u.support.Finite) (i : Fin (n + 1)) : (snoc v u i).support.Finite := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rwa [snoc_last]
  · rw [snoc_castSucc]; exact hv i

theorem expand_snoc {T : SourceJet} (hT : IsSourceJet T) {n : ℕ} {h : Field} (hh : IsSource h) {v : Fin n → Field} (hv : ∀ i, (v i).support.Finite) {u : Field} (hu : ∀ x, x ∉ Λ → u x = 0) :
    T (n + 1) h (snoc v u) = ∑ x : Λ, u x * T (n + 1) h (snoc v (Pi.single (x : Site) 1)) := by
  rw [snoc_eq_update, expand_direction hT (Nat.le_add_left 1 n) hh (finite_snoc hv (by simp)) _ hu]
  simp only [← snoc_eq_update]

/-- **The first derivative** in the direction of the drift and of the responses. -/
theorem sum_jetPartial {T : SourceJet} (hT : IsSourceJet T) (hl : 1 ≤ l) {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (k β : Field) (w ρ : Fin l → Field) (c : ℝ) :
    ∑ p, c * state Λ ψ β ρ p * jetPartial T l Sum.inl p (state Λ ψ k w) =
      c * (T (l + 1) (cutField ψ k) (snoc (fun i => cutField ψ (w i)) (cutField ψ β)) + ∑ i, T l (cutField ψ k) (Function.update (fun i => cutField ψ (w i)) i (cutField ψ (ρ i)))) := by
  have hk := isSource_of_finite (finite_cutField hψ k)
  have hw (i : Fin l) := finite_cutField hψ (w i)
  have hz (u : Field) (x : Site) (hx : x ∉ Λ) : cutField ψ u x = 0 := by simp only [cutField, hψ x hx, zero_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_option, mul_add]
  congr 1
  · rw [expand_snoc hT hk hw (hz β), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [jetPartial, jetFun_snoc, slot, embed_state_none hψ, embed_state_some hψ, state, cutField, snoc]
    ring
  · have e (i : Fin l) := expand_direction hT hl hk hw i (hz (ρ i))
    simp only [e, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    have h1 : jetPartial T l Sum.inl (some j, x) (state Λ ψ k w) = T l (cutField ψ k) (Function.update (fun i => cutField ψ (w i)) j (Pi.single (x : Site) 1)) := by
      simp only [jetPartial]
      rw [sum_eq_single j (fun i _ hi => ite_eq_right fun h => hi (Sum.inl_injective h)) (fun h => absurd (mem_univ j) h), ite_eq_left rfl, jetFun_update]
      simp only [slot, embed_state_none hψ, embed_state_some hψ]
    rw [h1]
    simp only [state, cutField]
    ring

/-- **The second derivative** with the covariance of the noise. -/
theorem sum_jetPartial₂ {T : SourceJet} {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) (k : Field) (w : Fin l → Field) {Q : Site → ℝ} (hQ : ∀ x, Q (-x) = Q x) (c : ℝ) :
    ∑ p : Coord l Λ, ∑ q : Coord l Λ, (match p.1 with | none => ψ p.2 | some _ => 0) * (match q.1 with | none => ψ q.2 | some _ => 0) * (Q (p.2 - q.2) / c) * jetPartial₂ T l Sum.inl q p (state Λ ψ k w) =
      c⁻¹ * ∑' p : Site × Site, Q (p.1 - p.2) * ψ p.1 * ψ p.2 * T (l + 1 + 1) (cutField ψ k) (snoc (snoc (fun i => cutField ψ (w i)) (Pi.single p.1 1)) (Pi.single p.2 1)) := by
  rw [tsum_eq_sum (s := Λ ×ˢ Λ) fun p hp => ?_, sum_product, mul_sum]
  · simp only [Fintype.sum_prod_type, Fintype.sum_option, zero_mul, mul_zero, sum_const_zero, add_zero]
    rw [sum_comm, ← sum_coe_sort Λ]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_coe_sort Λ, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have h1 : jetPartial₂ T l Sum.inl (none, y) (none, x) (state Λ ψ k w) = T (l + 1 + 1) (cutField ψ k) (snoc (snoc (fun i => cutField ψ (w i)) (Pi.single (y : Site) 1)) (Pi.single (x : Site) 1)) := by
      change jetFun T (l + 1 + 1) _ _ = _
      rw [jetFun, slot_comp_snoc, slot_comp_snoc]
      simp only [slot, embed_state_none hψ, embed_state_some hψ, snoc]
    rw [h1, ← hQ, neg_sub, div_eq_mul_inv]
    ring
  · rw [mem_product, not_and_or] at hp
    rcases hp with hp | hp
    · rw [hψ _ hp]; ring
    · rw [hψ _ hp]; ring

end Phi44Eps.Proofs.Transfer
