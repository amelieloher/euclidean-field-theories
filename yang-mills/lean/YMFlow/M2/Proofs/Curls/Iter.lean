module

public import YMFlow.M2.Proofs.Curls.ClaimStep

/-!
# l.curls, Step 3: the homotopies in the slots before the last (06:416)

For `k + 2` slots, `𝓕 = Q_{k←last} ⋯ Q_{0←last} u_1'`; then `∂_0 ⋯ ∂_k 𝓕 = u_1'` (`bdUp`), and `𝓕` has
degree two in every slot.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.Curls

open YMFlow

theorem MOk_id {n : ℕ} : MOk (id : En n → En n) :=
  ⟨monotone_id, fun _ hf => hf, fun ν hν =>
    ⟨ν, hν, 1, ENNReal.one_ne_top, fun f hf i j => by
      show Nm ν j f ≤ 1 * Nm ν i f
      rw [one_mul, Nm_indep ν hf j i]⟩⟩

/-- The identity operator. -/
def GOp.idG (n : ℕ) : GOp n n where
  T := LinearMap.id
  TM := id
  ok := MOk_id
  pt _ _ := le_rfl
  good _ hu := hu

/-- The slot `j` among the first `k + 1`. -/
def sl (k j : ℕ) : Fin (k + 2) := Fin.castSucc (Fin.ofNat (k + 1) j)

theorem sl_ne_last (k j : ℕ) : sl k j ≠ Fin.last (k + 1) := (Fin.castSucc_lt_last _).ne

theorem sl_val {k j : ℕ} (hj : j < k + 1) : (sl k j : ℕ) = j := by
  simp only [sl, Fin.val_castSucc, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt hj

theorem sl_ne {k i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) (h : i ≠ j) : sl k i ≠ sl k j := by
  intro h'
  have := congrArg Fin.val h'
  rw [sl_val hi, sl_val hj] at this
  exact h this

theorem exists_sl {k : ℕ} {s : Fin (k + 2)} (hs : s ≠ Fin.last (k + 1)) : ∃ i, i < k + 1 ∧ s = sl k i := by
  refine ⟨s.val, ?_, ?_⟩
  · have := Fin.val_lt_last hs; simpa using this
  · have h : s.val < k + 1 := by have := Fin.val_lt_last hs; simpa using this
    exact Fin.ext (by rw [sl_val h])

/-- `Q_{j-1←last} ⋯ Q_{0←last}`. -/
def iterG (k : ℕ) : ℕ → GOp (k + 2) (k + 2)
  | 0 => GOp.idG (k + 2)
  | j + 1 => (QsG (sl_ne_last k j)).comp (iterG k j) 0

theorem iterG_succ (k j : ℕ) (w : Ch (k + 2)) :
    (iterG k (j + 1)).T w = Qs (sl k j) (Fin.last (k + 1)) ((iterG k j).T w) := rfl

/-- `∂_0 ⋯ ∂_{j-1}`. -/
def bdUp (k : ℕ) : ℕ → Ch (k + 2) → Ch (k + 2)
  | 0, w => w
  | j + 1, w => bdUp k j (bdS (sl k j) w)

/-- The invariant of Step 3. -/
theorem iter_spec {k : ℕ} {w : Ch (k + 2)} (hg : Good w)
    (hc : ∀ s, s ≠ Fin.last (k + 1) → bdS s w = 0)
    (hd1 : ∀ s, s ≠ Fin.last (k + 1) → DegSupp w s 1) (hdL : DegSupp w (Fin.last (k + 1)) 2) :
    ∀ j, j ≤ k + 1 →
      (∀ i, j ≤ i → i < k + 1 → bdS (sl k i) ((iterG k j).T w) = 0) ∧
      (∀ i, j ≤ i → i < k + 1 → DegSupp ((iterG k j).T w) (sl k i) 1) ∧
      (∀ i, i < j → DegSupp ((iterG k j).T w) (sl k i) 2) ∧
      DegSupp ((iterG k j).T w) (Fin.last (k + 1)) 2 ∧ bdUp k j ((iterG k j).T w) = w
  | 0, _ => ⟨fun i _ _ => hc _ (sl_ne_last k i), fun i _ _ => hd1 _ (sl_ne_last k i),
      fun i hi => absurd hi (Nat.not_lt_zero i), hdL, rfl⟩
  | j + 1, hj => by
    obtain ⟨ic, id1, id2, idL, iup⟩ := iter_spec hg hc hd1 hdL j (by omega)
    have hjk : j < k + 1 := by omega
    have hgW : Good ((iterG k j).T w) := (iterG k j).good w hg
    rw [iterG_succ]
    refine ⟨fun i hi hik => ?_, fun i hi hik => ?_, fun i hi => ?_, ?_, ?_⟩
    · rw [bdS_Qs_comm (sl_ne (by omega) hjk (by omega)) (sl_ne_last k i), ic i (by omega) hik,
        map_zero]
    · exact degSupp_lift_ne Qh (sl_ne (by omega) hjk (by omega)) _ (id1 i (by omega) hik)
    · by_cases hij : i = j
      · subst hij
        exact degSupp_Qs _ (id1 i le_rfl hjk)
      · exact degSupp_lift_ne Qh (sl_ne (by omega) hjk hij) _ (id2 i (by omega))
    · exact degSupp_lift_ne Qh (sl_ne_last k j).symm _ idL
    · show bdUp k j (bdS (sl k j) (Qs (sl k j) (Fin.last (k + 1)) ((iterG k j).T w))) = w
      rw [bdS_Qs_closed (sl_ne_last k j) (good_slSum hgW (sl_ne_last k j).symm) (ic j le_rfl hjk)
        (id1 j le_rfl hjk) le_rfl, iup]

/-- The construction: the claim, then the homotopies in the slots before the last. -/
def mainG (k : ℕ) : GOp (k + 2) (k + 2) := (iterG k (k + 1)).comp (claimG (k + 1) 1) 0

/-- **The construction inverts the boundaries.** If the output `w` of the claim satisfies its
conclusion, `∂_last ∂_0 ⋯ ∂_k 𝓕 = u` and `𝓕` has degree two in every slot. -/
theorem main_spec {k : ℕ} {u : Ch (k + 2)} (hu : Good u)
    (hout : OutC ((claimG (k + 1) 1).T u) u 1) :
    bdS (Fin.last (k + 1)) (bdUp k (k + 1) ((mainG k).T u)) = u ∧ ∀ s, DegSupp ((mainG k).T u) s 2 := by
  obtain ⟨e, hc, hd1, hdL⟩ := hout
  obtain ⟨_, _, id2, idL, iup⟩ := iter_spec ((claimG (k + 1) 1).good u hu) hc hd1 hdL (k + 1) le_rfl
  refine ⟨?_, fun s => ?_⟩
  · show bdS _ (bdUp k (k + 1) ((iterG k (k + 1)).T ((claimG (k + 1) 1).T u))) = u
    rw [iup, e]
  · by_cases hs : s = Fin.last (k + 1)
    · subst hs; exact idL
    · obtain ⟨i, hi, rfl⟩ := exists_sl hs
      exact id2 i hi

/-- The output of the claim for two slots (`k = 0`), when `u_3` vanishes at `k_1 = 0`. -/
theorem out_two {u : Ch 2} (hu : InC u 1) (h3 : S1 (c3 u) = 0) :
    OutC ((claimG 1 1).T u) u 1 := by
  have h : claimG 1 1 = stepG (claimG 0 3) := by simp [claimG]
  rw [h]
  refine step_spec (m := 0) _ hu le_rfl fun _ => ?_
  rw [h3]
  exact ⟨map_zero _, fun s _ => map_zero _, fun s _ => degSupp_zero s 1, degSupp_zero _ _⟩

/-- The output of the claim for at least three slots. -/
theorem out_big {k : ℕ} (hk : 1 ≤ k) {u : Ch (k + 2)} (hu : InC u 1) :
    OutC ((claimG (k + 1) 1).T u) u 1 :=
  claim_spec (k + 1) 1 u hu le_rfl (by omega)

end YMFlow.M2.Proofs.Curls
