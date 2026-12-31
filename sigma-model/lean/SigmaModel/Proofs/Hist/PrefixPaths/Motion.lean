module

public import SigmaModel.Statements.Hist.Prefix

/-! # HistoryPrefixMotion (P2:L3626–3637, L3719)

On occurrence the pair differs by one attempt. The fractional move inherits its
spatial support and speed from the rules.
-/

public section

namespace SigmaModel

open Compact Hist

namespace HistoryPrefixMotion

variable {X Y J : Type} {R n : ℕ}
  {d : StepData X Y (Site R R) J n}

private theorem after_eq (o : PrefixOrder d) (z : State X Y n × d.Word)
    {t : ℕ} {j : J} {i : Fin z.2.1.2.1.val} (ht : 1 ≤ t)
    (hi : (o z.2 j)[t - 1]? = some i) :
    o.after d t j z = attemptMap (z.2.attempt i) (o.before d t j z) := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi
  have he : t - 1 + 1 = t := by omega
  have htake : (o z.2 j).take t = (o z.2 j).take (t - 1) ++ [i] := by
    rw [← he, List.take_succ_eq_append_getElem hlt, hget, he]
  simp only [PrefixOrder.after, PrefixOrder.before, htake, List.map_append, List.map_singleton,
    runState, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem proof : HistoryPrefixMotion.Stmt := by
  intro n _ C P c₀ cPath _ _ _ R _ _ X Y J _ _ _ _ _ _ d hr _ o _ t j z hz
  obtain ⟨ht, i, hi, hj⟩ := hz
  have ha := after_eq o z ht hi
  let r := o.before d t j z
  have hp (s : ℝ) : o.path d t j s z =
      match (z.2.attempt i).2 with
      | none => r.1
      | some mark => ((d.rules (z.2.attempt i).1).path mark s r).1 := by
    cases hm : (z.2.attempt i).2 <;> simp [PrefixOrder.path, hi, hm, r]
  subst j
  cases hm : (z.2.attempt i).2 with
  | none =>
    have hsame : o.after d t (z.2.attempt i).1 z = r := by
      simpa only [attemptMap, hm, Equiv.refl_apply] using ha
    refine ⟨fun x _ => ?_, fun _ s s' _ _ _ _ x => ?_⟩
    · simp only [PrefixOrder.pair, hsame, r]
    · simp only [hp, hm, sub_self, norm_zero, PrefixOrder.pair]
      exact ⟨mul_nonneg (by linarith [hr.positive.1]) (abs_nonneg _), fun _ => rfl⟩
  | some mark =>
    have hmap : o.after d t (z.2.attempt i).1 z =
        (d.rules (z.2.attempt i).1).map mark r := by
      simpa only [attemptMap, hm] using ha
    refine ⟨fun x hx => ?_, fun hpaths s s' hs hs₁ hs' hs₁' x => ?_⟩
    · simpa only [PrefixOrder.pair, hmap] using
        ((hr.locality (z.2.attempt i).1).2.1 r mark x hx).symm
    · simp only [hp, hm, PrefixOrder.pair]
      exact ⟨hr.pathSpeed hpaths _ mark r s s' hs hs₁ hs' hs₁' (Sum.inl x),
        fun hx => hr.pathLocal hpaths _ mark s hs hs₁ r _ hx (Sum.inl x)
          (Finset.mem_singleton_self _)⟩

end HistoryPrefixMotion
end SigmaModel
