module

public import SigmaModel.Proofs.Hist.Reconstruction.Supported

/-!
# `HistorySupportedReconstruction.proof` (P2:L1857, L3827)

The full run of `exists_run` is made into a word. Its length is within the attempt budget
since a label is attempted at most once more than the failures at its neighbours. Its
failures form exactly the members of the collection.
-/

public section

namespace SigmaModel.HistorySupportedReconstruction

open Compact Hist MoveEndCounts

variable {X Y J : Type} [Fintype J] [LinearOrder J] {R n : ℕ}
  {d : StepData X Y (Site R R) J n}

/-- A sum over the occupied slots is a sum over the list of members. -/
theorem sum_members (γ : d.Collection) (F : J → ℕ) (f : d.Word → ℕ)
    (hF : ∀ j g, γ j = Sum.inr g → F j = f g) :
    ∑ j ∈ members γ, F j = ((memberList γ).map f).sum := by
  have h : ∀ l : List J, (∀ j ∈ l, (γ j).isRight = true) →
      (l.map F).sum = ((l.filterMap fun j => (γ j).getRight?).map f).sum := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons j l ih =>
      intro hl
      have hj := hl j List.mem_cons_self
      rw [List.map_cons, List.sum_cons, ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]
      cases hγ : γ j with
      | inl u =>
        rw [hγ] at hj
        exact Bool.noConfusion hj
      | inr g =>
        rw [List.filterMap_cons_some (b := g) (by rw [hγ]; rfl), List.map_cons, List.sum_cons,
          hF j g hγ]
  unfold memberList
  rw [← h _ fun j hj => (Finset.mem_filter.1 ((Finset.mem_sort (α := J) _).1 hj :
      j ∈ members γ)).2,
    ← List.sum_toFinset F ((members γ).sort_nodup (· ≤ ·)), Finset.sort_toFinset]

/-- The collection of a word whose failures are the interleaved members is that
collection. -/
theorem collection_eq {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {g : d.Word}
    (hfail : ∀ j, j ∈ g.1.failures ↔ ∃ h ∈ memberList γ, j ∈ h.1.failures)
    (hres : ∀ h ∈ memberList γ, g.restrict h.1.1 = h) : g.collection = γ := by
  classical
  have hhist : ∀ h ∈ memberList γ, h.IsHistory d.cap := by
    intro h hh
    obtain ⟨j, hj⟩ := mem_memberList.1 hh
    exact (hγ.1 j h hj).1
  have hsym : Std.Symm fun g k : d.Word => g.compatible k := ⟨fun _ _ h => Disjoint.symm h⟩
  have hsub : ∀ h ∈ memberList γ, ∀ a ∈ h.1.failures, neighbours d.rules a ⊆ h.1.1 := by
    intro h hh a ha k hk
    rw [(hhist h hh).2.2.1]
    exact Finset.mem_biUnion.2 ⟨a, ha, hk⟩
  have hcomp : ∀ h ∈ memberList γ, ∀ j ∈ h.1.failures, g.component j = h.1.failures := by
    intro h hh j hj
    unfold Hist.Word.component
    ext k
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨-, hk⟩
      induction hk with
      | refl => exact hj
      | @tail a b _ hab ih =>
        obtain ⟨-, hb, hadj⟩ := hab
        obtain ⟨h', hh', hb'⟩ := (hfail b).1 hb
        obtain ⟨c, hc⟩ := hadj
        rw [Finset.mem_inter] at hc
        by_cases he : h = h'
        · exact he ▸ hb'
        exact absurd (hsub h' hh' b hb' hc.2) (Finset.disjoint_left.1
          ((pairwise_memberList hγ).forall hh hh' he) (hsub h hh a ih hc.1))
    · intro hk
      refine ⟨(hfail k).2 ⟨h, hh, hk⟩, ?_⟩
      refine Relation.ReflTransGen.mono ?_ _ _ ((hhist h hh).2.1.2 j hj k hk)
      rintro a b ⟨ha, hb, hab⟩
      exact ⟨(hfail a).2 ⟨h, hh, ha⟩, (hfail b).2 ⟨h, hh, hb⟩, hab⟩
  funext j
  unfold Hist.Word.collection
  cases hj : γ j with
  | inr h =>
    have hh : h ∈ memberList γ := mem_memberList.2 ⟨j, hj⟩
    obtain ⟨-, hjf, hmin⟩ := hγ.1 j h hj
    have hc := hcomp h hh j hjf
    rw [ite_eq_left ⟨(hfail j).2 ⟨h, hh, hjf⟩, by rw [hc]; exact hmin⟩, hc,
      ← (hhist h hh).2.2.1, hres h hh]
  | inl u =>
    rw [ite_eq_right]
    rintro ⟨hjf, hmin⟩
    obtain ⟨h, hh, hjh⟩ := (hfail j).1 hjf
    obtain ⟨i, hi⟩ := mem_memberList.1 hh
    obtain ⟨-, hif, himin⟩ := hγ.1 i h hi
    rw [hcomp h hh j hjh] at hmin
    rw [le_antisymm (hmin i hif) (himin j hjh), hi] at hj
    exact Sum.inr_ne_inl hj

end SigmaModel.HistorySupportedReconstruction

namespace SigmaModel

open Compact Hist MoveEndCounts HistorySupportedReconstruction

/-- P2:L1857, L3827. -/
theorem HistorySupportedReconstruction.proof : HistorySupportedReconstruction.Stmt := by
  intro n _ C P c₀ cPath hC _ _ R _ _ X Y J _ _ _ _ _ _ d h _ r hr γ hγ
  classical
  obtain ⟨p, hpg, hp01, M, hM, hsched, hfilter, hrun, hsup, hcount⟩ := exists_run h hr hγ
  have hvalid := hγ.2.1
  have hhist : ∀ g ∈ memberList γ, g.IsHistory d.cap := by
    intro g hg
    obtain ⟨j, hj⟩ := mem_memberList.1 hg
    exact (hvalid.1 j g hj).1
  refine ⟨fun x => ?_, ?_⟩
  · refine le_trans (Nat.cast_le.2 ?_) (hcount x)
    refine le_of_eq_of_le (sum_members γ _ (fun g : d.Word =>
      (g.attempts.filter fun a : Attempt d.rules =>
        a.2.isSome && x ∈ (d.rules a.1).moving).length) fun j g hg => by rw [hg]) ?_
    rw [← List.countP_eq_length_filter, hM, countP_merged, pieces, List.map_append,
      List.sum_append, List.map_map]
    refine le_of_eq_of_le (congrArg List.sum (List.map_congr_left fun g _ => ?_))
      (Nat.le_add_right _ _)
    exact List.countP_eq_length_filter.symm
  · have hfail : ∀ k, ((M.map tag).countP fun a => a.2 && decide (a.1 = k) : ℝ) ≤ C := by
      intro k
      obtain ⟨x, hx⟩ := (h.moving k).1
      refine le_trans (Nat.cast_le.2 ?_) (hcount x)
      rw [List.countP_map, ← List.countP_eq_length_filter]
      refine List.countP_mono_left fun a _ ha => ?_
      simp only [Function.comp, tag, Bool.and_eq_true, decide_eq_true_eq] at ha ⊢
      exact ⟨ha.1, (of_decide_eq_true ha.2) ▸ hx⟩
    have hlen : M.length ≤ d.budget := by
      have h1 := sched_length_le hsched self_mem_neighbours mem_neighbours_comm
        (zero_le_one.trans hC) (fun j => (d.rules j).moving.card)
        (fun j => Finset.card_pos.2 (h.moving j).1) hfail
      rw [List.length_map] at h1
      exact_mod_cast h1.trans h.cap.2.1
    let g : d.Word := wordOf Finset.univ p M hlen
    have hatt : g.attempts = M := attempts_wordOf _ _ _ _
    have hflags : Flags g := flags_wordOf _ _ _ _
    have hpri : ∀ j, g.priority j = p j :=
      fun j => priority_wordOf p M hlen (Finset.mem_univ j)
    have hg : g.Valid := by
      refine (valid_iff g).2 ⟨fun j _ => hpri j ▸ hp01 j, hflags, ?_⟩
      have hp' : g.priority = p := funext hpri
      have hnb : (fun j => neighbours d.rules j ∩ Finset.univ) = neighbours d.rules :=
        funext fun j => Finset.inter_univ _
      change Sched (fun j => neighbours d.rules j ∩ Finset.univ) g.priority Finset.univ
        (g.attempts.map tag)
      rw [hnb, hp', hatt]
      exact hsched
    refine ⟨g, hg, rfl, ?_, by rw [hatt]; exact hsup, by rw [hatt]; exact hrun⟩
    refine collection_eq hvalid (fun j => ?_) fun k hk => ?_
    · rw [mem_failures hflags, hatt]
      constructor
      · rintro ⟨a, ha, rfl, has⟩
        rw [hM] at ha
        obtain ⟨u, hu, hau⟩ := mem_merged.1 ha
        rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hu
          exact ⟨k, hk, (mem_failures (history_flags (hhist k hk)) _).2 ⟨a, hau, rfl, has⟩⟩
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hu
          rw [List.mem_singleton.1 hau] at has
          exact Bool.noConfusion has
      · rintro ⟨k, hk, hj⟩
        obtain ⟨a, ha, haj, has⟩ := (mem_failures (history_flags (hhist k hk)) _).1 hj
        rw [← hfilter k hk] at ha
        exact ⟨a, (List.mem_filter.1 ha).1, haj, has⟩
    · refine word_ext rfl ?_ (flags_restrict hflags _) (history_flags (hhist k hk))
        fun j hj => ?_
      · rw [attempts_restrict, hatt]
        exact hfilter k hk
      · have hj' : j ∈ k.1.1 := hj
        rw [priority_restrict g hj', hpri, hpg k hk j hj']

end SigmaModel
