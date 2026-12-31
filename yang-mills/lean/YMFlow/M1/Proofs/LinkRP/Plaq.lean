module

public import YMFlow.M1.Proofs.LinkRP.Gauge
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09

/-!
# LinkRP: the plaquettes of `Λ_+`, `Λ_-` and the crossing ones, and the reflection of plaquettes
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow

variable {N : ℕ} {L : ℕ+} {h : ℕ}

open Classical in
/-- The plaquettes with all four links in `Λ_+`. -/
noncomputable def PP (L : ℕ+) (h : ℕ) : Finset (Plaq (Torus L)) :=
  Finset.univ.filter fun p => ∀ k, p.links k ∈ YMFlow.LinkRP.PlusLinks L h

open Classical in
/-- The plaquettes with all four links in `Λ_-`. -/
noncomputable def PM (L : ℕ+) (h : ℕ) : Finset (Plaq (Torus L)) :=
  Finset.univ.filter fun p => ∀ k, p.links k ∈ MinusLinks L h

open Classical in
/-- The crossing plaquettes. -/
noncomputable def PQ (L : ℕ+) (h : ℕ) : Finset (Plaq (Torus L)) :=
  Finset.univ.filter fun p => (¬ ∀ k, p.links k ∈ YMFlow.LinkRP.PlusLinks L h) ∧
    ¬ ∀ k, p.links k ∈ MinusLinks L h

/-- The reflected plaquette. -/
def Rpl (p : Plaq (Torus L)) : Plaq (Torus L) :=
  (if p.2.1.2 = 3 then Rpt p.1 - unit 3 else Rpt p.1, p.2)

theorem plaq_i_ne (p : Plaq (Torus L)) : p.2.1.1 ≠ 3 := by
  obtain ⟨x, ⟨i, j⟩, hij⟩ := p
  intro h3
  have : (i : Dir) < j := hij
  simp only at h3
  subst h3
  revert this
  decide +revert

theorem Rpl_links (p : Plaq (Torus L)) :
    (Rpl p).links 0 = sig (p.links (if p.2.1.2 = 3 then 2 else 0)) ∧
    (Rpl p).links 1 = sig (p.links 1) ∧
    (Rpl p).links 2 = sig (p.links (if p.2.1.2 = 3 then 0 else 2)) ∧
    (Rpl p).links 3 = sig (p.links 3) := by
  obtain ⟨x, ⟨i, j⟩, hij⟩ := p
  have hi : i ≠ 3 := plaq_i_ne ⟨x, ⟨i, j⟩, hij⟩
  by_cases hj : j = 3
  · subst hj
    simp only [Rpl, Plaq.links, if_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sig, hi, Rpt_add_unit_of_ne _ hi, Rpt_add_unit_three, sub_eq_add_neg,
      add_assoc, add_comm]
  · have hj' : j ≠ 3 := hj
    simp only [Rpl, Plaq.links, hj, if_false]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sig, hi, hj', Rpt_add_unit_of_ne _ hi, Rpt_add_unit_of_ne _ hj']

theorem Rpl_Rpl (p : Plaq (Torus L)) : Rpl (Rpl p) = p := by
  obtain ⟨x, ⟨i, j⟩, hij⟩ := p
  by_cases hj : j = 3
  · subst hj
    refine Prod.ext ?_ rfl
    simp only [Rpl, if_true]
    funext k
    by_cases hk : k = 3
    · subst hk; simp [Rpt_apply_three, Lib.Misc.unit_apply_LinkRP]
    · simp [Rpt_apply_ne _ hk, Lib.Misc.unit_apply_LinkRP, hk]
  · simp [Rpl, hj, Rpt_Rpt]

/-- The reflection of the action: `ρ(U^R(p)) = ρ(U(Rp))`. -/
theorem rho_hol_pull (U : Field (Torus L) (SU N)) (p : Plaq (Torus L)) :
    rho (hol ((YMFlow.LinkRP.reflT L).pull U) p) = rho (hol U (Rpl p)) := by
  obtain ⟨hl0, hl1, hl2, hl3⟩ := Rpl_links p
  have hi := plaq_i_ne p
  have d0 : (p.links 0).2 ≠ 3 := hi
  have d2 : (p.links 2).2 ≠ 3 := hi
  by_cases hj : p.2.1.2 = 3
  · have d1 : (p.links 1).2 = 3 := hj
    have d3 : (p.links 3).2 = 3 := hj
    simp only [hj, if_true] at hl0 hl2
    rw [Lib.Misc.hol_eq, Lib.Misc.hol_eq, pull_refl, pull_refl, pull_refl, pull_refl, if_neg d0, if_pos d1, if_neg d2,
      if_pos d3, hl0, hl1, hl2, hl3]
    refine (congrArg rho ?_).trans (rho_conj_inv (U (sig (p.links 3))) _)
    group
  · have d1 : (p.links 1).2 ≠ 3 := hj
    have d3 : (p.links 3).2 ≠ 3 := hj
    simp only [hj, if_false] at hl0 hl2
    rw [Lib.Misc.hol_eq, Lib.Misc.hol_eq, pull_refl, pull_refl, pull_refl, pull_refl, if_neg d0, if_neg d1, if_neg d2,
      if_neg d3, hl0, hl1, hl2, hl3]

theorem Rpl_links_sig (p : Plaq (Torus L)) (k : Fin 4) :
    ∃ k', (Rpl p).links k = sig (p.links k') := by
  obtain ⟨h0, h1, h2, h3⟩ := Rpl_links p
  fin_cases k
  exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]

theorem Rpl_mem_PM (hL : (L : ℕ) = 2 * h) {p : Plaq (Torus L)} (hp : p ∈ PP L h) :
    Rpl p ∈ PM L h := by
  classical
  simp only [PP, PM, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro k
  obtain ⟨k', hk'⟩ := Rpl_links_sig p k
  rw [hk']
  exact sig_P hL _ (hp k')

theorem Rpl_mem_PP (hL : (L : ℕ) = 2 * h) {p : Plaq (Torus L)} (hp : p ∈ PM L h) :
    Rpl p ∈ PP L h := by
  classical
  simp only [PP, PM, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro k
  obtain ⟨k', hk'⟩ := Rpl_links_sig p k
  rw [hk']
  exact sig_M hL _ (hp k')

/-- The time of the far corners: `x_3` or `x_3 + 1`. -/
def bt (p : Plaq (Torus L)) : ZMod (L : ℕ) := p.1 3 + if p.2.1.2 = 3 then 1 else 0

theorem links_times (p : Plaq (Torus L)) :
    (p.links 0).1 3 = p.1 3 ∧ (p.links 0).tgt 3 = p.1 3 ∧ (p.links 1).1 3 = p.1 3 ∧
    (p.links 1).tgt 3 = bt p ∧ (p.links 2).1 3 = bt p ∧ (p.links 2).tgt 3 = bt p ∧
    (p.links 3).1 3 = p.1 3 ∧ (p.links 3).tgt 3 = bt p := by
  have hi := plaq_i_ne p
  have hi' : (3 : Dir) ≠ p.2.1.1 := Ne.symm hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Plaq.links, bt, tgt_apply, Lib.Misc.unit_apply_LinkRP, hi', eq_comm (a := (3 : Dir))]

theorem allP_iff (p : Plaq (Torus L)) :
    (∀ k, p.links k ∈ YMFlow.LinkRP.PlusLinks L h) ↔ (p.1 3).val < h ∧ (bt p).val < h := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := links_times p
  constructor
  · intro H
    have a0 := H 0
    have a2 := H 2
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, t0, t4] at a0 a2
    exact ⟨a0.1, a2.1⟩
  · rintro ⟨ha, hb⟩ k
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t0, t1, t2, t3, t4, t5, t6, t7] <;>
      exact ⟨by assumption, by assumption⟩

theorem allM_iff (p : Plaq (Torus L)) :
    (∀ k, p.links k ∈ MinusLinks L h) ↔ h ≤ (p.1 3).val ∧ h ≤ (bt p).val := by
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := links_times p
  constructor
  · intro H
    have a0 := H 0
    have a2 := H 2
    simp only [MinusLinks, Set.mem_setOf_eq, t0, t4] at a0 a2
    exact ⟨a0.1, a2.1⟩
  · rintro ⟨ha, hb⟩ k
    simp only [MinusLinks, Set.mem_setOf_eq]
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t0, t1, t2, t3, t4, t5, t6, t7] <;>
      exact ⟨by assumption, by assumption⟩

end YMFlow.M1.LinkRP
