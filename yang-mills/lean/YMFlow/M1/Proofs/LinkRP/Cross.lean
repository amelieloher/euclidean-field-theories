module

public import YMFlow.M1.Proofs.LinkRP.Plaq
import YMFlow.Lib.Misc.Misc02
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc09

/-!
# LinkRP: the crossing plaquettes of the gauge fixed field
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow

variable {N : ℕ} {L : ℕ+} {h : ℕ}

open Classical in
/-- The field with the value one at the crossing links. -/
noncomputable def Theta (h : ℕ) (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if e ∈ YMFlow.LinkRP.PlusLinks L h ∨ e ∈ MinusLinks L h then U e else 1

theorem Theta_of_P {U : Field (Torus L) (SU N)} {e : Link (Torus L)}
    (he : e ∈ YMFlow.LinkRP.PlusLinks L h) : Theta h U e = U e := by
  classical
  simp [Theta, he]

theorem Theta_of_M {U : Field (Torus L) (SU N)} {e : Link (Torus L)} (he : e ∈ MinusLinks L h) :
    Theta h U e = U e := by
  classical
  simp [Theta, he]

theorem Theta_cross {U : Field (Torus L) (SU N)} {e : Link (Torus L)}
    (hP : e ∉ YMFlow.LinkRP.PlusLinks L h) (hM : e ∉ MinusLinks L h) : Theta h U e = 1 := by
  classical
  simp [Theta, hP, hM]

theorem PQ_classify {p : Plaq (Torus L)} (hL : (L : ℕ) = 2 * h) (hp : p ∈ PQ L h) :
    p.2.1.2 = 3 ∧ ((p.1 3).val + 1 = h ∨ (p.1 3).val + 1 = 2 * h) := by
  classical
  simp only [PQ, Finset.mem_filter, Finset.mem_univ, true_and, allP_iff, allM_iff] at hp
  have hL1 : 1 < (L : ℕ) := by
    have := (p.1 3).val_lt
    omega
  by_cases hj : p.2.1.2 = 3
  · refine ⟨hj, ?_⟩
    have hb : bt p = p.1 3 + 1 := by simp [bt, hj]
    have := val_succ (p.1 3) hL1
    rw [← hb] at this
    have h3 := (p.1 3).val_lt
    split_ifs at this <;> omega
  · exfalso
    have hb : bt p = p.1 3 := by simp [bt, hj]
    rw [hb] at hp
    omega

theorem two_succ_zero (hL : (L : ℕ) = 2 * h) {z : ZMod (L : ℕ)}
    (hz : z.val + 1 = h ∨ z.val + 1 = 2 * h) : 2 * (z + 1) = 0 := by
  have e : 2 * (z + 1) = ((2 * (z.val + 1) : ℕ) : ZMod (L : ℕ)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.natCast_eq_zero_iff]
  rcases hz with hz | hz <;> rw [hz]
  · exact ⟨1, by rw [hL]; ring⟩
  · exact ⟨2, by rw [hL]; ring⟩

/-- The link of `Λ_+` of the crossing plaquette (the spatial link in the time slice `h-1` or `0`). -/
def aq (h : ℕ) (p : Plaq (Torus L)) : Link (Torus L) :=
  if (p.1 3).val + 1 = h then p.links 0 else p.links 2

theorem rho_cross (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) {p : Plaq (Torus L)} (hp : p ∈ PQ L h)
    (U : Field (Torus L) (SU N)) :
    rho (hol (Theta h U) p) = rho (U (aq h p) * ((YMFlow.LinkRP.reflT L).pull U (aq h p))⁻¹) := by
  obtain ⟨hj, hz⟩ := PQ_classify hL hp
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := links_times p
  have hi := plaq_i_ne p
  have hL1 : 1 < (L : ℕ) := by omega
  have hb : bt p = p.1 3 + 1 := by simp [bt, hj]
  have hbv := val_succ (p.1 3) hL1
  have hlt := (p.1 3).val_lt
  have two := two_succ_zero hL hz
  have hR : Rpt p.1 = p.1 + unit 3 := by
    funext k
    by_cases hk : k = 3
    · subst hk
      simp only [Rpt_apply_three, Pi.add_apply, Lib.Misc.unit_apply_LinkRP, if_true]
      linear_combination (-1 : ZMod (L : ℕ)) * two
    · simp [Rpt_apply_ne _ hk, Lib.Misc.unit_apply_LinkRP, hk]
  have hR' : Rpt p.1 - unit 3 = p.1 := by rw [hR]; simp
  have n1 : Theta h U (p.links 1) = 1 := by
    refine Theta_cross ?_ ?_ <;>
      simp only [YMFlow.LinkRP.PlusLinks, MinusLinks, Set.mem_setOf_eq, t2, t3, hb, not_and, not_le,
        hbv] <;> intro <;> split_ifs <;> omega
  have n3 : Theta h U (p.links 3) = 1 := by
    refine Theta_cross ?_ ?_ <;>
      simp only [YMFlow.LinkRP.PlusLinks, MinusLinks, Set.mem_setOf_eq, t6, t7, hb, not_and, not_le,
        hbv] <;> intro <;> split_ifs <;> omega
  have hs0 : sig (p.links 0) = p.links 2 := by
    simp [sig, Plaq.links, hi, hj, hR]
  have hs2 : sig (p.links 2) = p.links 0 := by
    simp [sig, Plaq.links, hi, hj, Rpt_add_unit_three, hR']
  have hrel : hol (Theta h U) p = Theta h U (p.links 0) * (Theta h U (p.links 2))⁻¹ := by
    rw [Lib.Misc.hol_eq, n1, n3]; simp
  have d0 : (p.links 0).2 ≠ 3 := hi
  have d2 : (p.links 2).2 ≠ 3 := hi
  rw [hrel, aq]
  rcases hz with hz | hz
  · have e0 : p.links 0 ∈ YMFlow.LinkRP.PlusLinks L h := by
      simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, t0, t1]; omega
    have e2 : p.links 2 ∈ MinusLinks L h := by
      simp only [MinusLinks, Set.mem_setOf_eq, t4, t5, hb]
      split_ifs at hbv <;> omega
    rw [if_pos hz, Theta_of_P e0, Theta_of_M e2, pull_refl, if_neg d0, hs0]
  · have e0 : p.links 0 ∈ MinusLinks L h := by
      simp only [MinusLinks, Set.mem_setOf_eq, t0, t1]; omega
    have e2 : p.links 2 ∈ YMFlow.LinkRP.PlusLinks L h := by
      simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq, t4, t5, hb]
      split_ifs at hbv <;> omega
    have hne : ¬ (p.1 3).val + 1 = h := by omega
    rw [if_neg hne, Theta_of_M e0, Theta_of_P e2, pull_refl, if_neg d2, hs2, ← Lib.Misc.rho_inv]
    simp

end YMFlow.M1.LinkRP
