module

public import YMFlow.M1.Proofs.LinkRP.Skew
public import YMFlow.M1.Proofs.LinkRP.Action
public import YMFlow.M1.Statements.Facts
import YMFlow.Lib.Misc.Misc04

/-!
# LinkRP: gauge fixing (note:2009)

`g_U` is built from the crossing links; `g_U U = Θ(Ξ U)`, and `Ξ` preserves the Haar product.
-/

@[expose] public section

namespace YMFlow.M1.LinkRP

open YMFlow MeasureTheory

variable {N : ℕ} {L : ℕ+} {h : ℕ}

/-- The crossing links: neither in `Λ_+` nor in `Λ_-`. -/
def Cs (L : ℕ+) (h : ℕ) : Set (Link (Torus L)) :=
  {e | e ∉ YMFlow.LinkRP.PlusLinks L h ∧ e ∉ MinusLinks L h}

theorem disjoint_PM (L : ℕ+) (h : ℕ) :
    Disjoint (YMFlow.LinkRP.PlusLinks L h) (MinusLinks L h) := by
  rw [Set.disjoint_left]
  intro e he hm
  simp only [YMFlow.LinkRP.PlusLinks, MinusLinks, Set.mem_setOf_eq] at he hm
  omega

theorem tgt_val (e : Link (Torus L)) (he : e.2 = 3) (hL : 1 < (L : ℕ)) :
    (e.tgt 3).val = if (e.1 3).val + 1 = (L : ℕ) then 0 else (e.1 3).val + 1 := by
  rw [tgt3_of_three e he, val_succ _ hL]

theorem mem_Cs_iff (hL : (L : ℕ) = 2 * h) (hh : 1 ≤ h) (e : Link (Torus L)) :
    e ∈ Cs L h ↔ e.2 = 3 ∧ ((e.1 3).val + 1 = h ∨ (e.1 3).val + 1 = 2 * h) := by
  have hL1 : 1 < (L : ℕ) := by omega
  have h3 := (e.1 3).val_lt
  simp only [Cs, YMFlow.LinkRP.PlusLinks, MinusLinks, Set.mem_setOf_eq, not_and, not_le, not_lt]
  by_cases he : e.2 = 3
  · have := tgt_val e he hL1
    simp only [he, true_and]
    split_ifs at this <;> omega
  · rw [tgt3_of_ne e he]
    simp only [he, false_and, iff_false]
    omega

open Classical in
/-- The gauge transformation of note:2009, `g_U(x,2h-1) = U_{d_0(x)}⁻¹`, `g_U(x,h) = U_{d_1(x)}`. -/
noncomputable def gfix (h : ℕ) (U : Field (Torus L) (SU N)) (y : Pt (Torus L)) : SU N :=
  if (y 3).val = 2 * h - 1 then (U (y, 3))⁻¹ else
    if (y 3).val = h then U (y - unit 3, 3) else 1

theorem val_pred (z : ZMod (L : ℕ)) (hL : 1 < (L : ℕ)) (hz : z.val = h) (hh : 1 ≤ h) :
    (z - 1).val + 1 = h := by
  have := val_succ (z - 1) hL
  rw [sub_add_cancel, hz] at this
  split_ifs at this <;> omega

theorem gfix_dep (hL : (L : ℕ) = 2 * h) (hh : 2 ≤ h) {U U' : Field (Torus L) (SU N)}
    (hU : ∀ e ∈ Cs L h, U e = U' e) : gfix h U = gfix h U' := by
  classical
  funext y
  have hL1 : 1 < (L : ℕ) := by omega
  simp only [gfix]
  by_cases h1 : (y 3).val = 2 * h - 1
  · have : ((y, (3 : Dir)) : Link (Torus L)) ∈ Cs L h := by
      rw [mem_Cs_iff hL (by omega)]
      exact ⟨rfl, Or.inr (by simp only; omega)⟩
    simp only [h1, if_true, hU _ this]
  · by_cases h2 : (y 3).val = h
    · have : ((y - unit 3, (3 : Dir)) : Link (Torus L)) ∈ Cs L h := by
        rw [mem_Cs_iff hL (by omega)]
        refine ⟨rfl, Or.inl ?_⟩
        have := val_pred (y 3) hL1 h2 (by omega)
        simpa [Lib.Misc.unit_apply_LinkRP] using this
      have h3 : ¬ h = 2 * h - 1 := by omega
      simp only [h2, h3, if_false, if_true, hU _ this]
    · simp [h1, h2]

theorem gfix_one (hh : 1 ≤ h) (U : Field (Torus L) (SU N)) {y : Pt (Torus L)}
    (hy : (y 3).val < h) : gfix h U y = 1 := by
  classical
  have h1 : ¬ (y 3).val = 2 * h - 1 := by omega
  have h2 : ¬ (y 3).val = h := by omega
  simp [gfix, h1, h2]

open Classical in
/-- `Ξ U = g_U U` on `Λ_-`, `U` elsewhere. -/
noncomputable def Xi (h : ℕ) (U : Field (Torus L) (SU N)) : Field (Torus L) (SU N) :=
  fun e => if e ∈ MinusLinks L h then gaugeAct (gfix h U) U e else U e

theorem gauge_eq_Theta_Xi (hL : (L : ℕ) = 2 * h) (hh : 2 ≤ h) (U : Field (Torus L) (SU N)) :
    gaugeAct (gfix h U) U = Theta h (Xi h U) := by
  classical
  have hL1 : 1 < (L : ℕ) := by omega
  funext e
  by_cases hP : e ∈ YMFlow.LinkRP.PlusLinks L h
  · have hM : e ∉ MinusLinks L h := fun hM => Set.disjoint_left.mp (disjoint_PM L h) hP hM
    rw [Theta_of_P hP, Xi, if_neg hM]
    simp only [YMFlow.LinkRP.PlusLinks, Set.mem_setOf_eq] at hP
    simp [gaugeAct, gfix_one (by omega) U hP.1, gfix_one (by omega) U hP.2]
  · by_cases hM : e ∈ MinusLinks L h
    · rw [Theta_of_M hM, Xi, if_pos hM]
    · rw [Theta_cross hP hM]
      have hC : e ∈ Cs L h := ⟨hP, hM⟩
      rw [mem_Cs_iff hL (by omega)] at hC
      obtain ⟨he3, hv⟩ := hC
      have hte := tgt_val e he3 hL1
      have hee : ((e.1, (3 : Dir)) : Link (Torus L)) = e := Prod.ext rfl he3.symm
      have h3 := (e.1 3).val_lt
      simp only [gaugeAct]
      rcases hv with hv | hv
      · have e1 : gfix h U e.1 = 1 := gfix_one (by omega) U (by omega)
        have e2 : (e.tgt 3).val = h := by rw [hte]; split_ifs <;> omega
        have e3 : gfix h U e.tgt = U e := by
          have hn : ¬ h = 2 * h - 1 := by omega
          have : (e.tgt - unit 3, (3 : Dir)) = e := by
            refine Prod.ext ?_ he3.symm
            show e.tgt - unit 3 = e.1
            simp [Link.tgt, he3]
          simp [gfix, hn, e2, this]
        rw [e1, e3]; simp
      · have e1 : gfix h U e.1 = (U e)⁻¹ := by
          have : (e.1 3).val = 2 * h - 1 := by omega
          simp [gfix, this, hee]
        have e2 : gfix h U e.tgt = 1 := by
          have : (e.tgt 3).val = 0 := by rw [hte]; split_ifs <;> omega
          have h4 : ¬ (e.tgt 3).val = 2 * h - 1 := by omega
          have h5 : ¬ (e.tgt 3).val = h := by omega
          simp [gfix, h4, h5]
        rw [e1, e2]; simp

end YMFlow.M1.LinkRP
