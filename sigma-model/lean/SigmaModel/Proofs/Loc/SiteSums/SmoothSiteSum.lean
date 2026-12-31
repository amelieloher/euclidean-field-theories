module

public import SigmaModel.Statements.Loc.Density
import SigmaModel.Proofs.Loc.SiteSums.Geometry

/-! # LocSmoothSiteSum (L2886–L2889, L3065–L3069)

A support containing the changed site restricts its anchor to a quotient ball.
-/

public section

namespace SigmaModel

open LocSiteSums

private theorem zero_jet {G : Type} [AddCommGroup G] {n : ℕ} (T : Periods G)
    (r : ℕ) (u : ℝ) (o : G) (Y : Finset (EdgeOf G)) :
    T.JetLe r u o Y (0 : Config G n → ℝ) 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro m _ q _ A _
  simp only [Pi.zero_apply, iteratedFDeriv_fun_zero, zero_apply, norm_zero]
  exact le_rfl

open Classical in
private theorem smooth_anchor_budget {G : Type} [AddCommGroup G] [Fintype G] {n r M : ℕ}
    (T : Periods G) {u δ : ℝ} (F : TermFamily ℝ n G) (hF : F.IsRegular T r M u 64 δ) :
    ∃ a : G → Finset G → Finset (EdgeOf G) → ℝ,
      (∀ o P Y, T.JetLe r u o Y (F o P Y) (a o P Y)) ∧
      (∀ o P Y, F o P Y = 0 → a o P Y = 0) ∧
      ∀ o x h, (∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
        if x ∈ P ∧ T.load M P = h then a o P Y else 0) ≤
        Real.exp (-64 * (h : ℝ)) * δ := by
  classical
  obtain ⟨N, hN, hbudget⟩ := hF.bound
  let a := fun o P Y => if F o P Y = 0 then 0 else N o P Y
  refine ⟨a, ?_, fun o P Y hz => by simp [a, hz], ?_⟩
  · intro o P Y
    by_cases hz : F o P Y = 0
    · simpa [a, hz] using (zero_jet (n := n) T r u o Y)
    · simpa [a, hz] using hN o P Y
  · intro o x h
    let ok : Finset G × Finset (EdgeOf G) → Prop := fun p =>
      (x ∈ p.1 ∧ T.load M p.1 = h) ∧ F o p.1 p.2 ≠ 0
    let S := Finset.univ.filter ok
    have hs : Real.exp (64 * (h : ℝ)) * (∑ p ∈ S, N o p.1 p.2) ≤ δ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) (hbudget o S)
      have hp' := (Finset.mem_filter.mp hp).2
      rw [hp'.1.2]
    have he : (∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
        if x ∈ P ∧ T.load M P = h then a o P Y else 0) = ∑ p ∈ S, N o p.1 p.2 := by
      rw [show S = (Finset.univ ×ˢ Finset.univ).filter ok by simp [S],
        Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Y _ => ?_
      by_cases hp : x ∈ P ∧ T.load M P = h <;> by_cases hz : F o P Y = 0 <;>
        simp [hp, hz, a]
    rw [he, show -64 * (h : ℝ) = -(64 * h) by ring, Real.exp_neg, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hs)

theorem LocSmoothSiteSum.proof : LocSmoothSiteSum.Stmt := by
  classical
  refine ⟨49, by norm_num, ?_⟩
  intro G _ _ T n r M u δ F hF
  obtain ⟨a, hjet, hzero, hbudget⟩ := smooth_anchor_budget T F hF
  refine ⟨a, hjet, ?_⟩
  intro x h hh
  let B := Finset.univ.filter fun o => T.graphDist x o ≤ 3 * (M * h)
  let price := Real.exp (-64 * (h : ℝ)) * δ
  have hδ : 0 ≤ δ := by
    obtain ⟨N, _, hN⟩ := hF.bound
    simpa using hN x ∅
  have hcard : (B.card : ℝ) ≤ 49 * (M : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
    have hb : B.card ≤ (2 * (3 * (M * h)) + 1) ^ 2 := graphBall_card T x _
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast hF.scale_pos
    have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have hMh := one_le_mul_of_one_le_of_one_le hM hh'
    calc
      (B.card : ℝ) ≤ (2 * (3 * ((M : ℝ) * h)) + 1) ^ 2 := by exact_mod_cast hb
      _ ≤ (7 * ((M : ℝ) * h)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hout : ∀ o ∉ B, (∑ P : Finset G, ∑ Y : Finset (EdgeOf G),
      if x ∈ P ∧ T.load M P = h then a o P Y else 0) = 0 := by
    intro o ho
    refine Finset.sum_eq_zero fun P _ => Finset.sum_eq_zero fun Y _ => ?_
    split_ifs with hp
    swap
    · rfl
    by_cases hz : F o P Y = 0
    · exact hzero o P Y hz
    · obtain ⟨hoY, hYP, _⟩ := hF.supp o P Y hz
      exact (ho (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, graphDist_le_of_load T hh hp.2 hp.1 (hYP hoY)⟩)).elim
  rw [← Finset.sum_subset (Finset.subset_univ B) (fun o _ ho => hout o ho)]
  calc
    _ ≤ B.card • price := Finset.sum_le_card_nsmul _ _ _ fun o _ => hbudget o x h
    _ = (B.card : ℝ) * price := nsmul_eq_mul _ _
    _ ≤ 49 * (M : ℝ) ^ 2 * (h : ℝ) ^ 2 * price := by
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.exp_pos _).le hδ)
    _ = _ := by ring

end SigmaModel
