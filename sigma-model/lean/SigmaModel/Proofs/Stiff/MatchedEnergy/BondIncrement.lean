module

public import SigmaModel.Statements.Stiff.MatchedEnergyParts
import SigmaModel.Proofs.Moves.InitialSelectors.Flow

/-!
# Sums over bonds on matched patches, P2:L1976–1980

Twice the sum over the bonds is the sum over the ordered pairs of neighbours. The match transports
the pairs which touch the changed set.
-/

public section

open SigmaModel.Compact

namespace SigmaModel

namespace BondIncrement

variable {n R R' : ℕ} [NeZero R] [NeZero R']

private theorem mem_near {A : Finset (Site R R)} {s : ℕ} (hs : 1 ≤ s) {x y : Site R R}
    (h : siteDist x y = 1) (hxy : x ∈ A ∨ y ∈ A) :
    x ∈ neighbourhood A s ∧ y ∈ neighbourhood A s := by
  have h0 : ∀ z : Site R R, siteDist z z = 0 := fun z => by simp [siteDist]
  have hc : siteDist y x = 1 := by rw [← h]; exact Bg.PathGeometry.dist_comm y x
  simp only [neighbourhood, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hxy with h' | h'
  · exact ⟨⟨x, h', by rw [h0]; omega⟩, ⟨x, h', by omega⟩⟩
  · exact ⟨⟨y, h', by omega⟩, ⟨y, h', by rw [h0]; omega⟩⟩

private theorem pair_sum (hR : 3 ≤ R) (f : ℝ → ℝ) (q₀ q₁ : Config (Site R R) n) :
    2*((∑ e, f (chord q₁ e)) - ∑ e, f (chord q₀ e)) =
      ∑ z : Site R R × Site R R, if siteDist z.1 z.2 = 1 then
        f ‖(q₁ z.1 : Amb n) - q₁ z.2‖ - f ‖(q₀ z.1 : Amb n) - q₀ z.2‖ else 0 := by
  have h := MovesInitialSelectors.sum_adjacent hR
    (fun x y => f ‖(q₁ x : Amb n) - q₁ y‖ - f ‖(q₀ x : Amb n) - q₀ y‖)
  refine Eq.trans ?_ (h.symm.trans (Fintype.sum_prod_type (fun z : Site R R × Site R R =>
    if siteDist z.1 z.2 = 1 then
      f ‖(q₁ z.1 : Amb n) - q₁ z.2‖ - f ‖(q₀ z.1 : Amb n) - q₀ z.2‖ else 0)).symm)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [norm_sub_rev (q₁ e.tip : Amb n), norm_sub_rev (q₀ e.tip : Amb n)]
  simp only [chord]
  ring

theorem proof : BondIncrement.Stmt := by
  classical
  intro n R R' _ _ hR hR' A A' s m hs f q₀ q₁ v₀ v₁ hq hv h₀ h₁
  have key : (2 : ℝ)*((∑ e, f (chord q₁ e)) - ∑ e, f (chord q₀ e)) =
      2*((∑ e, f (chord v₁ e)) - ∑ e, f (chord v₀ e)) := by
    rw [pair_sum hR, pair_sum hR']
    have hz : ∀ z : Site R R × Site R R, (if siteDist z.1 z.2 = 1 then
        f ‖(q₁ z.1 : Amb n) - q₁ z.2‖ - f ‖(q₀ z.1 : Amb n) - q₀ z.2‖ else 0) ≠ 0 →
        siteDist z.1 z.2 = 1 ∧ (z.1 ∈ A ∨ z.2 ∈ A) := by
      intro z hz
      by_contra hc
      apply hz
      split_ifs with h
      · have : z.1 ∉ A ∧ z.2 ∉ A := by tauto
        rw [hq _ this.1, hq _ this.2, sub_self]
      · rfl
    have hz' : ∀ z : Site R' R' × Site R' R', (if siteDist z.1 z.2 = 1 then
        f ‖(v₁ z.1 : Amb n) - v₁ z.2‖ - f ‖(v₀ z.1 : Amb n) - v₀ z.2‖ else 0) ≠ 0 →
        siteDist z.1 z.2 = 1 ∧ (z.1 ∈ A' ∨ z.2 ∈ A') := by
      intro z hz
      by_contra hc
      apply hz
      split_ifs with h
      · have : z.1 ∉ A' ∧ z.2 ∉ A' := by tauto
        rw [hv _ this.1, hv _ this.2, sub_self]
      · rfl
    refine Finset.sum_bij_ne_zero
      (fun z _ hne => ((m.equiv ⟨z.1, (mem_near hs (hz z hne).1 (hz z hne).2).1⟩).val,
        (m.equiv ⟨z.2, (mem_near hs (hz z hne).1 (hz z hne).2).2⟩).val))
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro z _ hne w _ hne' h
      have e1 := Subtype.ext_iff.1 (m.equiv.injective (Subtype.ext (congrArg Prod.fst h)))
      have e2 := Subtype.ext_iff.1 (m.equiv.injective (Subtype.ext (congrArg Prod.snd h)))
      exact Prod.ext e1 e2
    · intro w _ hne
      have hw := hz' w hne
      have hn := mem_near hs hw.1 hw.2
      let a := m.equiv.symm ⟨w.1, hn.1⟩
      let b := m.equiv.symm ⟨w.2, hn.2⟩
      have ha : m.equiv a = ⟨w.1, hn.1⟩ := Equiv.apply_symm_apply _ _
      have hb : m.equiv b = ⟨w.2, hn.2⟩ := Equiv.apply_symm_apply _ _
      have hab : siteDist a.val b.val = 1 := by rw [← m.adjacency, ha, hb]; exact hw.1
      have e : ((m.equiv a).val, (m.equiv b).val) = w := by rw [ha, hb]
      refine ⟨(a.val, b.val), Finset.mem_univ _, ?_, e⟩
      rw [ite_eq_left hw.1] at hne
      rw [ite_eq_left hab]
      have a1 : q₁ a.val = v₁ w.1 := by rw [h₁ a, ha]
      have a0 : q₀ a.val = v₀ w.1 := by rw [h₀ a, ha]
      have b1 : q₁ b.val = v₁ w.2 := by rw [h₁ b, hb]
      have b0 : q₀ b.val = v₀ w.2 := by rw [h₀ b, hb]
      simpa only [a1, a0, b1, b0] using hne
    · intro z _ hne
      have hw := hz z hne
      have hn := mem_near hs hw.1 hw.2
      have hd : siteDist (m.equiv ⟨z.1, hn.1⟩).val (m.equiv ⟨z.2, hn.2⟩).val = 1 := by
        rw [m.adjacency]; exact hw.1
      rw [ite_eq_left hw.1, ite_eq_left hd, ← h₁ ⟨z.1, hn.1⟩, ← h₀ ⟨z.1, hn.1⟩, ← h₁ ⟨z.2, hn.2⟩,
        ← h₀ ⟨z.2, hn.2⟩]
  linarith

end BondIncrement
end SigmaModel
