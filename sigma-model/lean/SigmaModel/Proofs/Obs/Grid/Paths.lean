module

public import SigmaModel.Defs.Obs.Grid
import SigmaModel.Proofs.Obs.Grid.Geometry
import SigmaModel.Proofs.Obs.Grid.Inclined
import SigmaModel.Proofs.Obs.Grid.OrdinaryWeight

/-!
# Block paths for GridInstances (L6652–L6665)

Ordinary and inclined blocks admit a step towards zero at each nonzero site.
Reversing and concatenating paths to zero gives paths between arbitrary sites.
-/

public section

open scoped Matrix

namespace SigmaModel

namespace GridInstances

private theorem ordinary_descent (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice)
    (hx : x ∈ (ordinaryGrid φ L).block) (hn : x ≠ 0) :
    ∃ y ∈ (ordinaryGrid φ L).block, stepNorm (x - y) = 1 ∧ stepNorm y < stepNorm x := by
  have hx' := (ObsGrid.ordinary_mem_block φ hL x).mp hx
  have h₀ := hx' 0
  have h₁ := hx' 1
  by_cases hp : 0 < x 0
  · let y : Lattice := ![x 0 - 1, x 1]
    refine ⟨y, (ObsGrid.ordinary_mem_block φ hL y).mpr ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change 0 ≤ x 0 - 1 ∧ x 0 - 1 < L
        omega
      · exact h₁
    · change (x 0 - (x 0 - 1)).natAbs + (x 1 - x 1).natAbs = 1
      have he : x 0 - (x 0 - 1) = 1 := by omega
      simp [he]
    · change (x 0 - 1).natAbs + (x 1).natAbs < (x 0).natAbs + (x 1).natAbs
      omega
  · have hz : x 0 = 0 := by omega
    have hp' : 0 < x 1 := by
      by_contra! hl
      apply hn
      funext i
      fin_cases i
      · exact hz
      · change x 1 = 0
        omega
    let y : Lattice := ![x 0, x 1 - 1]
    refine ⟨y, (ObsGrid.ordinary_mem_block φ hL y).mpr ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact h₀
      · change 0 ≤ x 1 - 1 ∧ x 1 - 1 < L
        omega
    · change (x 0 - x 0).natAbs + (x 1 - (x 1 - 1)).natAbs = 1
      have he : x 1 - (x 1 - 1) = 1 := by omega
      simp [he]
    · change (x 0).natAbs + (x 1 - 1).natAbs < (x 0).natAbs + (x 1).natAbs
      omega

private theorem norm_sub_comm (x y : Lattice) : stepNorm (x - y) = stepNorm (y - x) := by
  have h : ∀ a b : ℤ, (a - b).natAbs = (b - a).natAbs := fun a b => by omega
  simp only [stepNorm, Pi.sub_apply, h (x 0) (y 0), h (x 1) (y 1)]

private theorem pathToZero {g : StepGrid}
    (descend : ∀ x ∈ g.block, x ≠ 0 →
      ∃ y ∈ g.block, stepNorm (x - y) = 1 ∧ stepNorm y < stepNorm x)
    (x : Lattice) (hx : x ∈ g.block) :
    ∃ k : ℕ, ∃ v : ℕ → Lattice, k ≤ stepNorm x ∧ v 0 = x ∧ v k = 0 ∧
      (∀ j ≤ k, v j ∈ g.block) ∧ ∀ j < k, stepNorm (v (j + 1) - v j) = 1 := by
  induction hn : stepNorm x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hz : x = 0
    · subst x
      exact ⟨0, fun _ => 0, Nat.zero_le _, rfl, rfl, fun _ _ => hx, by simp⟩
    · obtain ⟨y, hy, hxy, hlt⟩ := descend x hx hz
      obtain ⟨k, w, hkw, hstart, hend, hmem, hstep⟩ :=
        ih (stepNorm y) (hlt.trans_eq hn) y hy rfl
      let v := fun j : ℕ => if j = 0 then x else w (j - 1)
      refine ⟨k + 1, v, by omega, by simp [v], by simp [v, hend], ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simpa [v] using hx
        | succ j => simpa [v] using hmem j (by omega)
      · intro j hj
        cases j with
        | zero => simpa [v, hstart, norm_sub_comm y x] using hxy
        | succ j => simpa [v] using hstep j (by omega)

private theorem norm_le {g : StepGrid} (hg : g.IsLawful) (x : Lattice) (hx : x ∈ g.block) :
    stepNorm x ≤ 4 * g.side := by
  have h (i : Fin 2) : (x i).natAbs ≤ 2 * g.side := by
    have h' := ObsGrid.site_coord_abs_le hg hx i
    rw [Int.abs_eq_natAbs] at h'
    exact_mod_cast h'
  have h₀ := h 0
  have h₁ := h 1
  unfold stepNorm
  omega

private theorem connect {g : StepGrid} (hg : g.IsLawful)
    (descend : ∀ x ∈ g.block, x ≠ 0 →
      ∃ y ∈ g.block, stepNorm (x - y) = 1 ∧ stepNorm y < stepNorm x)
    (x : Lattice) (hx : x ∈ g.block) (y : Lattice) (hy : y ∈ g.block) :
    ∃ (k : ℕ) (v : ℕ → Lattice), (k : ℝ) ≤ 8 * g.side ∧ v 0 = x ∧ v k = y ∧
      (∀ j ≤ k, v j ∈ g.block) ∧ ∀ j < k, stepNorm (v (j + 1) - v j) = 1 := by
  obtain ⟨a, p, ha, hp₀, hp₁, hpm, hps⟩ := pathToZero descend x hx
  obtain ⟨b, q, hb, hq₀, hq₁, hqm, hqs⟩ := pathToZero descend y hy
  let v := fun j => if j ≤ a then p j else q (b - (j - a))
  have hlen : a + b ≤ 8 * g.side := by
    have := norm_le hg x hx
    have := norm_le hg y hy
    omega
  refine ⟨a + b, v, by exact_mod_cast hlen, by simp [v, hp₀], ?_, ?_, ?_⟩
  · by_cases hz : b = 0
    · subst b
      simpa [v, hp₁] using hq₁.symm.trans hq₀
    · dsimp only [v]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.sub_self, hq₀]
  · intro j hj
    by_cases he : j ≤ a
    · dsimp only [v]
      rw [ite_eq_left he]
      exact hpm j he
    · dsimp only [v]
      rw [ite_eq_right he]
      exact hqm _ (Nat.sub_le _ _)
  · intro j hj
    rcases lt_trichotomy j a with h | rfl | h
    · dsimp only [v]
      rw [ite_eq_left (by omega), ite_eq_left h.le]
      exact hps j h
    · dsimp only [v]
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, hp₁, hq₁.symm]
      have he : b - (j + 1 - j) + 1 = b := by omega
      rw [norm_sub_comm]
      simpa only [he] using hqs (b - (j + 1 - j)) (by omega)
    · dsimp only [v]
      rw [ite_eq_right (by omega), ite_eq_right (not_le.mpr h), norm_sub_comm]
      have he : b - (j + 1 - a) + 1 = b - (j - a) := by omega
      simpa only [he] using hqs (b - (j + 1 - a)) (by omega)

theorem ordinary_paths (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) :
    ∀ x ∈ (ordinaryGrid φ L).block, ∀ y ∈ (ordinaryGrid φ L).block,
      ∃ (k : ℕ) (v : ℕ → Lattice), (k : ℝ) ≤ 8 * (ordinaryGrid φ L).side ∧
        v 0 = x ∧ v k = y ∧ (∀ j ≤ k, v j ∈ (ordinaryGrid φ L).block) ∧
        ∀ j < k, stepNorm (v (j + 1) - v j) = 1 :=
  connect (ordinaryGrid_isLawful φ hL) (ordinary_descent φ hL)

theorem inclined_paths (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (he : Even L) :
    ∀ x ∈ (inclinedGrid φ L).block, ∀ y ∈ (inclinedGrid φ L).block,
      ∃ (k : ℕ) (v : ℕ → Lattice), (k : ℝ) ≤ 8 * (inclinedGrid φ L).side ∧
        v 0 = x ∧ v k = y ∧ (∀ j ≤ k, v j ∈ (inclinedGrid φ L).block) ∧
        ∀ j < k, stepNorm (v (j + 1) - v j) = 1 :=
  let hg := Inclined.lawful φ hL he
  connect hg fun x hx hn => by
    obtain ⟨y, hy, hs, hd⟩ := Inclined.descent φ hL x ((ObsGrid.mem_block_iff_index hg x).mp hx) hn
    exact ⟨y, (ObsGrid.mem_block_iff_index hg y).mpr hy, hs, hd⟩

end GridInstances

end SigmaModel

