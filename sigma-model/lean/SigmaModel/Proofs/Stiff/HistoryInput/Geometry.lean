module

public import SigmaModel.Defs.Compact.Tests
public import SigmaModel.Proofs.Pred.Distance.PlaneGeometry
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Proofs.Compact.Margins.Grid

/-!
# Grid geometry for `CompactHistoryInput` (P2:L2440–2463)

Fine distances of order `L l` give block distances of order `l`, so a decay at
rate `c` in sites with `8 ≤ c L` is a decay at rate one in blocks.
-/

public section

namespace SigmaModel.CompactHistoryInput

open Compact

/-- A site within fine distance `L k` lies within block distance `k + 2`. -/
theorem index_dist_of_fine {g : Grid} (hg : g.Legal) {x y : g.X} {k : ℕ}
    (h : siteDist x y ≤ g.L * k) : siteDist (g.index x) (g.index y) ≤ k + 2 := by
  have hL : 0 < g.L := by have := hg.2.1; omega
  have h1 := Pred.Distance.finite_index_dist g hg x y
  have h2 : (siteDist x y : ℝ) ≤ g.L * k := by exact_mod_cast h
  have h3 : (siteDist (g.index x) (g.index y) : ℝ) - 2 ≤ k :=
    le_of_mul_le_mul_left (h1.trans h2) (by exact_mod_cast hL)
  have h4 : (siteDist (g.index x) (g.index y) : ℝ) ≤ (k + 2 : ℕ) := by push_cast; linarith
  exact_mod_cast h4

/-- A fine exponential decay is a block decay at rate one. -/
theorem exp_diameter_le {g : Grid} (hg : g.Legal) {c : ℝ} (h8 : 8 ≤ g.L * c)
    {m : ℕ} (x : Fin m → g.X) :
    Real.exp (-c * diameter x) ≤
      Real.exp 2 * Real.exp (-(diameter (g.index ∘ x) : ℝ)) := by
  have hL : (0 : ℝ) < g.L := by
    have : 0 < g.L := by have := hg.2.1; omega
    exact_mod_cast this
  have key : (g.L : ℝ) * ((diameter (g.index ∘ x) : ℝ) - 2) ≤ diameter x := by
    have h : diameter (g.index ∘ x) ≤ ⌊(diameter x : ℝ) / g.L + 2⌋₊ := by
      refine ciSup_le' fun j => ciSup_le' fun k => Nat.le_floor ?_
      have h1 := Pred.Distance.finite_index_dist g hg (x j) (x k)
      have h2 : siteDist (x j) (x k) ≤ diameter x := by
        have a := le_ciSup (Set.finite_range fun k => siteDist (x j) (x k)).bddAbove k
        have b := le_ciSup (Set.finite_range fun j => ⨆ k, siteDist (x j) (x k)).bddAbove j
        exact a.trans b
      have h3 : (siteDist (x j) (x k) : ℝ) ≤ diameter x := by exact_mod_cast h2
      have h4 : (siteDist (g.index (x j)) (g.index (x k)) : ℝ) - 2 ≤ diameter x / g.L := by
        rw [le_div_iff₀ hL, mul_comm]
        exact h1.trans h3
      simp only [Function.comp_apply]
      linarith
    have h' : (diameter (g.index ∘ x) : ℝ) ≤ diameter x / g.L + 2 :=
      (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr h') hL.le
    rwa [mul_div_cancel₀ _ hL.ne'] at this
  rw [← Real.exp_add, Real.exp_le_exp]
  have h0 : (0 : ℝ) ≤ diameter x := by positivity
  have h1 : (0 : ℝ) ≤ diameter (g.index ∘ x) := by positivity
  have h9 : 8 * (diameter x : ℝ) ≤ g.L * c * diameter x := mul_le_mul_of_nonneg_right h8 h0
  have h10 : (g.L : ℝ) * ((diameter (g.index ∘ x) : ℝ) - 2) ≤ g.L * (c * diameter x) := by
    nlinarith
  have h11 := le_of_mul_le_mul_left h10 hL
  linarith

theorem mem_ball_of_siteDist {R : ℕ} [NeZero R] {x y : Site R R} {r : ℕ}
    (h : siteDist x y ≤ r) : y ∈ ball x r := by
  rw [CompactPass.mem_ball_iff]
  unfold siteMaxDist
  unfold siteDist at h
  omega

theorem siteDist_tip {R : ℕ} (e : Bond R) : siteDist e.1 e.tip ≤ 1 :=
  Bg.PathGeometry.dist_step_le e

theorem siteDist_comm {R : ℕ} (x y : Site R R) : siteDist x y = siteDist y x :=
  Bg.PathGeometry.dist_comm x y

/-- At most four bonds end at a site. -/
theorem card_incident {R : ℕ} [NeZero R] (x : Site R R) :
    (Finset.univ.filter fun e : Bond R => x = e.1 ∨ x = e.tip).card ≤ 4 := by
  classical
  have h : (Finset.univ.filter fun e : Bond R => x = e.1 ∨ x = e.tip) ⊆
      (Finset.univ.image fun μ : Fin 2 => ((x, μ) : Bond R)) ∪
        (Finset.univ.image fun μ : Fin 2 => ((x - step R R μ, μ) : Bond R)) := by
    intro e he
    rcases (Finset.mem_filter.mp he).2 with h | h
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, ?_⟩)
      exact Prod.ext (by rw [h]; exact add_sub_cancel_right _ _) rfl
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  exact Nat.add_le_add (Finset.card_image_le.trans (le_of_eq (Finset.card_fin 2)))
    (Finset.card_image_le.trans (le_of_eq (Finset.card_fin 2)))

/-- The children of a set of blocks. -/
theorem card_children {g : Grid} (hg : g.Legal) (A : Finset g.Y) :
    (Finset.univ.filter fun x => g.index x ∈ A).card ≤ (g.L + 1) ^ 2 * A.card := by
  classical
  have h : (Finset.univ.filter fun x => g.index x ∈ A) ⊆ A.biUnion g.block := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨g.index x, (Finset.mem_filter.mp hx).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine (Finset.card_le_card h).trans ?_
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => CompactMargins.block_card g hg Y

end SigmaModel.CompactHistoryInput
