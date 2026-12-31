module

public import Phi44.Defs.S9.TunedFlow
public import Phi44.Defs.S12.Setup
public import Phi44.Statements.S8b.TunedMass

/-!
# Coordinates and coupling comparisons at the terminal stop

The interval coordinates supplied by tuning agree at the tuned
mass with the coordinates of the tuned torus. The bounds on the
couplings in Step 1 and Step 7 follow from the same tuning estimates.
-/

open Filter MeasureTheory Finset Real
open scoped Topology

namespace Phi44.Proofs

/-- Identify the reference parameter and coupling at the tuned mass
using uniqueness of the same coordinates on the tuning interval. -/
public theorem metric_tuned_coordinates (D : TunedSetup) {g : ℝ} (T : TunedFlow D g)
    (M : ℕ) (hM : 1 ≤ M) (s : Stop D.b D.θ M) (hN : s.n = M) (hθ : s.θ' = D.θ)
    {α β : ℝ} (hα : α < T.lam M) (hβ : T.lam M < β)
    (hUnique : UniqueFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β))
    (ν rem gm : ℕ → ℝ → ℝ)
    (hCoords : IsFlowCoords D.b D.Q M D.θ g s.sched s.n (Set.Ioo α β) ν rem gm) :
    ∀ j ≤ M, ν j (T.lam M) = T.nu M j ∧ gm j (T.lam M) = T.coup M j := by
  intro j hj
  obtain ⟨rem', hT⟩ := T.isFlowCoords M hM
  have hjs : j ≤ s.n := by rw [hN]; exact hj
  have hTc := hT j hj (T.lam M) (Set.mem_singleton (T.lam M))
  have ht : s.sched j = schedAt D.b M D.θ j := by rw [Stop.sched_eq, hN, hθ]
  rw [← ht] at hTc
  have hh : (ν j (T.lam M), rem j (T.lam M), gm j (T.lam M)) =
      (T.nu M j, rem' j (T.lam M), T.coup M j) :=
    (hUnique j hjs (T.lam M) ⟨hα, hβ⟩).unique (hCoords j hjs (T.lam M) ⟨hα, hβ⟩) hTc
  exact ⟨congrArg Prod.fst hh, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hh⟩

/-- A later coupling is bounded by a fixed multiple of any earlier
coupling, including the bare coupling at the spin level. -/
public theorem metric_tuned_coupling_comparison {g c C : ℝ} (hg : 0 < g) (hc : 0 < c) (hC : 0 < C)
    (M : ℕ) (gm : ℕ → ℝ)
    (h : ∀ j ≤ M, c / (g⁻¹ + (j : ℝ)) ≤ gm j ∧ gm j ≤ C / (g⁻¹ + (j : ℝ)))
    (e m : ℕ) (hem : e ≤ m + 1) (hm : m ≤ M) :
    0 < extCoupling g gm e ∧ gm m ≤ max C (C / c) * extCoupling g gm e := by
  let B := max C (C / c)
  have hpos (j : ℕ) : 0 < g⁻¹ + (j : ℝ) :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hg) (Nat.cast_nonneg _)
  cases e with
  | zero =>
    refine ⟨hg, ?_⟩
    change gm m ≤ B * g
    calc
      _ ≤ C / (g⁻¹ + (m : ℝ)) := (h m hm).2
      _ ≤ C / g⁻¹ := div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg)
        (le_add_of_nonneg_right (Nat.cast_nonneg _))
      _ = C * g := by rw [div_inv_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le
  | succ i =>
    have him : i ≤ m := by omega
    have hiM : i ≤ M := him.trans hm
    have hgi := (div_pos hc (hpos i)).trans_le (h i hiM).1
    refine ⟨hgi, ?_⟩
    change gm m ≤ B * gm i
    calc
      _ ≤ C / (g⁻¹ + (m : ℝ)) := (h m hm).2
      _ ≤ C / (g⁻¹ + (i : ℝ)) := div_le_div_of_nonneg_left hC.le (hpos i)
        (add_le_add_right (Nat.cast_le.mpr him) _)
      _ = (C / c) * (c / (g⁻¹ + (i : ℝ))) := by
        field_simp [hc.ne', (hpos i).ne']
      _ ≤ _ := mul_le_mul (le_max_right _ _) (h i hiM).1
        (div_nonneg hc.le (hpos i).le) ((div_pos hC hc).le.trans (le_max_right _ _))

end Phi44.Proofs
