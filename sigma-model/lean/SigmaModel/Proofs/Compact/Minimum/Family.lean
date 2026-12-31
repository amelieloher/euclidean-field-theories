module

public import SigmaModel.Proofs.Compact.Minimum.Parameter

/-!
# Simultaneous choice of scalar roots and minimum spin fields,
P2:L1051–1053.
-/

public section

open scoped ENat

namespace SigmaModel.CompactMinimumTools

open Compact

noncomputable section

variable {n : ℕ} {g : Grid} {φ : ℝ → ℝ} {b τ r E : ℝ} {I : Incoming g n}

/-- The uniquely characterized minima, with a choice of the scalar critical
coordinates already supplied by the existence theorem. -/
structure FamilyData (g : Grid) (φ : ℝ → ℝ) (b τ : ℝ) (I : Incoming g n) (r E : ℝ) where
  core : ∀ V ∈ chart (8 * τ), MinimumCore g φ b τ I V r E

theorem familyData_exists {M c : ℝ} (h : MinimumGridData g φ b τ I r E M c) :
    Nonempty (FamilyData g φ b τ I r E) :=
  ⟨⟨fun V hV => Classical.choice (h.core V hV)⟩⟩

@[expose] def FamilyData.Sstar (F : FamilyData g φ b τ I r E) (V : Config g.Y n) :
    Config g.X n := by
  classical
  exact if h : V ∈ chart (8 * τ) then (F.core V h).S else fun _ => V 0

@[expose] def FamilyData.root (F : FamilyData g φ b τ I r E) (p : CoarseArray g n) :
    FineArray g n := by
  classical
  exact if hp : p ∈ parameterDomain g τ then
    (F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)).z else 0

theorem FamilyData.Sstar_eq (F : FamilyData g φ b τ I r E) (V : Config g.Y n)
    (hV : V ∈ chart (8 * τ)) : F.Sstar V = (F.core V hV).S := by
  classical
  simp [FamilyData.Sstar, hV]

theorem FamilyData.root_eq (F : FamilyData g φ b τ I r E) (p : CoarseArray g n)
    (hp : p ∈ parameterDomain g τ) :
    F.root p = (F.core (parameterSpin g τ p hp) (parameterSpin_mem g τ p hp)).z := by
  classical
  simp [FamilyData.root, hp]

theorem FamilyData.minimum (F : FamilyData g φ b τ I r E) :
    g.MinimumFamily φ b τ I F.Sstar := by
  intro V hV
  rw [F.Sstar_eq V hV]
  exact (F.core V hV).minimum

theorem FamilyData.unique (F : FamilyData g φ b τ I r E) (V : Config g.Y n)
    (hV : V ∈ chart (8 * τ)) (S : Config g.X n)
    (hS : g.IsMinimum φ b τ I.K I.U V S) : S = F.Sstar V := by
  rw [F.Sstar_eq V hV]
  exact (F.core V hV).unique_minimum S hS

theorem FamilyData.close (F : FamilyData g φ b τ I r E) (hτ : τ < 1)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (x : g.X) :
    ‖(F.Sstar V x : Amb n) - g.T φ I.K V x‖ ≤ 2 * n * E := by
  let C := F.core V hV
  rw [F.Sstar_eq V hV, ← C.pole_eq x, C.graph_eq x]
  apply (graph_close (C.T x) (tangentArray C.T C.z x)
    ((C.tangent_bound x).trans (by linarith))).trans
  have h := (tangentArray_norm_le C.T C.z x).trans
    (mul_le_mul_of_nonneg_left C.root_bound (by positivity))
  linarith

theorem FamilyData.close_strict (F : FamilyData g φ b τ I r E) (hτ : τ < 1)
    (hn : 0 < n) (hrad : 2 * (n : ℝ) * r ≤ τ / 64)
    (V : Config g.Y n) (hV : V ∈ chart (8 * τ)) (x : g.X) :
    ‖(F.Sstar V x : Amb n) - g.T φ I.K V x‖ < τ / 64 := by
  let C := F.core V hV
  rw [F.Sstar_eq V hV, ← C.pole_eq x, C.graph_eq x]
  apply lt_of_le_of_lt (graph_close (C.T x) (tangentArray C.T C.z x)
    ((C.tangent_bound x).trans (by linarith)))
  have h : ‖C.z‖ < r := by simpa [dist_zero_right] using Metric.mem_ball.mp C.root_ball
  have h' := (tangentArray_norm_le C.T C.z x).trans_lt
    (mul_lt_mul_of_pos_left h (by exact_mod_cast hn))
  exact (by linarith : 2 * ‖tangentArray C.T C.z x‖ < 2 * n * r).trans_le hrad

theorem FamilyData.graph_root (F : FamilyData g φ b τ I r E) (p : CoarseArray g n)
    (hp : p ∈ parameterDomain g τ) (x : g.X) :
    graphRead g φ I.K (F.root p, p) x = (F.Sstar (parameterSpin g τ p hp) x : Amb n) := by
  let V := parameterSpin g τ p hp
  let C := F.core V (parameterSpin_mem g τ p hp)
  rw [F.root_eq p hp, F.Sstar_eq V (parameterSpin_mem g τ p hp)]
  have hT (x : g.X) : pole g φ I.K p x = (C.T x : Amb n) :=
    (pole_eq g φ I.K p V (parameterSpin_eq g τ p hp) x).trans (C.pole_eq x).symm
  exact (graphRead_eq g φ I.K (C.z, p) C.T hT x).trans (C.graph_eq x).symm

theorem FamilyData.normalized_read (F : FamilyData g φ b τ I r E)
    (v : g.Y → Amb n) (hp : flattenArray v ∈ parameterDomain g τ) (x : g.X) :
    normalizedExtension (fun V => (F.Sstar V x : Amb n)) v =
      graphRead g φ I.K (F.root (flattenArray v), flattenArray v) x := by
  have hv : ∀ Y, v Y ≠ 0 := by
    intro Y
    simpa only [ambient_flatten] using parameter_nonzero g τ (flattenArray v) hp Y
  rw [normalizedExtension_apply _ _ hv, F.graph_root _ hp]
  congr 2

end

end SigmaModel.CompactMinimumTools
