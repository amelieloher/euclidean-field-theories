module

public import SigmaModel.Proofs.Mob.RadialReduction.TupleGeometry

/-! L5192–L5236. Geometry of the reference tuples in a fixed base cell. -/

public section

namespace SigmaModel.MobRadialReduction

/-- The literal offset in a lifted cell. -/
@[expose] def cellOffset {D : ℕ} (o : Lattice) (v : Fin 2 → Fin D) : Lattice :=
  fun a => (D:ℤ)*o a+v a

theorem cellOffset_mem {D : ℕ} (o : Lattice) (v : Fin 2 → Fin D) :
    cellOffset o v ∈ spinDescendants D o none := by
  apply Finset.mem_image.mpr
  exact ⟨v,by simp [spinCellOffsets],rfl⟩

theorem nested_offset_mem {L i c : ℕ} (y : Fin 2 → Fin (L^c))
    (x : Fin 2 → Fin (L^i)) :
    cellOffset (cellOffset 0 y) x ∈ spinDescendants (L^(i+c)) 0 none := by
  let u : Fin 2 → Fin (L^(i+c)) := fun a => ⟨L^i*(y a).val+(x a).val,by
    rw [pow_add]
    have hy := (y a).isLt
    have hx := (x a).isLt
    calc
      _ < L^i*((y a).val+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)⟩
  convert cellOffset_mem (0:Lattice) u using 1
  funext a
  simp [cellOffset,u,Nat.cast_add,Nat.cast_mul]

theorem tuple_offsets {L i l c d : ℕ} (hL : 0 < L) (hli : l ≤ i)
    (φ : ℝ → ℝ) (y : Fin 2 → Fin (L^c)) (τ : Fin d → Fin 2 → Fin (L^i)) :
    let m := i-l
    let j := l+m+c
    let g := fun _ => ordinaryGrid φ L
    let y₀ := cellOffset 0 y
    let o₀ := fun a => ancestor g 0 (cellOffset y₀ (τ a)) l
    (∀ a, ancestor g 0 (o₀ a) m = y₀) ∧ ancestor g 0 y₀ c = 0 ∧
    (∀ k ≤ m, ∀ a, ancestor g 0 (o₀ a) k ∈ spinWindow 0 (L^(j-(l+k)))) ∧
    (∀ k ≤ c, ancestor g 0 y₀ k ∈ spinWindow 0 (L^(j-(l+m+k)))) := by
  intro m j g y₀ o₀
  have hm : l+m = i := by dsimp [m]; omega
  have hj : j = i+c := by dsimp [j]; omega
  have hanc (a : Fin d) (k : ℕ) :
      ancestor g 0 (o₀ a) k = ancestor g 0 (cellOffset y₀ (τ a)) (l+k) := by
    dsimp [o₀,g]
    rw [LiftBandFine.ancestor_add]
    funext v
    simp only [SpinMeanProof.ancestor_coord φ hL]
  refine ⟨fun a => ?_,?_,fun k hk a => ?_,fun k hk => ?_⟩
  · rw [hanc,hm]
    exact SpinMeanProof.descendant_ancestor hL (cellOffset_mem y₀ (τ a))
  · exact SpinMeanProof.descendant_ancestor hL (cellOffset_mem 0 y)
  · rw [hanc,hj]
    exact ancestor_in_base_cell hL (by omega) (nested_offset_mem y (τ a))
  · rw [show j-(l+m+k) = c-k by omega]
    exact ancestor_in_base_cell hL hk (cellOffset_mem 0 y)

end SigmaModel.MobRadialReduction
