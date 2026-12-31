module

public import YMFlow.Paper.Defs.AppBGraph
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Data.Finite.Perm

/-!
# Orbit and stabiliser of a vacuum graph (B:41)

The relabellings of the vertices and of the slots act on the encodings `VacGraph n m`; `IsMap Γ Γ' p` says that `p`
maps `Γ` to `Γ'`, so `classCard Γ` is the size of the orbit and `symOrder Γ` that of the stabiliser, and their
product is `n! m!` (orbit-stabiliser).
-/

public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow

/-- The image of an encoding under a relabelling of its vertices and slots. -/
def relabel {n m : ℕ} (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (Γ : VacGraph n m) : VacGraph n m :=
  (Γ.1 ∘ p.1.symm, p.1 ∘ Γ.2.1 ∘ p.2.symm, p.2 ∘ Γ.2.2 ∘ p.2.symm)

/-- The action of the relabellings on the encodings. -/
@[reducible] def vgAct (n m : ℕ) : MulAction (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (VacGraph n m) where
  smul := relabel
  one_smul Γ := by
    change relabel 1 Γ = Γ
    simp [relabel, Equiv.Perm.one_def]
  mul_smul g h Γ := by
    change relabel (g * h) Γ = relabel g (relabel h Γ)
    simp only [relabel, Prod.fst_mul, Prod.snd_mul, Equiv.Perm.coe_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext x <;> simp [Equiv.Perm.mul_def]

theorem isMap_iff {n m : ℕ} (Γ Γ' : VacGraph n m) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) :
    Γ.IsMap Γ' p ↔ relabel p Γ = Γ' := by
  obtain ⟨k, v, q⟩ := Γ
  obtain ⟨k', v', q'⟩ := Γ'
  simp only [VacGraph.IsMap, VacGraph.kind, VacGraph.vert, VacGraph.pair, relabel, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨funext fun x => ?_, funext fun s => ?_, funext fun s => ?_⟩
    · simpa using (h1 (p.1.symm x)).symm
    · simpa using (h2 (p.2.symm s)).symm
    · simpa using (h3 (p.2.symm s)).symm
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨fun x => by simp, fun s => by simp, fun s => by simp⟩

/-- **Orbit-stabiliser**: `symOrder Γ · classCard Γ = n! m!`. -/
theorem symOrder_mul_classCard {n m : ℕ} (Γ : VacGraph n m) :
    Γ.symOrder * Γ.classCard = n.factorial * m.factorial := by
  letI := vgAct n m
  have hsmul : ∀ (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) (Δ : VacGraph n m), p • Δ = relabel p Δ :=
    fun _ _ => rfl
  have h1 : Γ.classCard = Nat.card (MulAction.orbit (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) Γ) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun Γ' => ?_)
    rw [MulAction.mem_orbit_iff]
    simp only [hsmul, isMap_iff]
  have h2 : Γ.symOrder = Nat.card (MulAction.stabilizer (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) Γ) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    rw [MulAction.mem_stabilizer_iff, hsmul, isMap_iff]
  have h3 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (Equiv.Perm (Fin n) × Equiv.Perm (Fin m)) Γ)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_perm, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n),
    Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin, Fintype.card_fin] at h3
  rw [h1, h2, mul_comm, h3]

end YMFlow.M3.Proofs.VacuumGraphs
