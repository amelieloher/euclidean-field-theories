module

public import SigmaModel.Proofs.Pin.GoodPatch.Context
public import SigmaModel.Proofs.Pin.GoodPatch.Algebra

/-! Common finite labels for localized divergence sums, L4551–L4557. -/

public section

open scoped Matrix
namespace SigmaModel.PinGoodPatch.GoodPatch

open LiftGluingProof Tools ObsTorus Classical

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
variable (P : GoodPatch D X i)

noncomputable def fineLabels : Finset (LiftLabel Lattice n) :=
  ((spinWindow 0 ⌈4 * P.H.s ^ 18⌉₊).filter
    fun v => euclNorm v ≤ 4 * P.H.s ^ 18) ×ˢ Finset.univ

theorem mem_fineLabels (a : LiftLabel Lattice n) :
    a ∈ P.fineLabels ↔ euclNorm a.1 ≤ 4 * P.H.s ^ 18 := by
  unfold fineLabels
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, and_true]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  unfold spinWindow
  apply Fintype.mem_piFinset.mpr
  intro j
  apply Finset.mem_Icc.mpr
  simp only [Pi.zero_apply, zero_sub, zero_add]
  have hc := (coord_abs_le a.1 j).trans (h.trans (Nat.le_ceil _))
  exact_mod_cast abs_le.mp hc

noncomputable abbrev realIn (a : LiftLabel Lattice n) : LiftLabel (X.Grp i) n :=
  (P.realSite a.1, a.2)

noncomputable abbrev auxIn (a : LiftLabel Lattice n) :
    LiftLabel ((liftAux L D.strength).Grp 0) n := (P.H.A.proj a.1, a.2)

theorem realIn_inj : Set.InjOn P.realIn (P.fineLabels : Set (LiftLabel Lattice n)) := by
  intro a ha b hb he
  have ha' := (P.mem_fineLabels a).1 ha
  have hb' := (P.mem_fineLabels b).1 hb
  refine Prod.ext (P.root_inj (ha'.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18))
    (hb'.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)) (congrArg Prod.fst he)) ?_
  exact congrArg (fun c : LiftLabel (X.Grp i) n => c.2) he

theorem auxIn_inj : Set.InjOn P.auxIn (P.fineLabels : Set (LiftLabel Lattice n)) := by
  intro a ha b hb he
  have ha' := (P.mem_fineLabels a).1 ha
  have hb' := (P.mem_fineLabels b).1 hb
  refine Prod.ext (P.H.short_injective_aux (ha'.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18))
    (hb'.trans (P.H.pow_mul_le 4 (by linarith [P.H.log]) 18)) (congrArg Prod.fst he)) ?_
  exact congrArg (fun c : LiftLabel ((liftAux L D.strength).Grp 0) n => c.2) he

theorem offset_small : euclNorm P.v₀ ≤ 4 * P.H.s ^ 18 := by
  have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
  linarith [offset_norm P.H P.x, pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18]

theorem real_outside (a : LiftLabel (X.Grp i) n)
    (ha : a ∉ P.fineLabels.image P.realIn) : P.H.s ^ 18 < P.H.T.dist P.x a.1 := by
  by_contra! h
  obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest P.H.T P.x a.1
  let v := P.v₀ + d
  apply ha
  apply Finset.mem_image.mpr
  refine ⟨(v, a.2), (P.mem_fineLabels _).2 ?_, Prod.ext ?_ rfl⟩
  · have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
    exact (euclNorm_add_le _ _).trans (by
      linarith [offset_norm P.H P.x, pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18])
  · change P.H.T.proj (D.grid.mat *ᵥ P.H.U.lift P.Y + (P.v₀ + d)) = a.1
    rw [← add_assoc, map_add, show P.H.T.proj (D.grid.mat *ᵥ P.H.U.lift P.Y + P.v₀) =
      P.x from root_site P.H P.x, hd]
    abel

theorem aux_outside (a : LiftLabel ((liftAux L D.strength).Grp 0) n)
    (ha : a ∉ P.fineLabels.image P.auxIn) :
    P.H.s ^ 18 < P.H.A.dist (P.H.A.proj P.v₀) a.1 := by
  by_contra! h
  obtain ⟨d, hd, he⟩ := ObsTorus.exists_shortest P.H.A (P.H.A.proj P.v₀) a.1
  let v := P.v₀ + d
  apply ha
  apply Finset.mem_image.mpr
  refine ⟨(v, a.2), (P.mem_fineLabels _).2 ?_, Prod.ext ?_ rfl⟩
  · have hL := P.H.side_le_log.trans (by simpa using P.H.pow_mono 1 18 (by decide))
    exact (euclNorm_add_le _ _).trans (by
      linarith [offset_norm P.H P.x, pow_nonneg (by linarith [P.H.log] : 0 ≤ P.H.s) 18])
  · change P.H.A.proj (P.v₀+d) = a.1
    rw [map_add, hd]
    abel

theorem sum_real (u : LiftLabel (X.Grp i) n → ℝ)
    (hu : ∀ x, P.H.s ^ 18 < P.H.T.dist P.x x.1 → u x = 0) :
    ∑ x, u x = ∑ a ∈ P.fineLabels, u (P.realIn a) :=
  sum_on_labels P.fineLabels P.realIn P.realIn_inj u
    (fun x hx => hu x (P.real_outside x hx))

theorem sum_aux (u : LiftLabel ((liftAux L D.strength).Grp 0) n → ℝ)
    (hu : ∀ x, P.H.s ^ 18 < P.H.A.dist (P.H.A.proj P.v₀) x.1 → u x = 0) :
    ∑ x, u x = ∑ a ∈ P.fineLabels, u (P.auxIn a) :=
  sum_on_labels P.fineLabels P.auxIn P.auxIn_inj u
    (fun x hx => hu x (P.aux_outside x hx))

end SigmaModel.PinGoodPatch.GoodPatch
