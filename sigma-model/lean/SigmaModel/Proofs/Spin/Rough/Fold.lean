module

public import SigmaModel.Proofs.Spin.Rough.Lift
public import SigmaModel.Defs.Spin.Action
import SigmaModel.Proofs.Drift.FiniteSide.Support
import SigmaModel.Proofs.Obs.Loads.SmallSupport
import Mathlib.Tactic.Linarith

/-!
# Folding the clipped terms in `SpinRoughAction`

L3267–L3272. A light torus support lifts inside the patch of its anchor. Inside that patch
the lifts of the support and graph are unique, and the bulk agreement identifies their terms.
-/

public section

namespace SigmaModel.SpinRough

open ObsLoads

private theorem mem_window_of_steps {x y : Lattice} {r : ℕ} (h : stepNorm (y - x) ≤ r) :
    y ∈ spinWindow x r := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have hj : ((y j - x j).natAbs : ℤ) ≤ (r : ℤ) := by
    apply Nat.cast_le.mpr
    have h' : ∀ j : Fin 2, ((y - x) j).natAbs ≤ stepNorm (y - x) := by
      intro j
      fin_cases j
      · exact Nat.le_add_right ..
      · exact Nat.le_add_left ..
    exact (h' j).trans h
  omega

private theorem window_small (x : Lattice) (r : ℕ) {d : ℝ} (hr : 8 * (r : ℝ) ≤ d) :
    IsSmallSet d (spinWindow x r) := by
  refine ⟨x, fun y hy => ?_⟩
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  have hc (j : Fin 2) : ((y - x) j).natAbs ≤ r := by
    have := hy j
    change (y j - x j).natAbs ≤ r
    omega
  have h := euclNorm_le_stepNorm (y - x)
  have h' : (stepNorm (y - x) : ℝ) ≤ 2 * r := by
    exact_mod_cast (show stepNorm (y - x) ≤ 2 * r by
      change ((y - x) 0).natAbs + ((y - x) 1).natAbs ≤ 2 * r
      exact (Nat.add_le_add (hc 0) (hc 1)).trans (by omega))
  linarith

section Torus

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

open Classical in
@[expose] noncomputable def torusMask (u : ℝ) (X : Finset (EdgeOf G)) (q : Config G n) : ℝ :=
  ∏ e ∈ X, Bg.descendingCutoff 1 2 (‖T.diff q e‖ / u - 1)

omit [Fintype G] in
private theorem diff_proj (q : Config G n) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun y => q (T.proj y)) e = T.diff q (T.projEdge e) := by
  simp [Periods.diff, Periods.tip, Periods.step, Periods.plane, Periods.projEdge]

open Classical in
theorem fold_rough (Y : BulkPart ℝ n) (F : TermFamily ℝ n G) (V : WeightFamily ℝ n G)
    {sym : Finset (Bool × Bool × Bool)} {M : ℕ} {u δ ω σ d : ℝ}
    (hbulk : Y.IsRegular sym 8 M u 64 δ ω) (hF : F.IsRegular T 8 M u 64 δ)
    (hagree : Y.Agrees T d F V) (hT : T.Long d) (hd : 4 ≤ d)
    (hpatch : 8 * (⌈σ ^ 6⌉₊ : ℝ) ≤ d) (hsize : 4 * (M : ℝ) * σ ^ 3 ≤ ⌈σ ^ 6⌉₊)
    (q : Config G n) :
    spinActionFold T (spinActionRough Y M u σ) q =
      ∑ o, ∑ P : Finset G, ∑ X : Finset (EdgeOf G),
        if T.load M P ≤ σ ^ 3 then F o P X q * torusMask T u X q else 0 := by
  classical
  unfold spinActionFold
  refine Finset.sum_congr rfl fun o _ => ?_
  let A := spinActionPatch σ (T.lift o)
  let E := A ×ˢ (Finset.univ : Finset (Fin 2))
  have hAs : IsSmallSet d A := window_small _ _ hpatch
  have hi : Set.InjOn T.proj (A : Set Lattice) :=
    (SmallSupport.proof G T d M hF.scale_pos hT hd).2.1 A hAs
  have hei : Set.InjOn T.projEdge (E : Set (EdgeOf Lattice)) := by
    intro e he f hf h
    exact Prod.ext (hi (Finset.mem_product.mp he).1 (Finset.mem_product.mp hf).1
      (congrArg Prod.fst h)) (show e.2 = f.2 from congrArg (fun g : EdgeOf G => g.2) h)
  let S := (A.powerset ×ˢ E.powerset).filter fun p =>
    T.lift o ∈ p.1 ∧ Periods.plane.sites p.2 ⊆ p.1 ∧
      (Periods.plane.load M p.1 : ℝ) ≤ σ ^ 3
  let J := (Finset.univ : Finset (Finset G × Finset (EdgeOf G))).filter fun p =>
    o ∈ p.1 ∧ T.sites p.2 ⊆ p.1 ∧ (T.load M p.1 : ℝ) ≤ σ ^ 3
  let f (p : Finset Lattice × Finset (EdgeOf Lattice)) := (p.1.image T.proj, p.2.image T.projEdge)
  let val (p : Finset G × Finset (EdgeOf G)) := F o p.1 p.2 q * torusMask T u p.2 q
  have hfS : ∀ p ∈ S, f p ∈ J := by
    intro p hp
    obtain ⟨_, ho, hsub, hload⟩ := Finset.mem_filter.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_, (Nat.cast_le.mpr (load_proj_le T hF.scale_pos _)).trans
      hload⟩
    · simpa [f, T.proj_lift] using Finset.mem_image_of_mem T.proj ho
    · intro x hx
      simp only [f, Periods.sites, Finset.mem_union, Finset.mem_image] at hx
      obtain ⟨e, ⟨e', he', rfl⟩, rfl⟩ | ⟨e, ⟨e', he', rfl⟩, rfl⟩ := hx
      · apply Finset.mem_image_of_mem T.proj
        apply hsub
        simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨e', he', rfl⟩
      · have ht' : Periods.plane.tip e' ∈ Periods.plane.sites p.2 := by
          simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨e', he', rfl⟩
        have h := Finset.mem_image_of_mem T.proj (hsub ht')
        change T.tip (T.projEdge e') ∈ p.1.image T.proj
        simpa only [Periods.tip, Periods.step, Periods.projEdge, Periods.plane,
          AddMonoidHom.id_apply, map_add] using h
  have hf_inj : Set.InjOn f (S : Set (Finset Lattice × Finset (EdgeOf Lattice))) := by
    intro p hp p' hp' he
    have getBounds (p) (hp : p ∈ S) :=
      Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Prod.ext
      (Finset.image_injOn_powerset_of_injOn hi (getBounds p hp).1 (getBounds p' hp').1
        (congrArg Prod.fst he))
      (Finset.image_injOn_powerset_of_injOn hei (getBounds p hp).2 (getBounds p' hp').2
        (congrArg Prod.snd he))
  have hf_image : S.image f = J := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact hfS z hz
    · obtain ⟨_, ho, hsub, hload⟩ := Finset.mem_filter.mp hp
      obtain ⟨Q, hQ, hQo, hQM, hQr⟩ := anchored_load_lift T hF.scale_pos ho
      have hbnd : 4 * M * T.load M p.1 ≤ ⌈σ ^ 6⌉₊ := by
        exact_mod_cast (mul_le_mul_of_nonneg_left hload
          (show 0 ≤ 4 * (M : ℝ) by positivity)).trans hsize
      have hQA : Q ⊆ A := fun z hz => mem_window_of_steps ((hQr z hz).trans hbnd)
      have hQs : IsSmallSet d Q := by
        obtain ⟨x, hx⟩ := hAs
        exact ⟨x, fun y hy => hx y (hQA hy)⟩
      obtain ⟨X, hX, hXp⟩ := DriftFiniteSide.smallSupport_lift_graph hd hT hQs hQ hsub
      have hXE : X ⊆ E := by
        intro e he
        refine Finset.mem_product.mpr ⟨hQA (hX ?_), Finset.mem_univ _⟩
        simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨e, he, rfl⟩
      refine Finset.mem_image.mpr ⟨(Q, X), ?_, Prod.ext hQ hXp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr hQA, Finset.mem_powerset.mpr hXE⟩,
        hQo, hX, (Nat.cast_le.mpr hQM).trans hload⟩
  have hval (p : Finset Lattice × Finset (EdgeOf Lattice)) (hp : p ∈ S) :
      Y.smooth (T.lift o) p.1 p.2 (fun y => q (T.proj y)) *
        spinActionMask u p.2 (fun y => q (T.proj y)) = val (f p) := by
    obtain ⟨hS, ho, hsites, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hP, hX⟩ := Finset.mem_product.mp hS
    obtain ⟨a, ha⟩ := hAs
    have hSmall : IsSmallSet d p.1 := ⟨a, fun x hx => ha x (Finset.mem_powerset.mp hP hx)⟩
    have eh := (hagree _ _ hSmall hsites q).1 (T.lift o) ho
    dsimp only [f, val]
    rw [← eh, T.proj_lift]
    congr 1
    unfold spinActionMask torusMask
    rw [Finset.prod_image (fun e he z hz h => hei
      (Finset.mem_powerset.mp hX he) (Finset.mem_powerset.mp hX hz) h)]
    simp only [diff_proj]
  calc
    _ = ∑ p ∈ S, Y.smooth (T.lift o) p.1 p.2 (fun y => q (T.proj y)) *
        spinActionMask u p.2 (fun y => q (T.proj y)) := by
      unfold spinActionRough
      dsimp only [S]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun X hX => ?_
      by_cases ho : T.lift o ∈ P
      · simp [ho]
      · have he : Y.smooth (T.lift o) P X = 0 := by
          by_contra hz
          exact ho ((hbulk.smooth.supp _ _ _ hz).2.1 (hbulk.smooth.supp _ _ _ hz).1)
        simp [ho, he]
    _ = ∑ p ∈ S, val (f p) := Finset.sum_congr rfl hval
    _ = ∑ p ∈ J, val p := by rw [← hf_image, Finset.sum_image hf_inj]
    _ = _ := by
      dsimp only [J]
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun X _ => ?_
      by_cases h : o ∈ P ∧ T.sites X ⊆ P
      · simp [val, h.1, h.2]
      · have he : F o P X = 0 := by
          by_contra hz
          have h' := hF.supp o P X hz
          exact h ⟨h'.2.1 h'.1, h'.2.1⟩
        simp [val, he]

end Torus
end SigmaModel.SpinRough

