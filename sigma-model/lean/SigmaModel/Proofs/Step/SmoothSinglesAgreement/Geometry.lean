module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Obs.Loads.Distance

/-! Small support and graph projection for SmoothSinglesAgreement (L1049–L1055, L2112). -/

public section

namespace SigmaModel

open ObsLoads
open scoped Classical

variable {G : Type} [AddCommGroup G] (T : Periods G)

/-- Projection is injective on a set contained in a ball of radius one quarter of the
lower period bound. -/
theorem Periods.proj_injOn_small {w : ℝ} (hw : 0 < w) (hT : T.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) : Set.InjOn T.proj (P : Set Lattice) := by
  obtain ⟨c, hc⟩ := hP
  intro x hx y hy he
  by_contra hn
  have h := hT (x - y) (sub_ne_zero.mpr hn) (by rw [map_sub, he, sub_self])
  have ht := euclNorm_add_le (x - c) (-(y - c))
  rw [euclNorm_neg, show x - c + -(y - c) = x - y by abel] at ht
  linarith [hc x hx, hc y hy]

/-- All internal bonds of a small support lift to internal bonds of that support. -/
theorem Periods.bondsIn_image_small {w : ℝ} (hw : 2 < w) (hT : T.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) :
    (Periods.plane.bondsIn P).image T.projEdge =
      T.bondsIn (P.image T.proj) := by
  classical
  ext e
  simp only [Finset.mem_image, Periods.bondsIn, Finset.mem_filter, Finset.mem_product,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨f, ⟨hf, ht⟩, rfl⟩
    exact ⟨⟨f.1, hf, rfl⟩, ⟨Periods.plane.tip f, ht, by
      simp [Periods.tip, Periods.step, Periods.plane, Periods.projEdge]⟩⟩
  · rintro ⟨⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩
    have he : T.proj (y - x - unitStep e.2) = 0 := by
      rw [map_sub, map_sub, hxe, hye, Periods.tip, Periods.step]
      abel
    have hxy : y = x + unitStep e.2 := by
      by_contra hn
      have hne : y - x - unitStep e.2 ≠ 0 := by
        intro hz
        apply hn
        exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hz)).trans (add_comm _ _)
      obtain ⟨c, hc⟩ := hP
      have hd := euclNorm_add_le (y - c) (-(x - c))
      rw [euclNorm_neg, show y - c + -(x - c) = y - x by abel] at hd
      have ht := euclNorm_add_le (y - x) (-unitStep e.2)
      rw [euclNorm_neg, ← sub_eq_add_neg] at ht
      have hμ := euclNorm_le_stepNorm (unitStep e.2)
      rw [stepNorm_unit, Nat.cast_one] at hμ
      linarith [hT _ hne he, hc x hx, hc y hy]
    exact ⟨(x, e.2), ⟨hx, by simpa [Periods.tip, Periods.step, Periods.plane, ← hxy]
      using hy⟩, Prod.ext hxe rfl⟩

/-- Bond projection is injective when the first endpoints are in a small support. -/
theorem Periods.projEdge_injOn_small {w : ℝ} (hw : 0 < w) (hT : T.Long w)
    {P : Finset Lattice} (hP : IsSmallSet w P) :
    Set.InjOn T.projEdge {e : EdgeOf Lattice | e.1 ∈ P} := by
  intro e he f hf h
  exact Prod.ext (T.proj_injOn_small hw hT hP he hf (congrArg Prod.fst h))
    (congrArg (fun g : EdgeOf G => g.2) h)

/-- The difference of periodically extended spins is the difference on the projected bond. -/
theorem Periods.diff_periodic {n : ℕ} (q : Config G n) (e : EdgeOf Lattice) :
    Periods.plane.diff (fun x => q (T.proj x)) e = T.diff q (T.projEdge e) := by
  simp [Periods.diff, Periods.tip, Periods.step, Periods.plane, Periods.projEdge]

/-- The wide set contains its centres whenever the extra radius is nonnegative. -/
theorem subset_wide_nonneg (g : StepGrid) (M : ℕ) (t : ℝ) (P : Finset G)
    (h : 0 ≤ t * M / g.side + 3) : P ⊆ wide g T M t P := by
  classical
  intro Y hY
  refine Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_image.mpr
    ⟨T.lift Y, ?_, T.proj_lift Y⟩⟩
  unfold planeBall
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i
    simp
  · intro i
    simp
  · rw [sub_self]
    simpa [euclNorm] using h

end SigmaModel
