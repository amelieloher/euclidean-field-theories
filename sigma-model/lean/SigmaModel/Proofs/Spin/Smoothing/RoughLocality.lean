module

public import SigmaModel.Defs.Spin.Action

/-!
# Locality and translation of the rough part of SpinActionSmoothing

The clipped bulk terms use the same translated patch at each anchor and on
each period (L3251, L3265–L3269).
-/

public section

namespace SigmaModel.SpinSmoothing

private abbrev shiftEdge (a : Lattice) (e : EdgeOf Lattice) : EdgeOf Lattice :=
  (e.1 + a, e.2)

private theorem shiftEdge_injective (a : Lattice) : Function.Injective (shiftEdge a) := by
  intro e f h
  have hfst : (shiftEdge a e).1 = (shiftEdge a f).1 := congrArg Prod.fst h
  have hsnd : (shiftEdge a e).2 = (shiftEdge a f).2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel hfst) hsnd

private theorem tip_shift (a : Lattice) (e : EdgeOf Lattice) :
    Periods.plane.tip (shiftEdge a e) = Periods.plane.tip e + a := by
  simp only [Periods.tip]
  abel

private theorem sites_shift (a : Lattice) (X : Finset (EdgeOf Lattice)) :
    Periods.plane.sites (X.image (shiftEdge a)) = (Periods.plane.sites X).image (· + a) := by
  classical
  simp only [Periods.sites, Finset.image_union, Finset.image_image, Function.comp_def, tip_shift]
  ext z
  simp only [Finset.mem_union, Finset.mem_image]

private theorem distance_shift (a x y : Lattice) :
    Periods.plane.graphDist (x + a) (y + a) = Periods.plane.graphDist x y := by
  unfold Periods.graphDist
  rw [add_sub_add_right_eq_sub]

private theorem load_shift (a : Lattice) (M : ℕ) (P : Finset Lattice) :
    Periods.plane.load M (P.image (· + a)) = Periods.plane.load M P := by
  unfold Periods.load
  congr 1
  ext h
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i => c i - a, fun i => ?_, fun x hx => ?_⟩
    · simpa only [sub_eq_add_neg, distance_shift] using hc i
    · obtain ⟨j, hj, hd⟩ := hp (x + a) (Finset.mem_image_of_mem _ hx)
      refine ⟨j, hj, ?_⟩
      simpa only [← distance_shift a x (c j - a), sub_add_cancel] using hd
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i => c i + a, fun i => by simpa only [distance_shift] using hc i, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, hd⟩ := hp x hx
    exact ⟨j, hj, by simpa only [distance_shift] using hd⟩

private theorem mask_shift {n : ℕ} (a : Lattice) (u : ℝ) (X : Finset (EdgeOf Lattice))
    (q : Config Lattice n) :
    spinActionMask u (X.image (shiftEdge a)) q = spinActionMask u X (fun x => q (x + a)) := by
  unfold spinActionMask
  rw [Finset.prod_image (fun _ _ _ _ h => shiftEdge_injective a h)]
  exact Finset.prod_congr rfl fun e _ => by simp only [Periods.diff, tip_shift]

private theorem patch_shift (a : Lattice) (σ : ℝ) :
    spinActionPatch σ a = (spinActionPatch σ 0).image (· + a) := by
  classical
  ext z
  simp only [spinActionPatch, spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image]
  constructor
  · intro hz
    refine ⟨z - a, fun j => ?_, sub_add_cancel z a⟩
    have h := hz j
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, zero_add]
    omega
  · rintro ⟨z, hz, rfl⟩ j
    have h := hz j
    simp only [Pi.zero_apply, zero_sub, zero_add] at h
    simp only [Pi.add_apply]
    omega

theorem rough_translate {n : ℕ} {Y : BulkPart ℝ n} {sym : Finset (Bool × Bool × Bool)}
    {r M : ℕ} {u s δ κ : ℝ} (hY : Y.IsRegular sym r M u s δ κ) (σ : ℝ)
    (a : Lattice) (q : Config Lattice n) :
    spinActionRough Y M u σ a q = spinActionRough Y M u σ 0 (fun x => q (x + a)) := by
  classical
  let P₀ := spinActionPatch σ 0
  let E := P₀ ×ˢ (Finset.univ : Finset (Fin 2))
  have hE : spinActionPatch σ a ×ˢ (Finset.univ : Finset (Fin 2)) = E.image (shiftEdge a) := by
    rw [patch_shift]
    ext z
    simp only [Finset.mem_product, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, he⟩
      exact ⟨(y, z.2), Finset.mem_product.mpr ⟨hy, Finset.mem_univ _⟩, Prod.ext he rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.1, (Finset.mem_product.mp hy).1, rfl⟩
  unfold spinActionRough
  rw [hE, patch_shift a σ, Finset.powerset_image, Finset.powerset_image]
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective (add_left_injective a) h)]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective (shiftEdge_injective a) h)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [sites_shift, load_shift]
  have hi : (Periods.plane.sites X).image (· + a) ⊆ P.image (· + a) ↔
      Periods.plane.sites X ⊆ P := Finset.image_subset_image_iff (add_left_injective a)
  have he := and_congr_left (fun _ : (Periods.plane.load M P : ℝ) ≤ σ ^ 3 => hi)
  by_cases hc : Periods.plane.sites X ⊆ P ∧ (Periods.plane.load M P : ℝ) ≤ σ ^ 3
  · rw [ite_eq_left (he.mpr hc), ite_eq_left hc, mask_shift]
    exact congrArg (fun z => z * spinActionMask u X (fun x => q (x + a)))
      (by simpa only [zero_add] using (hY.translate a 0 P X q).1)
  · rw [ite_eq_right (fun h => hc (he.mp h)), ite_eq_right hc]

theorem mask_dependsOn {n : ℕ} (u : ℝ) (X : Finset (EdgeOf Lattice)) :
    DependsOn (spinActionMask (n := n) u X) (Periods.plane.sites X : Set Lattice) := by
  classical
  intro q v h
  unfold spinActionMask
  refine Finset.prod_congr rfl fun e he => ?_
  have ha : e.1 ∈ Periods.plane.sites X := by
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨e, he, rfl⟩
  have ht : Periods.plane.tip e ∈ Periods.plane.sites X := by
    simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨e, he, rfl⟩
  simp only [Periods.diff, h e.1 ha, h (Periods.plane.tip e) ht]

theorem rough_dependsOn {n : ℕ} {Y : BulkPart ℝ n} {r M : ℕ} {u σ δ : ℝ}
    (hY : Y.smooth.IsRegular Periods.plane r M u 64 δ) (a : Lattice) :
    DependsOn (spinActionRough Y M u σ a) (spinActionPatch σ a : Set Lattice) := by
  intro q v h
  unfold spinActionRough
  refine Finset.sum_congr rfl fun P hP => Finset.sum_congr rfl fun X _ => ?_
  split_ifs with hX
  · have hs : ∀ x ∈ Periods.plane.sites X, q x = v x :=
      fun x hx => h x (Finset.mem_powerset.mp hP (hX.1 hx))
    rw [hY.isLocal a P X hs, mask_dependsOn u X hs]
  · rfl

theorem rough_invariant {n : ℕ} {Y : BulkPart ℝ n} {r M : ℕ} {u σ δ : ℝ}
    (hY : Y.smooth.IsRegular Periods.plane r M u 64 δ)
    (a : Lattice) (q : Config Lattice n) (g : Amb n ≃ₗᵢ[ℝ] Amb n) :
    spinActionRough Y M u σ a (rotConfig g q) = spinActionRough Y M u σ a q := by
  have hmask (X : Finset (EdgeOf Lattice)) :
      spinActionMask u X (rotConfig g q) = spinActionMask u X q := by
    unfold spinActionMask
    apply Finset.prod_congr rfl
    intro e _
    have h : Periods.plane.diff (rotConfig g q) e = g (Periods.plane.diff q e) := by
      exact (g.map_sub _ _).symm
    simp only [h, g.norm_map]
  simp only [spinActionRough, hmask, hY.invariant]

end SigmaModel.SpinSmoothing
