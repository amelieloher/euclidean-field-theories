module

public import SigmaModel.Proofs.Obs.Energy.BlockSites
public import SigmaModel.Proofs.Obs.Energy.PrecisionKernel
public import SigmaModel.Proofs.Obs.Energy.PrecisionGram

/-! Support and exponential bounds for the average in `PrecisionBounds` (L1239–L1242). -/

public section

open scoped Matrix

namespace SigmaModel.ObsEnergy

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
  {g : StepGrid} {T : Periods G} {T' : Periods G'}

/-- The folded average reaches only the offsets in its own block. -/
theorem avg_range (hg : g.IsLawful) (hT : T.IsCoarse g T') (Y : G') (x : G)
    (h : foldKernel T'.lift T.proj g.avg Y x ≠ 0) :
    T.dist (T.blockBase g T' Y) x ≤ 2 * g.side := by
  obtain ⟨⟨Z, k⟩, rfl⟩ := (blockSiteEquiv hg hT).surjective x
  rw [avg_at_site hg hT] at h
  have he : Z = Y := by
    by_contra hz
    exact h (ite_eq_right hz)
  subst Z
  refine (dist_le T (z := k.val) ?_).trans (block_diameter hg (Finset.mem_filter.mp k.2).2)
  rw [blockSiteEquiv_apply]
  simp [Periods.blockBase, Periods.siteOf, map_add]

/-- Weighted bounds of the folded average from its normalized block weights. -/
theorem avg_bound {A : ℕ → ℝ} (hg : g.IsRegular A) (hT : T.IsCoarse g T')
    {a N : ℝ} (ha : 0 ≤ a) (hN : 1 ≤ N) (hcard : (Fintype.card g.block : ℝ) ≤ N) :
    KernelLe (fun Y x => T.dist (T.blockBase g T' Y) x) a
      (foldKernel T'.lift T.proj g.avg) (N * Real.exp (a * (2 * g.side)))
      (N * Real.exp (a * (2 * g.side))) := by
  classical
  let e := blockSiteEquiv hg.lawful hT
  let Q := foldKernel T'.lift T.proj g.avg
  have hw (k : g.block) : ‖g.weight k‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (grid_weight_nonneg hg _), ← grid_weight_sum hg]
    exact Finset.single_le_sum (fun j : g.block => fun _ => grid_weight_nonneg hg j)
      (Finset.mem_univ k)
  have h (Y : G') (x : G) : Real.exp (a * T.dist (T.blockBase g T' Y) x) * ‖Q Y x‖ ≤
      Real.exp (a * (2 * g.side)) := by
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    by_cases hz : Q Y (e (Z, k)) = 0
    · simp [hz, (Real.exp_pos _).le]
    have hf : ‖Q Y (e (Z, k))‖ ≤ 1 := by
      dsimp [Q, e]
      rw [avg_at_site hg.lawful hT]
      split_ifs
      · exact hw k
      · simp
    calc
      _ ≤ Real.exp (a * T.dist (T.blockBase g T' Y) (e (Z, k))) :=
        mul_le_of_le_one_right (Real.exp_pos _).le hf
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (avg_range hg.lawful hT Y _ hz) ha)
  constructor
  · intro Y
    let S := Finset.univ.image (fun k : g.block => e (Y, k))
    have hcard' : (S.card : ℝ) ≤ N := by
      refine le_trans ?_ hcard
      exact_mod_cast (Finset.card_image_le.trans (Finset.card_univ.le))
    refine sum_of_support _ S (fun x hx => ?_) (Real.exp_pos _).le hcard'
      (fun x _ => h Y x)
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    have hn : Z ≠ Y := by
      rintro rfl
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    simp [e, avg_at_site hg.lawful hT, hn]
  · intro x
    obtain ⟨⟨Z, k⟩, rfl⟩ := e.surjective x
    refine sum_of_support _ {Z} (fun Y hY => ?_) (Real.exp_pos _).le ?_
      (fun Y _ => h Y (e (Z, k)))
    · have hn : Z ≠ Y := fun he => hY (Finset.mem_singleton.mpr he.symm)
      simp [e, avg_at_site hg.lawful hT, hn]
    · simpa using hN

/-- The folded truncated root has the same range bound as the plane kernel. -/
theorem root_range (O : StepOps Lattice Lattice) (s : ℝ) (e f : EdgeOf G)
    (h : ((O.trunc g s).fold T T').root e f ≠ 0) : T.dist e.1 f.1 ≤ s := by
  obtain ⟨z, hz, hn⟩ := foldKernel_ne_zero h
  have hr : euclNorm (T.lift e.1 - z.1) ≤ s := by
    by_contra! hle
    exact hn (ite_eq_right hle.not_ge)
  have hp : T.proj (z.1 - T.lift e.1) = f.1 - e.1 := by
    rw [map_sub, T.proj_lift]
    exact congrArg (fun x : G => x - e.1) (congrArg Prod.fst hz)
  rw [← euclNorm_neg, neg_sub] at hr
  exact (dist_le T hp).trans hr

/-- The range of a Gram kernel is at most twice the reach of the rows. -/
theorem gram_range {R : Type} (b : R → G) {D : R → G → ℝ} {s : ℝ}
    (hD : ∀ ρ x, D ρ x ≠ 0 → T.dist (b ρ) x ≤ s) (x y : G)
    (h : gramOf D x y ≠ 0) : T.dist x y ≤ 2 * s := by
  obtain ⟨ρ, hx, hy⟩ := kerMul_ne_zero h
  rw [two_mul]
  calc
    T.dist x y ≤ T.dist x (b ρ) + T.dist (b ρ) y := dist_triangle T _ _ _
    _ ≤ s + s := add_le_add (by rw [dist_symm T x]; exact hD ρ x hx) (hD ρ y hy)

end SigmaModel.ObsEnergy
