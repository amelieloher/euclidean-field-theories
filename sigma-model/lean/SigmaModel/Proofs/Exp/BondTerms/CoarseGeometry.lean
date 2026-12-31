module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Proofs.Obs.TorusStep.Grid

/-!
# Geometry of the truncated coarse rows (L1407, L1471)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

theorem norm_two (z : Lattice) : euclNorm (2 • z) = 2 * euclNorm z := by
  rw [euclNorm_eq_complex, euclNorm_eq_complex]
  have he : (⟨((2 • z : Lattice) 0 : ℝ), ((2 • z : Lattice) 1 : ℝ)⟩ : ℂ) =
      (2 : ℝ) • (⟨(z 0 : ℝ), (z 1 : ℝ)⟩ : ℂ) := by
    apply Complex.ext <;> simp
  rw [he, norm_smul]
  norm_num

theorem norm_unit (i : Fin 2) : euclNorm (unitStep i) = 1 := by
  fin_cases i <;> norm_num [euclNorm, unitStep, Pi.single_apply]

theorem norm_one : euclNorm (1 : Lattice) ≤ 2 := by
  norm_num [euclNorm, Real.sqrt_le_iff]

theorem norm_sub_triangle (a b c : Lattice) :
    euclNorm (a - c) ≤ euclNorm (a - b) + euclNorm (b - c) := by
  simpa only [sub_add_sub_cancel] using euclNorm_add_le (a - b) (b - c)

theorem double_base_le (x y d e : Lattice) :
    2 * euclNorm (x - y) ≤
      euclNorm ((2 • x + d) - (2 • y + e)) + euclNorm d + euclNorm e := by
  have he : 2 • (x - y) = ((2 • x + d) - (2 • y + e)) + (-d) + e := by
    abel
  rw [← norm_two, he]
  linarith [euclNorm_add_le (((2 • x + d) - (2 • y + e)) + (-d)) e,
    euclNorm_add_le ((2 • x + d) - (2 • y + e)) (-d), euclNorm_neg d]

@[expose] def defectBase : RowOf Lattice ⊕ Lattice → Lattice := Sum.elim rowSite id

@[expose] def defectOffset : RowOf Lattice ⊕ Lattice → Lattice :=
  Sum.elim (fun r => unitStep r.2.2) (fun _ => 1)

theorem defectOffset_le (h : RowOf Lattice ⊕ Lattice) :
    euclNorm (defectOffset h) ≤ 2 := by
  cases h with
  | inl r => simp [defectOffset, norm_unit]
  | inr Y => exact norm_one

theorem edgePlace_eq (f : EdgeOf Lattice) : edgePlace f = 2 • f.1 + unitStep f.2 := by
  ext i
  simp [edgePlace]

theorem coarse_defect_place (g : StepGrid) (h : RowOf Lattice ⊕ Lattice) :
    Sum.elim (fun r : RowOf Lattice => g.coarsePlace r.2) g.plaquettePlace h =
      g.twiceCentre + g.mat *ᵥ (2 • defectBase h + defectOffset h) := by
  cases h with
  | inl r =>
    simp [defectBase, defectOffset, rowSite]
    rfl
  | inr Y =>
    simp [defectBase, defectOffset]
    congr 1

theorem coarse_place_dist (g : StepGrid) (hg : g.IsLawful) (x y d e : Lattice) :
    placeDist (g.twiceCentre + g.mat *ᵥ (2 • x + d))
      (g.twiceCentre + g.mat *ᵥ (2 • y + e)) =
        g.side * euclNorm ((2 • x + d) - (2 • y + e)) / 2 := by
  unfold placeDist
  rw [add_sub_add_left_eq_sub, ← Matrix.mulVec_sub, norm_mat hg]

theorem defect_base_dist {g : StepGrid} (hg : g.IsLawful)
    (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :
    euclNorm (defectBase h - rowSite r) ≤
      placeDist (Sum.elim (fun r : RowOf Lattice => g.coarsePlace r.2) g.plaquettePlace h)
        (g.coarsePlace r.2) / g.side + 2 := by
  have hl : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  rw [coarse_defect_place]
  change euclNorm (defectBase h - rowSite r) ≤ placeDist
    (g.twiceCentre + g.mat *ᵥ (2 • defectBase h + defectOffset h))
    (g.twiceCentre + g.mat *ᵥ edgePlace r.2) / g.side + 2
  rw [edgePlace_eq, coarse_place_dist g hg]
  have hd := double_base_le (defectBase h) (rowSite r) (defectOffset h) (unitStep r.2.2)
  rw [norm_unit] at hd
  have hh := defectOffset_le h
  simp only [rowSite] at hd ⊢
  rw [show (g.side : ℝ) * euclNorm ((2 • defectBase h + defectOffset h) -
      (2 • r.2.1 + unitStep r.2.2)) / 2 / g.side =
      euclNorm ((2 • defectBase h + defectOffset h) -
        (2 • r.2.1 + unitStep r.2.2)) / 2 by field_simp]
  linarith

theorem root_base_dist {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    euclNorm (e.1 - f.1) ≤
      placeDist (g.coarsePlace e) (g.coarsePlace f) / g.side + 2 := by
  simpa [defectBase, rowSite] using
    defect_base_dist hg (Sum.inl ((0 : Fin 2), e)) ((0 : Fin 2), f)

theorem double_offset_le (x y d e : Lattice) :
    euclNorm ((2 • x + d) - (2 • y + e)) ≤
      2 * euclNorm (x - y) + euclNorm d + euclNorm e := by
  have he : (2 • x + d) - (2 • y + e) = 2 • (x - y) + d + (-e) := by abel
  rw [he]
  linarith [euclNorm_add_le (2 • (x - y) + d) (-e),
    euclNorm_add_le (2 • (x - y)) d, norm_two (x - y), euclNorm_neg e]

theorem defect_place_le {g : StepGrid} (hg : g.IsLawful)
    (h : RowOf Lattice ⊕ Lattice) (r : RowOf Lattice) :
    placeDist (Sum.elim (fun r : RowOf Lattice => g.coarsePlace r.2) g.plaquettePlace h)
      (g.coarsePlace r.2) ≤ g.side * (euclNorm (defectBase h - rowSite r) + 2) := by
  rw [coarse_defect_place]
  change placeDist (g.twiceCentre + g.mat *ᵥ (2 • defectBase h + defectOffset h))
    (g.twiceCentre + g.mat *ᵥ edgePlace r.2) ≤ _
  rw [edgePlace_eq, coarse_place_dist g hg]
  have hd := double_offset_le (defectBase h) (rowSite r) (defectOffset h) (unitStep r.2.2)
  rw [norm_unit] at hd
  have hh := defectOffset_le h
  simp only [rowSite] at hd ⊢
  have hel : euclNorm ((2 • defectBase h + defectOffset h) -
      (2 • r.2.1 + unitStep r.2.2)) ≤ 2 * (euclNorm (defectBase h - r.2.1) + 2) := by
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left hel (Nat.cast_nonneg g.side)]

theorem root_place_le {g : StepGrid} (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) ≤ g.side * (euclNorm (e.1 - f.1) + 2) := by
  simpa [defectBase, rowSite] using
    defect_place_le hg (Sum.inl ((0 : Fin 2), e)) ((0 : Fin 2), f)

open Classical in
theorem planeBall_mem {a z : Lattice} {r : ℝ} (h : euclNorm (z - a) ≤ r) :
    z ∈ planeBall a r := by
  unfold planeBall
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, h⟩
  · intro i
    have hh := (coord_abs_le (z - a) i).trans (h.trans (Nat.le_ceil _))
    have hl : -(⌈r⌉₊ : ℝ) ≤ (z i : ℝ) - a i := by
      simp only [Pi.sub_apply, Int.cast_sub] at hh
      exact (abs_le.mp hh).1
    push_cast
    exact_mod_cast (show (a i : ℝ) - ⌈r⌉₊ ≤ z i by linarith)
  · intro i
    have hh := (coord_abs_le (z - a) i).trans (h.trans (Nat.le_ceil _))
    simp only [Pi.sub_apply, Int.cast_sub] at hh
    exact_mod_cast (show (z i : ℝ) ≤ a i + ⌈r⌉₊ by linarith [(abs_le.mp hh).2])

theorem wide_proj_mem {G' : Type} [AddCommGroup G'] (T' : Periods G') (g : StepGrid)
    {o : G'} {a z : Lattice} {M : ℕ} (ha : T'.proj a = o)
    (hz : euclNorm (z - a) ≤ (M : ℝ) / g.side + 3) :
    T'.proj z ∈ wide g T' M 1 {o} := by
  classical
  let y := z + (T'.lift o - a)
  have hy : T'.proj y = T'.proj z := by simp [y, ha, T'.proj_lift]
  have hd : y - T'.lift o = z - a := by dsimp [y]; abel
  unfold wide
  refine Finset.mem_biUnion.mpr ⟨o, Finset.mem_singleton_self _, ?_⟩
  refine Finset.mem_image.mpr ⟨y, ?_, hy⟩
  apply planeBall_mem
  rw [hd, one_mul]
  exact hz

theorem projected_bond_mem {G' : Type} [AddCommGroup G'] (T' : Periods G') (g : StepGrid)
    {o : G'} {a : Lattice} {M : ℕ} (ha : T'.proj a = o) (e : EdgeOf Lattice)
    (he : euclNorm (e.1 - a) + 1 ≤ (M : ℝ) / g.side + 3) :
    (T'.proj e.1, e.2) ∈ T'.bondsIn (wide g T' M 1 {o}) := by
  classical
  unfold Periods.bondsIn
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨wide_proj_mem T' g ha (by linarith), Finset.mem_univ _⟩, ?_⟩
  have ht : T'.tip (T'.proj e.1, e.2) = T'.proj (e.1 + unitStep e.2) := by
    simp [Periods.tip, Periods.step]
  rw [ht]
  apply wide_proj_mem T' g ha
  have h := euclNorm_add_le (e.1 - a) (unitStep e.2)
  rw [norm_unit] at h
  exact (show euclNorm (e.1 + unitStep e.2 - a) ≤ _ by
    convert h using 2
    abel).trans he

end SigmaModel.BondTerms
