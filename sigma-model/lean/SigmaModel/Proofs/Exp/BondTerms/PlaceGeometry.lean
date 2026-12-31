module

public import SigmaModel.Proofs.Exp.BondTerms.OtherInvariant
public import SigmaModel.Proofs.Exp.BondTerms.Support

/-!
# Distances to the marks of an unassigned bond (L1352, L1407–L1416)
For BondTermsSmall.
-/

public section

namespace SigmaModel.BondTerms

open ObsTorus
open scoped Matrix

variable {G : Type} [AddCommGroup G] (T : Periods G)

theorem place_le_lift (a b p : Lattice) (hp : T.proj p = 0) :
    T.placeDist a b ≤ euclNorm (a - b + 2 • p) / 2 := by
  apply ciInf_le (f := fun z : {z : Lattice // T.proj z = 0} =>
    euclNorm (a - b + 2 • (z : Lattice)) / 2)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact div_nonneg (euclNorm_nonneg _) (by norm_num)⟩
    ⟨p, hp⟩

private def normSq (z : Lattice) : ℕ := (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2

private theorem normSq_eq (z : Lattice) : euclNorm z = √(normSq z : ℝ) := by
  simp [euclNorm, normSq, Nat.cast_natAbs, Int.cast_abs, sq_abs]

theorem place_attains (a b : Lattice) :
    ∃ p : Lattice, T.proj p = 0 ∧ T.placeDist a b = euclNorm (a - b + 2 • p) / 2 := by
  classical
  let I := {z : Lattice // T.proj z = 0}
  let z₀ : I := ⟨0, map_zero _⟩
  let _ : Nonempty I := ⟨z₀⟩
  have hex : ∃ m : ℕ, ∃ z : I, normSq (a - b + 2 • z.val) = m :=
    ⟨_, z₀, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  refine ⟨z.val, z.property, le_antisymm (place_le_lift T a b z.val z.property) ?_⟩
  change euclNorm (a - b + 2 • z.val) / 2 ≤
    ⨅ w : I, euclNorm (a - b + 2 • w.val) / 2
  apply le_ciInf
  intro w
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [normSq_eq, normSq_eq]
  apply Real.sqrt_le_sqrt
  have h := Nat.find_min' hex ⟨w, rfl⟩
  rw [← hz] at h
  exact_mod_cast h

theorem place_triangle (a b c : Lattice) :
    T.placeDist a c ≤ T.placeDist a b + T.placeDist b c := by
  obtain ⟨p, hp, h₁⟩ := place_attains T a b
  obtain ⟨q, hq, h₂⟩ := place_attains T b c
  rw [h₁, h₂]
  apply (place_le_lift T a c (p + q) (by rw [map_add, hp, hq, add_zero])).trans
  have he : a - c + 2 • (p + q) = (a - b + 2 • p) + (b - c + 2 • q) := by
    rw [smul_add]
    abel
  rw [he]
  linarith [euclNorm_add_le (a - b + 2 • p) (b - c + 2 • q)]

theorem place_compare (a b a' b' p q : Lattice) (hp : T.proj p = 0) (hq : T.proj q = 0)
    (ha : a' = a + 2 • p) (hb : b' = b + 2 • q) :
    T.placeDist a b ≤ placeDist a' b' := by
  apply (place_le_lift T a b (p - q) (by rw [map_sub, hp, hq, sub_self])).trans
  rw [placeDist, ha, hb, smul_sub]
  have he : a - b + (2 • p - 2 • q) = a + 2 • p - (b + 2 • q) := by abel
  rw [he]

variable {G' : Type} [AddCommGroup G'] (T' : Periods G') {g : StepGrid}

private theorem coarse_place_lift (hc : T.IsCoarse g T') (e : EdgeOf Lattice) :
    ∃ p : Lattice, T.proj p = 0 ∧
      g.coarsePlace e = g.coarsePlace (T'.lift (T'.proj e.1), e.2) + 2 • p := by
  let Z := e.1 - T'.lift (T'.proj e.1)
  have hZ : T'.proj Z = 0 := by simp [Z, map_sub, T'.proj_lift]
  refine ⟨g.mat *ᵥ Z, (hc _).mpr ⟨Z, hZ, rfl⟩, ?_⟩
  have he : e = (Z + T'.lift (T'.proj e.1), e.2) := by
    apply Prod.ext
    · simp [Z]
    · rfl
  calc
    _ = g.coarsePlace (Z + T'.lift (T'.proj e.1), e.2) := congrArg g.coarsePlace he
    _ = _ := by
      rw [coarse_shift g Z (T'.lift (T'.proj e.1), e.2), Matrix.mulVec_smul]
      abel

theorem coarse_place_project_le (hc : T.IsCoarse g T') (e f : EdgeOf Lattice) :
    T.placeDist (g.coarsePlace (T'.lift (T'.proj e.1), e.2))
      (g.coarsePlace (T'.lift (T'.proj f.1), f.2)) ≤
        placeDist (g.coarsePlace e) (g.coarsePlace f) := by
  obtain ⟨p, hp, he⟩ := coarse_place_lift T T' hc e
  obtain ⟨q, hq, hf⟩ := coarse_place_lift T T' hc f
  exact place_compare T _ _ _ _ p q hp hq he hf

theorem coarse_site_project_le (hc : T.IsCoarse g T') (e : EdgeOf Lattice) (x : Lattice) :
    T.placeDist (g.coarsePlace (T'.lift (T'.proj e.1), e.2)) (T.sitePlace (T.proj x)) ≤
      placeDist (g.coarsePlace e) (2 • x) := by
  obtain ⟨p, hp, he⟩ := coarse_place_lift T T' hc e
  let q := x - T.lift (T.proj x)
  have hq : T.proj q = 0 := by simp [q, map_sub, T.proj_lift]
  apply place_compare T _ _ _ _ p q hp hq he
  change 2 • x = 2 • T.lift (T.proj x) + 2 • q
  dsimp [q]
  rw [← smul_add]
  congr 1
  abel

theorem coarse_place_upper (hg : g.IsLawful) (e f : EdgeOf Lattice) :
    placeDist (g.coarsePlace e) (g.coarsePlace f) ≤
      euclNorm (g.mat *ᵥ e.1 - g.mat *ᵥ f.1) + 3 * g.side := by
  rw [coarsePlace_form, coarsePlace_form, placeDist]
  linarith [double_offset_le (g.mat *ᵥ e.1) (g.mat *ᵥ f.1)
      (g.twiceCentre + g.mat *ᵥ unitStep e.2) (g.twiceCentre + g.mat *ᵥ unitStep f.2),
    coarse_offset_le hg e.2, coarse_offset_le hg f.2]

theorem coarse_site_upper (hg : g.IsLawful) (e : EdgeOf Lattice) (x : Lattice) :
    placeDist (g.coarsePlace e) (2 • x) ≤ euclNorm (g.mat *ᵥ e.1 - x) + 2 * g.side := by
  rw [coarsePlace_form, placeDist]
  have h := double_offset_le (g.mat *ᵥ e.1) x
    (g.twiceCentre + g.mat *ᵥ unitStep e.2) 0
  simp only [add_zero, show euclNorm (0 : Lattice) = 0 by simp [euclNorm]] at h
  have h' := coarse_offset_le hg e.2
  have hl : (0 : ℝ) ≤ g.side := Nat.cast_nonneg _
  -- Keep the Euclidean norms in the two bounds.
  change euclNorm (2 • (g.mat *ᵥ e.1) + (g.twiceCentre + g.mat *ᵥ unitStep e.2) - 2 • x) / 2 ≤ _
  linarith

end SigmaModel.BondTerms
