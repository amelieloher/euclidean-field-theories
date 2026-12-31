module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-! # MarkedJet: counting sites near marks (L1566–L1576) -/

public section

namespace SigmaModel.MarkedJets

open ObsTorus
open scoped Matrix

variable {G : Type} [AddCommGroup G] (T : Periods G)

/-- Count places with a fixed tag. Distinct such places have distinct representatives modulo
twice the fine periods. -/
theorem near_place_card {I : Type} (S : Finset I) (f : I → Lattice)
    (b : Lattice) (r : ℝ)
    (hinj : ∀ i j z, T.proj z = 0 → f i - f j = 2 • z → i = j) :
    ((S.filter fun i => T.placeDist (f i) b ≤ r).card : ℝ) ≤
      (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  classical
  let U := S.filter fun i => T.placeDist (f i) b ≤ r
  let N := ⌈2 * r + 2⌉₊
  let box : Finset Lattice := Finset.Icc (fun _ => -(N : ℤ)) (fun _ => (N : ℤ))
  have hw (i : U) : ∃ z : Lattice, T.proj z = 0 ∧
      euclNorm (f i - b + 2 • z) / 2 < r + 1 := by
    have hi : T.placeDist (f i) b ≤ r := (Finset.mem_filter.mp i.2).2
    have hn : Nonempty {z : Lattice // T.proj z = 0} := ⟨⟨0, map_zero _⟩⟩
    have ht : T.placeDist (f i) b < r + 1 := hi.trans_lt (by linarith)
    unfold Periods.placeDist at ht
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt ht
    exact ⟨z, z.2, hz⟩
  choose z hz hdist using hw
  let v (i : U) : Lattice := f i - b + 2 • z i
  have hv (i : U) : v i ∈ box := by
    apply Finset.mem_Icc.mpr
    have hn : (2 * r + 2) ≤ (N : ℝ) := Nat.le_ceil _
    have h (μ : Fin 2) : |((v i μ : ℤ) : ℝ)| ≤ (N : ℝ) := by
      have h₁ := coord_abs_le (v i) μ
      have h₂ := hdist i
      change euclNorm (v i) / 2 < r + 1 at h₂
      linarith
    exact ⟨fun μ => by exact_mod_cast (abs_le.mp (h μ)).1,
      fun μ => by exact_mod_cast (abs_le.mp (h μ)).2⟩
  have hin : Function.Injective v := by
    intro i j hij
    apply Subtype.ext
    apply hinj i j (z j - z i) (by simp [hz])
    calc
      f i - f j = v i - v j + 2 • (z j - z i) := by
        simp only [v, smul_sub]
        abel
      _ = _ := by rw [hij, sub_self, zero_add]
  have hcard : U.card ≤ box.card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective (fun i : U => (⟨v i, hv i⟩ : box))
        (fun i j h => hin (congrArg Subtype.val h))
  have hbox : box.card = (2 * N + 1) ^ 2 := by
    simp [box, Pi.card_Icc, Int.card_Icc]
    omega
  change (U.card : ℝ) ≤ (2 * (N : ℝ) + 1) ^ 2
  rw [hbox] at hcard
  exact_mod_cast hcard

theorem near_union_card {I J : Type} (S : Finset I) (m : Finset J)
    (f : I → Lattice) (g : J → Lattice) (r : ℝ)
    (hinj : ∀ i j z, T.proj z = 0 → f i - f j = 2 • z → i = j) :
    ((S.filter fun i => ∃ k ∈ m, T.placeDist (f i) (g k) ≤ r).card : ℝ) ≤
      (m.card : ℝ) * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  classical
  have heq : (S.filter fun i => ∃ k ∈ m, T.placeDist (f i) (g k) ≤ r) =
      m.biUnion fun k => S.filter fun i => T.placeDist (f i) (g k) ≤ r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    tauto
  rw [heq]
  calc
    _ ≤ ∑ k ∈ m, ((S.filter fun i => T.placeDist (f i) (g k) ≤ r).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ m, (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun k _ => near_place_card T S f (g k) r hinj
    _ = _ := by simp

theorem tagged_place_injective {I : Type} (f : I → Lattice) (a : Lattice)
    (hinj : Function.Injective fun i => T.proj (f i)) (i j : I) (z : Lattice)
    (hz : T.proj z = 0) (h : (2 • f i + a) - (2 • f j + a) = 2 • z) :
    i = j := by
  have he : f i - f j = z := by
    ext μ
    have hh := congrFun h μ
    simp only [Pi.sub_apply, Pi.add_apply, two_smul] at hh ⊢
    omega
  apply hinj
  have hp := congrArg T.proj he
  rw [map_sub, hz] at hp
  exact sub_eq_zero.mp hp

variable {G' : Type} [AddCommGroup G'] (T' : Periods G') (g : StepGrid)

theorem block_base_injective (hg : g.IsLawful) (hT : T.IsCoarse g T') :
    Function.Injective fun Y => T.proj (g.mat *ᵥ T'.lift Y) := by
  intro Y Z h
  change T.proj (g.mat *ᵥ T'.lift Y) = T.proj (g.mat *ᵥ T'.lift Z) at h
  have hz : T.proj (g.mat *ᵥ (T'.lift Y - T'.lift Z)) = 0 := by
    rw [Matrix.mulVec_sub, map_sub, h, sub_self]
  obtain ⟨w, hw, he⟩ := (hT _).mp hz
  have hdiff := gridMap_injective hg he
  have hp := congrArg T'.proj hdiff
  rw [map_sub, T'.proj_lift, T'.proj_lift, hw] at hp
  exact sub_eq_zero.mp hp

theorem block_place_injective (hg : g.IsLawful) (hT : T.IsCoarse g T')
    (Y Z : G') (z : Lattice) (hz : T.proj z = 0)
    (h : g.blockPlace (T'.lift Y) - g.blockPlace (T'.lift Z) = 2 • z) : Y = Z := by
  apply tagged_place_injective T (fun Y => g.mat *ᵥ T'.lift Y) g.twiceCentre
    (block_base_injective T T' g hg hT) Y Z z hz
  have he (Y : G') : g.blockPlace (T'.lift Y) =
      2 • (g.mat *ᵥ T'.lift Y) + g.twiceCentre := by
    ext μ
    simp [StepGrid.blockPlace, two_smul, Pi.add_apply, two_mul, add_comm]
  rw [← he, ← he]
  exact h

theorem tagged_union_card {I J K : Type} [Fintype J] (S : Finset (I × J))
    (m : Finset K) (f : J → I → Lattice) (g : K → Lattice) (r : ℝ)
    (hinj : ∀ j i i' z, T.proj z = 0 → f j i - f j i' = 2 • z → i = i') :
    ((S.filter fun i => ∃ k ∈ m, T.placeDist (f i.2 i.1) (g k) ≤ r).card : ℝ) ≤
      (Fintype.card J : ℝ) * (m.card : ℝ) * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  classical
  let P (j : J) := (S.filter fun i => i.2 = j).image Prod.fst
  let U (j : J) := (P j).filter fun i => ∃ k ∈ m, T.placeDist (f j i) (g k) ≤ r
  have hsub : (S.filter fun i => ∃ k ∈ m, T.placeDist (f i.2 i.1) (g k) ≤ r) ⊆
      Finset.univ.biUnion (fun j => (U j).image fun i => (i, j)) := by
    intro i hi
    obtain ⟨hiS, hiN⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_biUnion.mpr
    refine ⟨i.2, Finset.mem_univ _, Finset.mem_image.mpr ⟨i.1, ?_, Prod.eta i⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨hiS, rfl⟩, rfl⟩, hiN⟩
  calc
    _ ≤ ((Finset.univ.biUnion (fun j => (U j).image fun i => (i, j))).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ j : J, (((U j).image fun i => (i, j)).card : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ j : J, ((U j).card : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast Finset.card_image_le
    _ ≤ ∑ _ : J, (m.card : ℝ) * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum fun j _ => near_union_card T (P j) m (f j) g r (hinj j)
    _ = _ := by simp [mul_assoc]

open Classical in
theorem block_near_card (hg : g.IsLawful) (hT : T.IsCoarse g T')
    (S : Finset G') (m : Finset (Mark G G')) (r : ℝ) :
    ((S.filter fun Y => IsNear g T T' m r (g.blockPlace (T'.lift Y))).card : ℝ) ≤
      m.card * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  simpa [IsNear] using
    near_union_card T S m (fun Y => g.blockPlace (T'.lift Y)) (markPlace g T T') r
      (block_place_injective T T' g hg hT)

open Classical in
theorem fine_bond_near_card (S : Finset (EdgeOf G)) (m : Finset (Mark G G')) (r : ℝ) :
    ((S.filter fun e => IsNear g T T' m r (T.bondPlace e)).card : ℝ) ≤
      2 * m.card * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  have he (μ : Fin 2) (i : G) :
      T.bondPlace (i, μ) = 2 • T.lift i + unitStep μ := by
    ext ν
    simp [Periods.bondPlace, edgePlace, two_smul, Pi.add_apply, two_mul]
  have hinj (μ : Fin 2) (i j : G) (z : Lattice) (hz : T.proj z = 0)
      (h : T.bondPlace (i, μ) - T.bondPlace (j, μ) = 2 • z) : i = j := by
    apply tagged_place_injective T T.lift (unitStep μ)
      (fun a b h => by simpa [T.proj_lift] using h) i j z hz
    rwa [← he, ← he]
  simpa [Fintype.card_fin, IsNear] using
    tagged_union_card T S m (fun μ i => T.bondPlace (i, μ)) (markPlace g T T') r hinj

open Classical in
theorem coarse_bond_near_card (hg : g.IsLawful) (hT : T.IsCoarse g T')
    (S : Finset (EdgeOf G')) (m : Finset (Mark G G')) (r : ℝ) :
    ((S.filter fun e => IsNear g T T' m r (g.coarsePlace (T'.lift e.1, e.2))).card : ℝ) ≤
      2 * m.card * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  have he (μ : Fin 2) (Y : G') :
      g.coarsePlace (T'.lift Y, μ) =
        2 • (g.mat *ᵥ T'.lift Y) + (g.twiceCentre + g.mat *ᵥ unitStep μ) := by
    have h : edgePlace (T'.lift Y, μ) = 2 • T'.lift Y + unitStep μ := by
      ext ν
      simp [edgePlace, two_smul, Pi.add_apply, two_mul]
    change g.twiceCentre + g.mat *ᵥ edgePlace (T'.lift Y, μ) = _
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  have hinj (μ : Fin 2) (i j : G') (z : Lattice) (hz : T.proj z = 0)
      (h : g.coarsePlace (T'.lift i, μ) - g.coarsePlace (T'.lift j, μ) = 2 • z) : i = j := by
    apply tagged_place_injective T (fun Y => g.mat *ᵥ T'.lift Y)
      (g.twiceCentre + g.mat *ᵥ unitStep μ) (block_base_injective T T' g hg hT) i j z hz
    rwa [← he, ← he]
  simpa [Fintype.card_fin, IsNear] using
    tagged_union_card T S m (fun μ i => g.coarsePlace (T'.lift i, μ))
      (markPlace g T T') r hinj

open Classical in
theorem plaquette_near_card (hg : g.IsLawful) (hT : T.IsCoarse g T')
    (S : Finset G') (m : Finset (Mark G G')) (r : ℝ) :
    ((S.filter fun Y => IsNear g T T' m r (g.plaquettePlace (T'.lift Y))).card : ℝ) ≤
      m.card * (2 * (⌈2 * r + 2⌉₊ : ℝ) + 1) ^ 2 := by
  have he (Y : G') :
      g.plaquettePlace (T'.lift Y) =
        2 • (g.mat *ᵥ T'.lift Y) + (g.twiceCentre + g.mat *ᵥ fun _ => 1) := by
    have h : (fun ν => 2 * T'.lift Y ν + 1) = 2 • T'.lift Y + (fun _ => 1) := by
      ext ν
      simp [two_smul, Pi.add_apply, two_mul]
    change g.twiceCentre + g.mat *ᵥ (fun ν => 2 * T'.lift Y ν + 1) = _
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul]
    abel
  have hinj (i j : G') (z : Lattice) (hz : T.proj z = 0)
      (h : g.plaquettePlace (T'.lift i) - g.plaquettePlace (T'.lift j) = 2 • z) : i = j := by
    apply tagged_place_injective T (fun Y => g.mat *ᵥ T'.lift Y)
      (g.twiceCentre + g.mat *ᵥ fun _ => 1) (block_base_injective T T' g hg hT) i j z hz
    rwa [← he, ← he]
  simpa [IsNear] using near_union_card T S m (fun Y => g.plaquettePlace (T'.lift Y))
    (markPlace g T T') r hinj

end SigmaModel.MarkedJets
