module

public import SigmaModel.Statements.Cluster.Grid
public import Mathlib.Tactic.FinCases

/-!
# ScreenGridCells
Grid lines and the separated cell interiors of L6083 and L6143–L6151,
with the box from L6153 and the closed-cell corners used in L6177.
-/

public section

namespace SigmaModel

private theorem centered_mod_zero {a S : ℕ} [NeZero (a * S)] (u : ZMod (a * S)) :
    u.valMinAbs % (S : ℤ) = 0 ↔ u.val % S = 0 := by
  rw [ZMod.valMinAbs_def_pos]
  have hz : ((a * S : ℕ) : ℤ) % (S : ℤ) = 0 := by simp [Nat.cast_mul]
  split_ifs
  · exact_mod_cast (Iff.rfl : u.val % S = 0 ↔ u.val % S = 0)
  · rw [Int.sub_emod, hz, sub_zero, Int.emod_emod]
    exact_mod_cast (Iff.rfl : u.val % S = 0 ↔ u.val % S = 0)

private theorem square_mem_iff {t w ℓ : ℕ} [NeZero t] [NeZero w]
    (o x : Site t w) (ht : ℓ ≤ t) (hw : ℓ ≤ w) :
    x ∈ square o ℓ ↔ (x.1 - o.1).val < ℓ ∧ (x.2 - o.2).val < ℓ := by
  constructor
  · intro hx
    obtain ⟨⟨i, j⟩, hm, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hi hj
    simpa [ZMod.val_natCast_of_lt (hi.trans_le ht), ZMod.val_natCast_of_lt (hj.trans_le hw)]
      using And.intro hi hj
  · rintro ⟨hi, hj⟩
    refine Finset.mem_image.mpr ⟨((x.1 - o.1).val, (x.2 - o.2).val), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩
    · exact Prod.ext (by simp) (by simp)

private theorem square_card {t w ℓ : ℕ} (o : Site t w) (ht : ℓ ≤ t) (hw : ℓ ≤ w) :
    (square o ℓ).card = ℓ ^ 2 := by
  unfold square
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, pow_two]
  intro i hi j hj h
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_product.mp hi
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_product.mp hj
  simp only [Finset.mem_range] at hi₁ hi₂ hj₁ hj₂
  apply Prod.ext
  · have e := add_left_cancel (congrArg Prod.fst h)
    simpa only [ZMod.val_natCast_of_lt (hi₁.trans_le ht),
      ZMod.val_natCast_of_lt (hj₁.trans_le ht)] using congrArg ZMod.val e
  · have e := add_left_cancel (congrArg Prod.snd h)
    simpa only [ZMod.val_natCast_of_lt (hi₂.trans_le hw),
      ZMod.val_natCast_of_lt (hj₂.trans_le hw)] using congrArg ZMod.val e

private theorem coord_mem_iff {a S : ℕ} [NeZero a] [NeZero (a * S)] (hS : 0 < S)
    (u : ZMod (a * S)) (v : ZMod a) :
    (u - ((S * v.val : ℕ) + 1 : ZMod (a * S))).val < S - 1 ↔
      u.val / S = v.val ∧ u.val % S ≠ 0 := by
  have hv : S * (v.val + 1) ≤ a * S := by
    rw [Nat.mul_comm a S]
    exact Nat.mul_le_mul_left S (Nat.succ_le_of_lt (ZMod.val_lt v))
  rw [Nat.mul_add, Nat.mul_one] at hv
  constructor
  · intro hk
    let k := (u - ((S * v.val : ℕ) + 1 : ZMod (a * S))).val
    have hcast : u = ((S * v.val + (k + 1) : ℕ) : ZMod (a * S)) := by
      push_cast
      dsimp only [k]
      rw [ZMod.natCast_zmod_val]
      push_cast
      abel
    change k < S - 1 at hk
    have hu : u.val = S * v.val + (k + 1) := by
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    rw [hu, Nat.mul_add_div hS, Nat.mul_add_mod]
    simp [Nat.div_eq_of_lt (show k + 1 < S by omega),
      Nat.mod_eq_of_lt (show k + 1 < S by omega)]
  · rintro ⟨hd, hr⟩
    let k := u.val % S - 1
    have hk : k < S - 1 := by have := Nat.mod_lt u.val hS; dsimp [k]; omega
    have he : u.val = S * v.val + (k + 1) := by
      have hdecomp := Nat.mod_add_div u.val S
      rw [hd] at hdecomp
      dsimp [k]
      omega
    have hu : u = ((S * v.val + (k + 1) : ℕ) : ZMod (a * S)) := by
      rw [← he, ZMod.natCast_zmod_val]
    rw [hu]
    push_cast
    have hdiff : ((S * v.val : ℕ) : ZMod (a * S)) + (↑k + 1) -
        (↑(S * v.val) + 1) = ↑k := by abel
    push_cast at hdiff
    rw [hdiff, ZMod.val_natCast_of_lt (by omega)]
    exact hk

private theorem cell_mem_iff {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S)
    (o x : Site (a * S) (b * S)) (v : Site a b) :
    x ∈ screenCellInterior o S v ↔
      (x.1 - o.1).val / S = v.1.val ∧ (x.1 - o.1).val % S ≠ 0 ∧
      (x.2 - o.2).val / S = v.2.val ∧ (x.2 - o.2).val % S ≠ 0 := by
  have ht : S - 1 ≤ a * S :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left S (NeZero.pos a))
  have hw : S - 1 ≤ b * S :=
    (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left S (NeZero.pos b))
  rw [screenCellInterior, square_mem_iff _ _ ht hw]
  change (x.1 - (o.1 + ↑(S * v.1.val) + 1)).val < S - 1 ∧
      (x.2 - (o.2 + ↑(S * v.2.val) + 1)).val < S - 1 ↔ _
  simp only [add_assoc, sub_add_eq_sub_sub]
  rw [← sub_add_eq_sub_sub (x.1 - o.1), ← sub_add_eq_sub_sub (x.2 - o.2),
    coord_mem_iff hS, coord_mem_iff hS]
  tauto

private theorem coord_owner_val {a S : ℕ} [NeZero (a * S)] (hS : 0 < S)
    (u : ZMod (a * S)) : ((u.val / S : ℕ) : ZMod a).val = u.val / S :=
  ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul hS).mpr (ZMod.val_lt u))

private theorem coord_step_div {a S : ℕ} [NeZero (a * S)] (hS : 0 < S)
    (u : ZMod (a * S)) (hi : (u + 1).val % S ≠ 0) :
    (u + 1).val / S = u.val / S := by
  let q := u.val / S
  let r := u.val % S
  have hr : r < S := Nat.mod_lt _ hS
  have hu : u.val + 1 = S * q + (r + 1) := by
    have := Nat.mod_add_div u.val S
    dsimp only [q, r]
    omega
  have hv : (u + 1).val = (u.val + 1) % (a * S) := by
    have e : u + 1 = ((u.val + 1 : ℕ) : ZMod (a * S)) := by simp
    rw [e, ZMod.val_natCast]
  have hd : S ∣ a * S := ⟨a, Nat.mul_comm a S⟩
  have hr' : r + 1 < S := by
    rw [hv, Nat.mod_mod_of_dvd _ hd, hu, Nat.mul_add_mod] at hi
    by_contra! h
    have he : r + 1 = S := by omega
    exact hi (by rw [he, Nat.mod_self])
  have hq : S * (q + 1) ≤ a * S := by
    rw [Nat.mul_comm a S]
    exact Nat.mul_le_mul_left S
      (Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hS).mpr (ZMod.val_lt u)))
  rw [Nat.mul_add, Nat.mul_one] at hq
  rw [hv, Nat.mod_eq_of_lt (by omega), hu, Nat.mul_add_div hS,
    Nat.div_eq_of_lt hr', add_zero]

private theorem corner_coord_dist {a S : ℕ} [NeZero a] [NeZero (a * S)] (hS : 0 < S)
    (ha : 40 ≤ a) (u : ZMod (a * S)) (δ : ℕ) (hδ : δ ≤ 1) :
    (u - ((S * (((u.val / S : ℕ) : ZMod a) + (δ : ZMod a)).val : ℕ) :
      ZMod (a * S))).valMinAbs.natAbs ≤ S := by
  have hv : ((S * (((u.val / S : ℕ) : ZMod a) + (δ : ZMod a)).val : ℕ) :
      ZMod (a * S)) = (S * (u.val / S + δ) : ℕ) := by
    rw [← Nat.cast_add, ZMod.val_natCast, ← Nat.mul_mod_mul_left, Nat.mul_comm S a,
      ZMod.natCast_mod]
  rw [hv]
  let d : ℤ := (u.val % S : ℤ) - (S : ℤ) * (δ : ℤ)
  have hd : (d : ZMod (a * S)) = u - (S * (u.val / S + δ) : ℕ) := by
    have he := congrArg (fun m : ℕ => (m : ZMod (a * S))) (Nat.mod_add_div u.val S)
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at he
    dsimp only [d]
    simp only [← Int.natCast_emod, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_add]
    linear_combination he
  have hmul : (S : ℤ) * (δ : ℤ) ≤ S := by
    simpa using mul_le_mul_of_nonneg_left (show (δ : ℤ) ≤ 1 by exact_mod_cast hδ)
      (Int.natCast_nonneg S)
  have hlarge : 2 * S < a * S := Nat.mul_lt_mul_of_pos_right (by omega) hS
  have hr := Nat.mod_lt u.val hS
  have hlo : -(S : ℤ) ≤ d := by dsimp [d]; omega
  have hhi : d ≤ (S : ℤ) := by
    have hnonneg : 0 ≤ (S : ℤ) * (δ : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    dsimp only [d]
    omega
  rw [(ZMod.valMinAbs_spec _ d).mpr ⟨hd.symm, by constructor <;> omega⟩]
  omega

private theorem corners_near {a b S : ℕ} [NeZero a] [NeZero b]
    [NeZero (a * S)] [NeZero (b * S)] (hS : 0 < S) (ha : 40 ≤ a) (hb : 40 ≤ b)
    (o x : Site (a * S) (b * S)) (v : Site a b)
    (hv : v ∈ screenCorners (screenOwner a b o S x)) :
    siteMaxDist x (screenVertex o S v) ≤ S := by
  let c := screenOwner a b o S x
  have h (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
      siteMaxDist x (screenVertex o S (c + ((i : ZMod a), (j : ZMod b)))) ≤ S := by
    unfold siteMaxDist
    apply max_le
    · simpa only [c, screenVertex, screenOwner, Prod.fst_add, sub_add_eq_sub_sub] using
        corner_coord_dist hS ha (x.1 - o.1) i hi
    · simpa only [c, screenVertex, screenOwner, Prod.snd_add, sub_add_eq_sub_sub] using
        corner_coord_dist hS hb (x.2 - o.2) j hj
  change v ∈ screenCorners c at hv
  simp only [screenCorners, Finset.mem_insert, Finset.mem_singleton] at hv
  have hz : ((0 : ZMod a), (0 : ZMod b)) = (0 : Site a b) := rfl
  rcases hv with rfl | rfl | rfl | rfl
  · simpa only [Nat.cast_zero, hz, add_zero] using h 0 0 (Nat.zero_le _) (Nat.zero_le _)
  · simpa only [Nat.cast_zero, Nat.cast_one] using h 1 0 le_rfl (Nat.zero_le _)
  · simpa only [Nat.cast_zero, Nat.cast_one] using h 0 1 (Nat.zero_le _) le_rfl
  · simpa only [Nat.cast_one] using h 1 1 le_rfl le_rfl

theorem ScreenGridCells.proof : ScreenGridCells.Stmt := by
  intro a b t w S _ _ _ _ h o
  obtain ⟨hS, ha, hb, rfl, rfl⟩ := h
  dsimp only
  have hgrid (x : Site (a * S) (b * S)) :
      x ∉ screenGrid o S Finset.univ ↔
        (x.1 - o.1).val % S ≠ 0 ∧ (x.2 - o.2).val % S ≠ 0 := by
    simp only [screenGrid, Finset.mem_filter, Finset.mem_univ, true_and, onScreenGrid,
      centered_mod_zero, not_or]
  have howner (x : Site (a * S) (b * S)) (v : Site a b)
      (hx : x ∈ screenCellInterior o S v) : v = screenOwner a b o S x := by
    obtain ⟨he, _, hf, _⟩ := (cell_mem_iff hS o x v).mp hx
    exact Prod.ext (ZMod.val_injective _ ((coord_owner_val hS _).trans he).symm)
      (ZMod.val_injective _ ((coord_owner_val hS _).trans hf).symm)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hgrid]
    constructor
    · rintro ⟨hx, hy⟩
      refine ⟨screenOwner a b o S x, (cell_mem_iff hS _ _ _).mpr ?_, howner x⟩
      exact ⟨(coord_owner_val hS _).symm, hx, (coord_owner_val hS _).symm, hy⟩
    · rintro ⟨v, hv, _⟩
      obtain ⟨_, hx, _, hy⟩ := (cell_mem_iff hS o x v).mp hv
      exact ⟨hx, hy⟩
  · intro v z hvz
    exact Finset.disjoint_left.mpr fun {_} hx hz => hvz ((howner _ v hx).trans (howner _ z hz).symm)
  · intro v z hvz x hx i hz
    have hv := (cell_mem_iff hS o x v).mp hx
    have hz' := (cell_mem_iff hS o _ z).mp hz
    apply hvz
    have hxy (u : ZMod (a * S)) (c : ZMod (a * S)) : u + 1 - c = (u - c) + 1 := by
      abel
    have hyx (u : ZMod (b * S)) (c : ZMod (b * S)) : u + 1 - c = (u - c) + 1 := by
      abel
    fin_cases i
    · change ((x.1 + 1) - o.1).val / S = z.1.val ∧
        ((x.1 + 1) - o.1).val % S ≠ 0 ∧ _ at hz'
      rw [hxy] at hz'
      exact Prod.ext (ZMod.val_injective _
        (hv.1.symm.trans ((coord_step_div hS _ hz'.2.1).symm.trans hz'.1)))
        (ZMod.val_injective _ (hv.2.2.1.symm.trans (by simpa [step] using hz'.2.2.1)))
    · change _ ∧ _ ∧ ((x.2 + 1) - o.2).val / S = z.2.val ∧
        ((x.2 + 1) - o.2).val % S ≠ 0 at hz'
      rw [hyx] at hz'
      exact Prod.ext (ZMod.val_injective _ (hv.1.symm.trans (by simpa [step] using hz'.1)))
        (ZMod.val_injective _
          (hv.2.2.1.symm.trans ((coord_step_div hS _ hz'.2.2.2).symm.trans hz'.2.2.1)))
  · intro v
    exact square_card _ (Nat.mul_le_mul_right S (by omega)) (Nat.mul_le_mul_right S (by omega))
  · exact corners_near hS ha hb o

end SigmaModel
