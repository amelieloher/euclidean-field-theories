module

public import Phi44.Proofs.S1011.Cov.ChainMoments

/-! Composition of the centered block averages in paper line 3065.
The nested-block geometry is adapted from `Phi44.Proofs.Foundations.S7.RefZ4.Compose`. -/

open scoped Matrix

namespace Phi44.Proofs

private theorem short_residue {n s : ℕ} [NeZero n] (hs : s ≤ n) (x : ZMod n) :
    2 * cdist x 0 < s ↔ ∃ z : ℤ, -(s : ℤ) < 2 * z ∧ 2 * z < s ∧ (z : ZMod n) = x := by
  simp only [cdist, sub_zero, zero_sub, mul_min, min_lt_iff]
  constructor
  · rintro (hx | hx)
    · exact ⟨x.val, by omega, by omega, by simp only [Int.cast_natCast, ZMod.natCast_zmod_val]⟩
    · exact ⟨-((-x).val : ℤ), by omega, by omega, by
        simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_neg]⟩
  · rintro ⟨z, hlo, hhi, rfl⟩
    have hs' : (s : ℤ) ≤ n := by exact_mod_cast hs
    by_cases hz : 0 ≤ z
    · left
      have hv : ↑(z : ZMod n).val = z :=
        (ZMod.val_intCast z).trans (Int.emod_eq_of_lt hz (by omega))
      omega
    · right
      rw [← Int.cast_neg]
      have hv : ↑((-z : ℤ) : ZMod n).val = -z :=
        (ZMod.val_intCast (-z)).trans (Int.emod_eq_of_lt (by omega) (by omega))
      omega

private theorem short_residue_unique {n s : ℕ} (hs : s ≤ n) {u v : ℤ}
    (hu₁ : -(s : ℤ) < 2 * u) (hu₂ : 2 * u < s)
    (hv₁ : -(s : ℤ) < 2 * v) (hv₂ : 2 * v < s)
    (h : (u : ZMod n) = v) : u = v := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub u v n).mp h
  have hs' : (s : ℤ) ≤ n := by exact_mod_cast hs
  have habs : (v - u).natAbs < n := by omega
  have hz : v - u = 0 := by
    by_contra hn
    have hle := Nat.le_of_dvd (show 0 < (v - u).natAbs by omega) (Int.natAbs_dvd_natAbs.mpr hd)
    omega
  omega

private def scaleResidue (a n : ℕ) : ZMod n →+ ZMod (a * n) :=
  ZMod.lift n ⟨{
    toFun := fun z : ℤ => ((a : ℤ) * z : ℤ)
    map_zero' := by simp
    map_add' := by intros; simp only [Int.cast_mul, Int.cast_add, mul_add]
  }, by
    change (((a : ℤ) * (n : ℤ) : ℤ) : ZMod (a * n)) = 0
    rw [← Int.natCast_mul, Int.cast_natCast, ZMod.natCast_self]⟩

private theorem scaleResidue_intCast (a n : ℕ) (z : ℤ) :
    scaleResidue a n (z : ZMod n) = (((a : ℤ) * z : ℤ) : ZMod (a * n)) :=
  ZMod.lift_coe _ _ _

private theorem scaleResidue_val {a n : ℕ} [NeZero n] (u : ZMod n) :
    scaleResidue a n u = ((u.val * a : ℕ) : ZMod (a * n)) := by
  rw [← ZMod.natCast_zmod_val u, ← Int.cast_natCast, scaleResidue_intCast]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ZMod.val_lt u), mul_comm]

private theorem centered_bounds {a b : ℕ} {p q : ℤ}
    (ha : (a : ℤ) = 2 * p + 1) (hb : (b : ℤ) = 2 * q + 1) :
    ((a * b : ℕ) : ℤ) = 2 * ((a : ℤ) * q + p) + 1 := by
  push_cast
  rw [hb]
  linear_combination ha

private theorem centered_combine {a b : ℕ} {p q d e : ℤ}
    (ha : (a : ℤ) = 2 * p + 1) (hb : (b : ℤ) = 2 * q + 1)
    (hd₁ : -(b : ℤ) < 2 * d) (hd₂ : 2 * d < b)
    (he₁ : -(a : ℤ) < 2 * e) (he₂ : 2 * e < a) :
    -((a * b : ℕ) : ℤ) < 2 * ((a : ℤ) * d + e) ∧
      2 * ((a : ℤ) * d + e) < ((a * b : ℕ) : ℤ) := by
  rw [centered_bounds ha hb]
  have hl := mul_le_mul_of_nonneg_left (show -q ≤ d by omega) (Int.natCast_nonneg a)
  have hr := mul_le_mul_of_nonneg_left (show d ≤ q by omega) (Int.natCast_nonneg a)
  rw [mul_neg] at hl
  omega

/-- Divide a wide centered offset into a coarse offset and a centered remainder. -/
private theorem centered_split {a b : ℕ} {p q z : ℤ} (ha₀ : 0 < (a : ℤ))
    (ha : (a : ℤ) = 2 * p + 1) (hb : (b : ℤ) = 2 * q + 1)
    (hz₁ : -((a * b : ℕ) : ℤ) < 2 * z) (hz₂ : 2 * z < ((a * b : ℕ) : ℤ)) :
    ∃ d e : ℤ, -(b : ℤ) < 2 * d ∧ 2 * d < b ∧ -(a : ℤ) < 2 * e ∧ 2 * e < a ∧
      (a : ℤ) * d + e = z := by
  let d := (z + p) / (a : ℤ)
  let r := (z + p) % (a : ℤ)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ ha₀.ne'
  have hr₁ : r < a := Int.emod_lt_of_pos _ ha₀
  have hd : (a : ℤ) * d + r = z + p := Int.mul_ediv_add_emod _ _
  rw [centered_bounds ha hb] at hz₁ hz₂
  have hlow : -q ≤ d := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show d ≤ -q - 1 by omega) ha₀.le
    rw [mul_sub, mul_neg, mul_one] at hh
    omega
  have hhigh : d ≤ q := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left (show q + 1 ≤ d by omega) ha₀.le
    rw [mul_add, mul_one] at hh
    omega
  exact ⟨d, r - p, by omega, by omega, by omega, by omega, by omega⟩

private theorem centered_split_unique {a : ℕ} {d e d' e' : ℤ} (ha : a ≠ 0)
    (he₁ : -(a : ℤ) < 2 * e) (he₂ : 2 * e < a)
    (he'₁ : -(a : ℤ) < 2 * e') (he'₂ : 2 * e' < a)
    (h : (a : ℤ) * d + e = (a : ℤ) * d' + e') : d = d' := by
  have hmod := congrArg (fun z : ℤ => (z : ZMod a)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    zero_add] at hmod
  have he := short_residue_unique (le_refl a) he₁ he₂ he'₁ he'₂ hmod
  rw [he, add_left_inj] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr ha) h

private theorem offset_iff {n s : ℕ} [NeZero n] (hs : s ≤ n) (x c : ZMod n) :
    2 * cdist x c < s ↔ ∃ z : ℤ, -(s : ℤ) < 2 * z ∧ 2 * z < s ∧
      (z : ZMod n) = x - c := by
  simpa only [cdist, sub_zero, zero_sub, neg_sub] using short_residue hs (x - c)

/-- In one coordinate, each point in a wide block has exactly one intermediate center. -/
private theorem nested_coordinate {a b n : ℕ} [NeZero a] [NeZero n] (ha : Odd a)
    (hb : Odd b) (hbn : b ≤ n) (x : ZMod (a * n)) (c : ZMod n) :
    (∀ u : ZMod n, 2 * cdist u c < b → 2 * cdist x (scaleResidue a n u) < a →
        2 * cdist x (scaleResidue a n c) < a * b) ∧
    (2 * cdist x (scaleResidue a n c) < a * b →
      ∃! u : ZMod n, 2 * cdist u c < b ∧ 2 * cdist x (scaleResidue a n u) < a) := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := hb
  have hp' : (a : ℤ) = 2 * (p : ℤ) + 1 := by exact_mod_cast hp
  have hq' : (b : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hq
  have han : a ≤ a * n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
  have habn : a * b ≤ a * n := Nat.mul_le_mul_left _ hbn
  have hcombine (u : ZMod n) {d e : ℤ}
      (hd : (d : ZMod n) = u - c)
      (he : (e : ZMod (a * n)) = x - scaleResidue a n u) :
      (((a : ℤ) * d + e : ℤ) : ZMod (a * n)) = x - scaleResidue a n c := by
    rw [Int.cast_add, ← scaleResidue_intCast, hd, he, map_sub]
    abel
  constructor
  · intro u hu hx
    obtain ⟨d, hd₁, hd₂, hd⟩ := (offset_iff hbn u c).mp hu
    obtain ⟨e, he₁, he₂, he⟩ := (offset_iff han x _).mp hx
    obtain ⟨hl, hr⟩ := centered_combine hp' hq' hd₁ hd₂ he₁ he₂
    exact (offset_iff habn x _).mpr ⟨_, hl, hr, hcombine u hd he⟩
  · intro hx
    obtain ⟨z, hz₁, hz₂, hz⟩ := (offset_iff habn x _).mp hx
    obtain ⟨d, e, hd₁, hd₂, he₁, he₂, hde⟩ :=
      centered_split (Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne a))) hp' hq' hz₁ hz₂
    let u : ZMod n := c + (d : ZMod n)
    have hdu : (d : ZMod n) = u - c := by dsimp only [u]; abel
    have heu : (e : ZMod (a * n)) = x - scaleResidue a n u := by
      rw [← hde, Int.cast_add, ← scaleResidue_intCast] at hz
      rw [show scaleResidue a n u = scaleResidue a n c + scaleResidue a n (d : ZMod n) by
        exact map_add _ _ _, eq_sub_iff_add_eq]
      calc
        _ = (scaleResidue a n (d : ZMod n) + (e : ZMod (a * n))) + scaleResidue a n c := by abel
        _ = x := by rw [hz, sub_add_cancel]
    refine ⟨u, ⟨(offset_iff hbn u c).mpr ⟨d, hd₁, hd₂, hdu⟩,
      (offset_iff han x _).mpr ⟨e, he₁, he₂, heu⟩⟩, ?_⟩
    rintro u' ⟨hu', hx'⟩
    obtain ⟨d', hd'₁, hd'₂, hd'⟩ := (offset_iff hbn u' c).mp hu'
    obtain ⟨e', he'₁, he'₂, he'⟩ := (offset_iff han x _).mp hx'
    obtain ⟨hl', hr'⟩ := centered_combine hp' hq' hd'₁ hd'₂ he'₁ he'₂
    have hz' := short_residue_unique habn hl' hr' hz₁ hz₂ ((hcombine u' hd' he').trans hz.symm)
    have hdd := centered_split_unique (NeZero.ne a) he'₁ he'₂ he₁ he₂ (hz'.trans hde.symm)
    rw [hdd, hdu] at hd'
    exact sub_left_inj.mp hd'.symm

private theorem cdist_siteCast {P Q : ℕ} (h : P = Q) (x : TorusSite P) (k : Fin 4) (r : ℕ) :
    cdist (siteCast h x k) (r : ZMod Q) = cdist (x k) (r : ZMod P) := by
  subst Q
  rfl

private theorem inBlock_iff_coordinates {s N : ℕ} (hs : 0 < s) (y : TorusSite N)
    (x : TorusSite (s * N)) :
    inBlock s y x ↔ ∀ k, 2 * cdist (x k) (scaleSite s y k) < s := by
  have hcast (d : ℕ) : (d : ℝ) < (s : ℝ) / 2 ↔ 2 * d < s := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm (d : ℝ)]
    exact_mod_cast Iff.rfl
  have hbound (d : ℕ) : 2 * d < s ↔ d ≤ (s - 1) / 2 := by omega
  simp only [inBlock, torusDistInf, hcast, hbound, Finset.sup_le_iff, Finset.mem_univ, true_implies]

private theorem nested_blocks {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N]
    (ha : Odd a) (hb : Odd b) (y : TorusSite N) (x : TorusSite (a * (b * N))) :
    let x' := siteCast (Nat.mul_assoc a b N).symm x
    (∀ u : TorusSite (b * N), inBlock b y u → inBlock a u x → inBlock (a * b) y x') ∧
    (inBlock (a * b) y x' → ∃! u : TorusSite (b * N), inBlock b y u ∧ inBlock a u x) := by
  dsimp only
  have ha₀ := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb₀ := Nat.pos_of_ne_zero (NeZero.ne b)
  have hN₀ := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcenter (k : Fin 4) :
      scaleResidue a (b * N) (scaleSite b y k) =
        (((y k).val * (a * b) : ℕ) : ZMod (a * (b * N))) := by
    unfold scaleSite
    rw [← Int.cast_natCast, scaleResidue_intCast, ← Int.natCast_mul, Int.cast_natCast]
    congr 1
    ac_rfl
  simp only [inBlock_iff_coordinates ha₀, inBlock_iff_coordinates hb₀,
    inBlock_iff_coordinates (Nat.mul_pos ha₀ hb₀)]
  have hw (k : Fin 4) : cdist (siteCast (Nat.mul_assoc a b N).symm x k)
      (scaleSite (a * b) y k) = cdist (x k) (scaleResidue a (b * N) (scaleSite b y k)) := by
    rw [scaleSite, cdist_siteCast, hcenter]
  have hi (u : TorusSite (b * N)) (k : Fin 4) :
      cdist (x k) (scaleSite a u k) = cdist (x k) (scaleResidue a (b * N) (u k)) := by
    rw [scaleResidue_val, scaleSite]
  simp only [hw, hi]
  have hnest (k : Fin 4) := nested_coordinate ha hb (Nat.le_mul_of_pos_right b hN₀)
    (x k) (scaleSite b y k)
  constructor
  · intro u hu hx k
    exact (hnest k).1 (u k) (hu k) (hx k)
  · intro hx
    choose u hu huniq using fun k => (hnest k).2 (hx k)
    refine ⟨u, ⟨fun k => (hu k).1, fun k => (hu k).2⟩, ?_⟩
    rintro u' ⟨hu', hx'⟩
    exact funext fun k => huniq k (u' k) ⟨hu' k, hx' k⟩

private theorem blockAvg_composition {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N]
    (ha : Odd a) (hb : Odd b) :
    blockAvg b N * blockAvg a (b * N) =
      (blockAvg (a * b) N).submatrix id (siteCast (Nat.mul_assoc a b N).symm) := by
  classical
  ext y x
  let x' := siteCast (Nat.mul_assoc a b N).symm x
  have hn := nested_blocks ha hb y x
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, blockAvg, Matrix.of_apply]
  change (∑ u : TorusSite (b * N),
    (if inBlock b y u then ((b : ℝ) ^ 3)⁻¹ else 0) *
      (if inBlock a u x then ((a : ℝ) ^ 3)⁻¹ else 0)) =
    if inBlock (a * b) y x' then (((a * b : ℕ) : ℝ) ^ 3)⁻¹ else 0
  have hzero (u : TorusSite (b * N)) (hu : ¬(inBlock b y u ∧ inBlock a u x)) :
      (if inBlock b y u then ((b : ℝ) ^ 3)⁻¹ else 0) *
        (if inBlock a u x then ((a : ℝ) ^ 3)⁻¹ else 0) = 0 := by
    by_cases h : inBlock b y u
    · simp only [ite_eq_left h, ite_eq_right (fun h' => hu ⟨h, h'⟩), mul_zero]
    · simp only [ite_eq_right h, zero_mul]
  by_cases hx : inBlock (a * b) y x'
  · obtain ⟨u, ⟨hbu, hau⟩, hunique⟩ := hn.2 hx
    rw [Finset.sum_eq_single u, ite_eq_left hx, ite_eq_left hbu, ite_eq_left hau]
    · rw [Nat.cast_mul, mul_pow, mul_inv, mul_comm]
    · intro u' _ hne
      exact hzero u' (fun h => hne (hunique u' h))
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  · rw [ite_eq_right hx]
    exact Finset.sum_eq_zero fun u _ => hzero u fun h => hx (hn.1 u h.1 h.2)

private theorem coe_siteCast_refl (N : ℕ) :
    (siteCast (rfl : N = N) : TorusSite N → TorusSite N) = id := rfl

private theorem coe_siteCast_comp {L M N : ℕ} (h : L = M) (h' : M = N) :
    (siteCast h' : TorusSite M → TorusSite N) ∘ siteCast h = siteCast (h.trans h') := by
  subst M
  subst N
  rfl

private theorem siteCast_apply_comp {L M N : ℕ} (h : L = M) (h' : M = N)
    (x : TorusSite L) : siteCast h' (siteCast h x) = siteCast (h.trans h') x :=
  congrFun (coe_siteCast_comp h h') x

private theorem siteCast_symm {N N' : ℕ} (h : N = N') :
    (siteCast h).symm = siteCast h.symm := by
  subst N'
  rfl

private theorem cast_block {s s' N N' : ℕ} (hs : s = s') (hN : N = N') :
    (blockAvg s' N').submatrix (siteCast hN) (siteCast (congrArg₂ (· * ·) hs hN)) =
      blockAvg s N := by
  subst s'
  subst N'
  rfl

private theorem blockAvg_one_cast (N : ℕ) [NeZero N] :
    blockAvg 1 N = (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix
      id (siteCast (Nat.one_mul N)) := by
  ext y x
  have hc {P Q : ℕ} [NeZero P] (h : P = Q) (z : TorusSite P) (j : Fin 4) :
      siteCast h z j = ((z j).val : ZMod Q) := by
    subst Q
    exact (ZMod.natCast_zmod_val (z j)).symm
  have hs : scaleSite 1 y = siteCast (Nat.one_mul N).symm y := by
    funext j
    simp only [scaleSite, Nat.mul_one, hc]
  have hcd (a c : ZMod (1 * N)) : cdist a c = 0 ↔ a = c := by
    simp only [cdist, min_eq_zero, ZMod.val_eq_zero, sub_eq_zero, eq_comm (a := a), or_self]
  have hh (n : ℕ) : 2 * n < 1 ↔ n = 0 := by omega
  rw [blockAvg, Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
  simp only [inBlock_iff_coordinates Nat.one_pos, hh, hcd, hs, ← funext_iff,
    Nat.cast_one, one_pow, inv_one]
  have h : x = (siteCast (Nat.one_mul N).symm) y ↔
      y = (siteCast (Nat.one_mul N)) x := by
    rw [← siteCast_symm]
    exact ((Equiv.eq_symm_apply (siteCast (Nat.one_mul N))).trans eq_comm)
  simp only [h]

public theorem covariance_levelSide_split (b Q M m : ℕ) (hm : m ≤ M) :
    levelSide Q b M 0 = b ^ m * levelSide Q b M m := by
  unfold levelSide
  rw [Nat.sub_zero, mul_left_comm, ← pow_add, Nat.add_sub_of_le hm]

/-- At each level the composite block map is the single average over a block of side `b^m`. -/
public theorem covariance_blockProduct_eq (b Q M : ℕ) [NeZero b] [NeZero Q]
    (ho : Odd b) (m : ℕ) (hm : m ≤ M) :
    covariance_blockProduct b Q M m hm = (blockAvg (b ^ m) (levelSide Q b M m)).submatrix
      id (siteCast (covariance_levelSide_split b Q M m hm)) := by
  induction m with
  | zero =>
    let N := levelSide Q b M 0
    change 1 = (blockAvg 1 N).submatrix id (siteCast (Nat.one_mul N).symm)
    simp only [blockAvg_one_cast, Matrix.submatrix_submatrix, Function.comp_id,
      coe_siteCast_comp, coe_siteCast_refl]
    rfl
  | succ m ih =>
    let N := levelSide Q b M (m + 1)
    let e := siteCast (levelSide_succ Q b M m hm).symm
    let hprev := covariance_levelSide_split b Q M m (Nat.le_of_succ_le hm)
    let hN : b * N = levelSide Q b M m := (levelSide_succ Q b M m hm).symm
    change blockAvg b N * (covariance_blockProduct b Q M m (Nat.le_of_succ_le hm)).submatrix e id =
      (blockAvg (b ^ (m + 1)) N).submatrix id (siteCast (covariance_levelSide_split b Q M (m + 1) hm))
    rw [ih (Nat.le_of_succ_le hm), Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]
    have hcast : (blockAvg (b ^ m) (levelSide Q b M m)).submatrix e (siteCast hprev) =
        (blockAvg (b ^ m) (b * N)).submatrix id
          (siteCast (hprev.trans (congrArg (fun n => b ^ m * n) hN.symm))) := by
      have hh := cast_block (rfl : b ^ m = b ^ m) hN
      rw [← hh]
      simp only [e, Matrix.submatrix_submatrix, coe_siteCast_comp]
      rfl
    rw [hcast]
    let f := siteCast (hprev.trans (congrArg (fun n => b ^ m * n) hN.symm))
    have hmul := Matrix.submatrix_mul_equiv (blockAvg b N) (blockAvg (b ^ m) (b * N))
      id (Equiv.refl _) f
    change blockAvg b N * (blockAvg (b ^ m) (b * N)).submatrix id f = _ at hmul
    rw [hmul, blockAvg_composition (ho.pow) ho]
    simp only [Matrix.submatrix_submatrix, Function.comp_id]
    have hpow : b ^ m * b = b ^ (m + 1) := (pow_succ b m).symm
    rw [← cast_block hpow rfl (N := N)]
    ext y x
    simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, f, siteCast_apply_comp]
    rfl

end Phi44.Proofs
