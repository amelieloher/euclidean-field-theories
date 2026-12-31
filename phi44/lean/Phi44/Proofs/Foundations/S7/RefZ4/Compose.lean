module

public import Phi44.Statements.Foundations.S7.ReferenceCompose
import Phi44.Proofs.Closed.ProofsReferenceChain
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible

/-!
# Composition of the torus reference means

The block nesting argument from `RefChain.Chain` (paper lines 641–645) is used
with the same site transport as in the composition statement. Formula (617)
then reduces the composition in line 608 to cancellation of the intermediate
covariance.
-/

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

private theorem siteCast_symm {N N' : ℕ} (h : N = N') :
    (siteCast h).symm = siteCast h.symm := by
  subst N'
  rfl

private theorem cast_cov {b N N' : ℕ} [NeZero b] [NeZero N] [NeZero N']
    (h : N = N') (i : ℕ) (ν t : ℝ) :
    (refCov b i N' ν t).submatrix (siteCast h) (siteCast h) = refCov b i N ν t := by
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

private theorem cov_det_unit {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hν : 0 < ν) (ht : 0 < t) : IsUnit (refCov b m N ν t).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    (((referenceMatricesPosDef N).2 b m ν t hν ht).2.isUnit)

private theorem cancel_covariance {I K M : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix I K ℝ) (C : Matrix K K ℝ) (B : Matrix K M ℝ) (h : IsUnit C.det) :
    A * C⁻¹ * (C * B) = A * B := by
  rw [Matrix.mul_assoc A, Matrix.nonsing_inv_mul_cancel_left _ _ h]

private theorem transport_product {I J K M : Type*} [Fintype I] [Fintype J] [Fintype K]
    (e : I ≃ J) (A : Matrix J J ℝ) (B : Matrix J K ℝ) (D : Matrix K M ℝ) :
    A.submatrix e e * B.submatrix e id * D = (A * B * D).submatrix e id := by
  rw [Matrix.submatrix_mul_equiv _ _ e e id]
  exact Matrix.submatrix_mul_equiv _ D e (Equiv.refl _) id

/-- The closed conditional means compose, and specialize to the identity and one link. -/
public theorem referenceChainCompose : Phi44.ReferenceChain.compose.Stmt := by
  intro b _ hb N _ ν t hν ht
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i k m hik hkm x y
    let a := b ^ (k - i)
    let d := b ^ (m - k)
    have hpow : a * d = b ^ (m - i) := by
      dsimp only [a, d]
      rw [← pow_add, show k - i + (m - k) = m - i by omega]
    let hside : a * (d * N) = b ^ (m - i) * N :=
      (Nat.mul_assoc a d N).symm.trans (congrArg (· * N) hpow)
    let e := siteCast hside
    have hblock : blockAvg d N * blockAvg a (d * N) =
        (blockAvg (b ^ (m - i)) N).submatrix id e := by
      rw [blockAvg_composition (hb.pow) (hb.pow), ← cast_block hpow rfl (N := N)]
      simp only [Matrix.submatrix_submatrix, Function.comp_id, coe_siteCast_refl,
        coe_siteCast_comp]
      rfl
    have hmass : t / ((b : ℝ) ^ (m - k)) ^ 2 / ((b : ℝ) ^ (k - i)) ^ 2 =
        t / ((b : ℝ) ^ (m - i)) ^ 2 := by
      rw [div_div, ← mul_pow, ← pow_add, show m - k + (k - i) = m - i by omega]
    have hb₀ : 0 < (b : ℝ) := Nat.cast_pos.mpr (NeZero.pos b)
    have hdet := cov_det_unit (b := b) (N := d * N) k hν
      (div_pos ht (pow_pos (pow_pos hb₀ (m - k)) 2))
    have hmul :
        condMean b i k (d * N) ν (t / ((b : ℝ) ^ (m - k)) ^ 2) *
          condMean b k m N ν t =
        (condMean b i m N ν t).submatrix e id := by
      simp only [condMean, hmass]
      rw [Matrix.mul_assoc (refCov b k (d * N) ν _), cancel_covariance _ _ _ hdet,
        ← Matrix.mul_assoc, Matrix.mul_assoc (refCov b i (a * (d * N)) ν _),
        ← Matrix.transpose_mul, hblock, Matrix.transpose_submatrix,
        ← cast_cov (b := b) hside i ν (t / ((b : ℝ) ^ (m - i)) ^ 2)]
      exact transport_product e _ _ _
    have he := congrFun (congrFun hmul (e.symm x)) y
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] using he.symm
  · intro m x y
    let e := siteCast (by simp : b ^ (m - m) * N = N)
    have hblock : blockAvg (b ^ (m - m)) N =
        (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix id e := by
      have h : b ^ (m - m) = 1 := by simp
      rw [← cast_block h rfl (N := N), blockAvg_one_cast, Matrix.submatrix_submatrix]
      simp only [coe_siteCast_refl, Function.comp_id, coe_siteCast_comp]
      rfl
    have hm : t / ((b : ℝ) ^ (m - m)) ^ 2 = t := by simp
    have h : condMean b m m N ν t =
        (1 : Matrix (TorusSite N) (TorusSite N) ℝ).submatrix e id := by
      rw [condMean, hm, hblock, Matrix.transpose_submatrix, Matrix.transpose_one,
        Matrix.mul_submatrix_one]
      simp only [Function.comp_id]
      have hc : (refCov b m (b ^ (m - m) * N) ν t).submatrix id e.symm =
          (refCov b m N ν t).submatrix e id := by
        dsimp only [e]
        rw [siteCast_symm, ← cast_cov (b := b) (by simp : N = b ^ (m - m) * N)
          m ν t, Matrix.submatrix_submatrix]
        simp only [coe_siteCast_comp, coe_siteCast_refl, Function.comp_id]
      rw [hc]
      exact (Matrix.submatrix_mul_equiv _ _ e (Equiv.refl _) id).trans
        (congrArg (fun A : Matrix (TorusSite N) (TorusSite N) ℝ => A.submatrix e id)
          (Matrix.mul_nonsing_inv _ (cov_det_unit m hν ht)))
    have he := congrFun (congrFun h (e.symm x)) y
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq, Matrix.one_apply] at he
    simpa only [e, siteCast_symm] using he
  · intro m x y
    let e := siteCast (by simp : b ^ (m + 1 - m) * N = b * N)
    have hblock : blockAvg (b ^ (m + 1 - m)) N =
        (blockAvg b N).submatrix id e := by
      exact (cast_block (by simp) rfl).symm
    have hm : (b : ℝ) ^ 2 * t / ((b : ℝ) ^ (m + 1 - m)) ^ 2 = t := by
      rw [show m + 1 - m = 1 by omega, pow_one]
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne b)]
    have h : condMean b m (m + 1) N ν ((b : ℝ) ^ 2 * t) =
        (refJ b m N ν t).submatrix e id := by
      rw [condMean, hm, hblock, Matrix.transpose_submatrix]
      rw [(referenceChain b hb N m ν t hν ht).2.2,
        ← cast_cov (b := b) (by simp : b ^ (m + 1 - m) * N = b * N) m ν t]
      exact transport_product e _ _ _
    have he := congrFun (congrFun h (e.symm x)) y
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] at he
    simpa only [e, siteCast_symm] using he.symm

end Phi44.Proofs
