module

public import Phi44.Statements.Foundations.S7.BlockAverage
public import Phi44.Statements.Foundations.S7.ReferenceChain
public import Phi44.Statements.Foundations.S7.ReferenceInvertible
import Mathlib.Algebra.Order.Star.Real

/-!
# The covariance and conditional mean of one link of the reference chain

The centered blocks compose as in the identification of the level blocks in
paper lines 641–645. The noise contribution uses lines 588 and 598, and the
conditional identities use the precision matrix from lines 608 and 1665.
-/

open scoped Matrix

namespace Phi44.Proofs

private theorem conditional_link {i j : Type*} [Fintype i] [Fintype j]
    [DecidableEq i] [DecidableEq j]
    (C : Matrix i i ℝ) (D : Matrix j j ℝ) (T : Matrix j i ℝ)
    (hC : C.PosDef) (hD : D.PosDef) (hrec : D = T * C * Tᵀ + 1) :
    let G := (C⁻¹ + Tᵀ * T)⁻¹
    let J := G * Tᵀ
    C = G + J * D * Jᵀ ∧ J = C * Tᵀ * D⁻¹ := by
  dsimp only
  let P := C⁻¹ + Tᵀ * T
  let G := P⁻¹
  let J := G * Tᵀ
  change C = G + J * D * Jᵀ ∧ J = C * Tᵀ * D⁻¹
  have hP : P.PosDef := hC.inv.add_posSemidef (by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self T)
  have hc := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hp := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hG : Gᵀ = G := hP.inv.isHermitian.isSymm
  have hlink : P * (C * Tᵀ) = Tᵀ * D := calc
    P * (C * Tᵀ) = Tᵀ + Tᵀ * (T * C * Tᵀ) := by
      simp only [P, Matrix.add_mul, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hc, Matrix.one_mul]
    _ = Tᵀ * D := by rw [hrec, Matrix.mul_add, Matrix.mul_one, add_comm]
  have hJD : J * D = C * Tᵀ := by
    rw [show J = P⁻¹ * Tᵀ by rfl, Matrix.mul_assoc, ← hlink,
      Matrix.nonsing_inv_mul_cancel_left _ _ hp]
  have hmean : J = C * Tᵀ * D⁻¹ := by
    rw [← hJD, Matrix.mul_nonsing_inv_cancel_right _ _ hd]
  have htotal : G + J * D * Jᵀ = C := calc
    G + J * D * Jᵀ = G + C * Tᵀ * (T * G) := by
      rw [hJD, show J = G * Tᵀ by rfl, Matrix.transpose_mul, Matrix.transpose_transpose, hG]
    _ = (C * P) * G := by
      simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_nonsing_inv _ hc,
        Matrix.one_mul, Matrix.mul_assoc]
    _ = C := Matrix.mul_nonsing_inv_cancel_right _ _ hp
  exact ⟨htotal.symm, hmean⟩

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

private def siteEquiv {P Q : ℕ} (h : P = Q) : TorusSite P ≃ TorusSite Q := by
  subst Q
  exact Equiv.refl _

private theorem cdist_siteEquiv {P Q : ℕ} (h : P = Q) (x : TorusSite P) (k : Fin 4) (r : ℕ) :
    cdist (siteEquiv h x k) (r : ZMod Q) = cdist (x k) (r : ZMod P) := by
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
    let x' := siteEquiv (Nat.mul_assoc a b N).symm x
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
  have hw (k : Fin 4) : cdist (siteEquiv (Nat.mul_assoc a b N).symm x k)
      (scaleSite (a * b) y k) = cdist (x k) (scaleResidue a (b * N) (scaleSite b y k)) := by
    rw [scaleSite, cdist_siteEquiv, hcenter]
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
      (blockAvg (a * b) N).submatrix id (siteEquiv (Nat.mul_assoc a b N).symm) := by
  classical
  ext y x
  let x' := siteEquiv (Nat.mul_assoc a b N).symm x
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

private noncomputable def energyAt (S : ℕ) [NeZero S] (ν μ : ℝ) :
    Matrix (TorusSite S) (TorusSite S) ℝ :=
  ν • (-laplacian S * (smoothing S)⁻¹) + μ • 1

private noncomputable def compressedEnergy (s N : ℕ) [NeZero (s * N)] (ν μ : ℝ) :
    Matrix (TorusSite N) (TorusSite N) ℝ :=
  blockAvg s N * (energyAt (s * N) ν μ)⁻¹ * (blockAvg s N)ᵀ

private theorem compression_cast {ι : Type*} [Fintype ι] {K L : ℕ}
    [NeZero K] [NeZero L] (h : K = L) (A : Matrix ι (TorusSite L) ℝ) (ν μ : ℝ) :
    A * (energyAt L ν μ)⁻¹ * Aᵀ =
      (A.submatrix id (siteEquiv h)) * (energyAt K ν μ)⁻¹ *
        (A.submatrix id (siteEquiv h))ᵀ := by
  subst L
  rfl

private theorem compressedEnergy_composition {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N]
    (ha : Odd a) (hb : Odd b) (ν μ : ℝ) :
    compressedEnergy (a * b) N ν μ =
      blockAvg b N * compressedEnergy a (b * N) ν μ * (blockAvg b N)ᵀ := by
  unfold compressedEnergy
  rw [compression_cast (Nat.mul_assoc a b N).symm, ← blockAvg_composition ha hb,
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

private theorem tau_step (b m : ℕ) : tau b (m + 1) = tau b m * ((b : ℝ) ^ 2)⁻¹ + 1 := by
  unfold tau
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ, Finset.sum_mul]

private theorem mass_step (b : ℕ) [NeZero b] (m : ℕ) (t : ℝ) :
    (b : ℝ) ^ 2 * t / ((b : ℝ) ^ (m + 1)) ^ 2 = t / ((b : ℝ) ^ m) ^ 2 := by
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  rw [pow_succ (b : ℝ) m, mul_pow]
  field_simp

private theorem refCov_step (h : blockAvg_mul_transpose.Stmt) {b N : ℕ}
    [NeZero b] [NeZero N] (hb : Odd b) (m : ℕ) (ν t : ℝ) :
    refCov b (m + 1) N ν ((b : ℝ) ^ 2 * t) =
      blockAvg b N * refCov b m (b * N) ν t * (blockAvg b N)ᵀ + 1 := by
  change compressedEnergy (b ^ (m + 1)) N ν
      ((b : ℝ) ^ 2 * t / ((b : ℝ) ^ (m + 1)) ^ 2) + tau b (m + 1) • 1 =
    blockAvg b N * (compressedEnergy (b ^ m) (b * N) ν (t / ((b : ℝ) ^ m) ^ 2) +
      tau b m • 1) * (blockAvg b N)ᵀ + 1
  rw [mass_step, tau_step]
  have hcomp : compressedEnergy (b ^ (m + 1)) N ν (t / ((b : ℝ) ^ m) ^ 2) =
      blockAvg b N * compressedEnergy (b ^ m) (b * N) ν (t / ((b : ℝ) ^ m) ^ 2) *
        (blockAvg b N)ᵀ :=
    compressedEnergy_composition (hb.pow) hb ν (t / ((b : ℝ) ^ m) ^ 2)
  rw [hcomp]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    h b hb N, smul_smul, add_smul, one_smul, add_assoc]

/-- The covariance recursion and the conditional identities for one link of the Gaussian chain. -/
public theorem referenceChain_of (h1 : Phi44.ReferenceMatrices.posDef.Stmt)
    (h2 : Phi44.blockAvg_mul_transpose.Stmt) : Phi44.ReferenceChain.Stmt := by
  intro b _ hb N _ m ν t hν ht
  have hrec := refCov_step h2 hb m ν t (N := N)
  have hc := ((h1 (b * N)).2 b m ν t hν ht).2
  have ht' : 0 < (b : ℝ) ^ 2 * t :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne b))) _) ht
  have hd := ((h1 N).2 b (m + 1) ν ((b : ℝ) ^ 2 * t) hν ht').2
  exact ⟨hrec, conditional_link _ _ _ hc hd hrec⟩

end Phi44.Proofs
