module

public import Phi44.Defs.S1314.Corrector
public import Phi44.Proofs.S1314.TwoGrad.BlockEnergy
import Phi44.Proofs.S1314.TwoGrad.ProfileBoundary
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Interior profiles for the coarse blocks

The cutoff at line 5275 equals the normalized block indicator in
the interior and vanishes on the faces. In block coordinates its
ramp is the minimum distance to any face, divided by the width.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

private abbrev Cube (k : ℕ) := Fin 4 → Fin (k + 1)

private def depth {k : ℕ} (u : Cube k) : ℕ :=
  (Finset.univ : Finset (Fin 4)).inf' Finset.univ_nonempty
    (fun j => min (u j).val (k - (u j).val))

private theorem depth_le {k : ℕ} (u : Cube k) (j : Fin 4) :
    depth u ≤ min (u j).val (k - (u j).val) :=
  Finset.inf'_le _ (Finset.mem_univ _)

private theorem depth_eq_zero_of_face {k : ℕ} (u : Cube k) (j : Fin 4)
    (hj : (u j).val = 0 ∨ (u j).val = k) : depth u = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hh := depth_le u j
  rcases hj with h | h
  · exact hh.trans ((min_le_left _ _).trans_eq h)
  · exact hh.trans ((min_le_right _ _).trans_eq (by omega))

private theorem depth_lt_iff {k : ℕ} (u : Cube k) (w : ℕ) :
    depth u < w ↔ ∃ j, (u j).val < w ∨ k - (u j).val < w := by
  simp only [depth, Finset.inf'_lt_iff, Finset.mem_univ, true_and, min_lt_iff]

private theorem depth_step_le {k : ℕ} (u : Cube k) (i : Fin 4) (hi : (u i).val < k) :
    let v := Function.update u i (Fin.ofNat (k + 1) ((u i).val + 1))
    depth u ≤ depth v + 1 ∧ depth v ≤ depth u + 1 := by
  let v := Function.update u i (Fin.ofNat (k + 1) ((u i).val + 1))
  have hv : (v i).val = (u i).val + 1 := by
    rw [show v i = Fin.ofNat (k + 1) ((u i).val + 1) from Function.update_self ..]
    exact Nat.mod_eq_of_lt (by omega)
  let d (u : Cube k) (j : Fin 4) := min (u j).val (k - (u j).val)
  have he (j : Fin 4) : d u j ≤ d v j + 1 ∧ d v j ≤ d u j + 1 := by
    by_cases hj : j = i
    · subst j
      dsimp only [d]
      rw [hv]
      rw [← min_add_add_right, ← min_add_add_right]
      constructor <;> apply min_le_min <;> omega
    · have h' : v j = u j := Function.update_of_ne hj ..
      simp only [d, h', Nat.le_add_right, and_self]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d v)
  obtain ⟨j', _, hj'⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d u)
  change depth v = d v j at hj
  change depth u = d u j' at hj'
  exact ⟨(depth_le u j).trans (hj ▸ (he j).1), (depth_le v j').trans (hj' ▸ (he j').2)⟩

private noncomputable def ramp (w : ℝ) (n : ℕ) : ℝ := min 1 ((n : ℝ) / w)

private theorem ramp_mem_Icc {w : ℝ} (hw : 0 ≤ w) (n : ℕ) :
    ramp w n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hw), min_le_left _ _⟩

private theorem ramp_eq_one_iff {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ramp w n = 1 ↔ w ≤ n := by
  rw [ramp, min_eq_left_iff, le_div_iff₀ hw, one_mul]

private theorem ramp_step {w : ℝ} (hw : 0 < w) {n m : ℕ}
    (hnm : n ≤ m + 1) (hmn : m ≤ n + 1) : |ramp w n - ramp w m| ≤ w⁻¹ := by
  have h₁ : ramp w n ≤ ramp w m + w⁻¹ := by
    rw [ramp, ramp, ← min_add_add_right]
    apply min_le_min (le_add_of_nonneg_right (inv_nonneg.mpr hw.le))
    rw [inv_eq_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hnm) hw.le
  have h₂ : ramp w m ≤ ramp w n + w⁻¹ := by
    rw [ramp, ramp, ← min_add_add_right]
    apply min_le_min (le_add_of_nonneg_right (inv_nonneg.mpr hw.le))
    rw [inv_eq_one_div, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmn) hw.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def coordinates {k N : ℕ} [NeZero N] (r : ℕ) :
    (TorusSite N × Cube k) ≃ TorusSite ((k + 1) * N) :=
  Equiv.ofBijective (fun z => blockPoint r z.1 z.2) (blockPoint_bijective r)

/-- The smoothed interior profile, with the normalization of a
column of the normalized block matrix before smoothing. -/
public noncomputable def interiorProfile {k N : ℕ} [NeZero N]
    (r : ℕ) (w : ℝ) (y : TorusSite N) (x : TorusSite ((k + 1) * N)) : ℝ :=
  let p := (coordinates r).symm x
  if p.1 = y then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ramp w (depth p.2) else 0

/-- At each site only the profile for its own block can be nonzero. -/
private theorem interiorProfile_at {k N : ℕ} [NeZero N]
    (r : ℕ) (w : ℝ) (y z : TorusSite N) (p : Fin 4 → Fin (k + 1)) :
    interiorProfile r w y (blockPoint r z p) =
      if z = y then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ramp w (depth p) else 0 := by
  have h : (coordinates r).symm (blockPoint r z p) =
      (z, p) := (coordinates r).symm_apply_apply (z, p)
  simp only [interiorProfile, h]

/-- A profile has no adjacent nonzero sites in any other profile. -/
public theorem interiorProfiles_separated {k N : ℕ} [NeZero N]
    (r : ℕ) (w : ℝ) (y z : TorusSite N) (hyz : y ≠ z)
    (x : TorusSite ((k + 1) * N)) (i : Fin 4) :
    interiorProfile r w y x = 0 ∨ interiorProfile r w z (x + unitSite i) = 0 := by
  obtain ⟨⟨a,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  rw [interiorProfile_at]
  by_cases ha : a = y
  · subst a
    by_cases hi : (p i).val < k
    · right
      rw [← blockPoint_step _ _ _ i hi, interiorProfile_at, ite_eq_right hyz]
    · left
      have hp : (p i).val = k := by have := (p i).isLt; omega
      simp only [depth_eq_zero_of_face _ i (Or.inr hp), ramp, Nat.cast_zero, zero_div,
        min_eq_right zero_le_one, mul_zero, ite_true]
  · exact Or.inl (ite_eq_right ha)

private theorem sum_block_coordinates {k N : ℕ} [NeZero N]
    (r : ℕ) (F : TorusSite ((k + 1) * N) → ℝ) :
    (∑ x, F x) = ∑ y : TorusSite N, ∑ p : Cube k, F (blockPoint r y p) := by
  have he : (∑ p : TorusSite N × Cube k, F (blockPoint r p.1 p.2)) = ∑ x, F x :=
    Equiv.sum_comp (coordinates r) F
  simpa only [Fintype.sum_prod_type] using he.symm

private theorem indicator_at {k N : ℕ} [NeZero N] {r : ℕ} (hr : k = 2 * r)
    (y z : TorusSite N) (p : Cube k) :
    ((k + 1 : ℕ) : ℝ) * blockAvg (k + 1) N y (blockPoint r z p) =
      if z = y then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
  have he : inBlock (k + 1) y (blockPoint r z p) ↔ z = y := by
    rw [inBlock_iff_coordinates hr]
    constructor
    · rintro ⟨q, hq⟩
      have hpair : (y, q) = (z, p) := (blockPoint_bijective (k := k) (N := N) r).injective hq
      exact (congrArg Prod.fst hpair).symm
    · rintro rfl
      exact ⟨p, rfl⟩
  simp only [blockAvg, Matrix.of_apply, he, mul_ite, mul_zero]
  have h : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  congr 1
  field_simp [h.ne']

private theorem sum_coord_if {k N : ℕ} [NeZero N] (y : TorusSite N) (F : Cube k → ℝ) :
    (∑ z : TorusSite N, ∑ p : Cube k, (if z = y then F p else 0)) = ∑ p, F p := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- Each profile has squared spatial norm at most one. -/
public theorem interiorProfile_normSq_le {k N : ℕ} [NeZero N]
    (r : ℕ) {w : ℝ} (hw : 0 ≤ w) (y : TorusSite N) :
    normSqSites (interiorProfile (k := k) r w y) ≤ 1 := by
  let s := ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by positivity
  unfold normSqSites
  rw [sum_block_coordinates r]
  simp_rw [interiorProfile_at, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_coord_if]
  calc
    _ ≤ ∑ _ : Cube k, (s ^ 2)⁻¹ ^ 2 := by
      exact Finset.sum_le_sum fun p _ => pow_le_pow_left₀
        (mul_nonneg (by positivity) (ramp_mem_Icc hw (depth p)).1)
        (mul_le_of_le_one_right (by positivity) (ramp_mem_Icc hw (depth p)).2) _
    _ = _ := by
      simp only [Cube, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi,
        Fintype.card_fin, Finset.prod_const, Nat.cast_pow]
      change s ^ 4 * (s ^ 2)⁻¹ ^ 2 = 1
      field_simp [hs.ne']

/-- The squared error from cutting off the indicator is confined to
the boundary layer and is at most `16 w/(k+1)` when the width is at
least one. This is the spatial error used in (5197). -/
public theorem interiorProfile_indicator_error {k N : ℕ} [NeZero N]
    {r : ℕ} (hr : k = 2 * r) {w : ℝ} (hw : 1 ≤ w) (y : TorusSite N) :
    normSqSites (fun x => interiorProfile r w y x -
      ((k + 1 : ℕ) : ℝ) * blockAvg (k + 1) N y x) ≤ 16 * w / ((k + 1 : ℕ) : ℝ) := by
  let s := ((k + 1 : ℕ) : ℝ)
  let t := ⌈w⌉₊
  let cut : Finset (Cube k) := Finset.univ.filter fun p => depth p < t
  have hs : 0 < s := by positivity
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hcard : cut.card ≤ 8 * t * (k + 1) ^ 3 := by
    simpa only [cut, depth_lt_iff, Nat.add_sub_cancel] using card_boundary_layer (k + 1) t
  have ht : (t : ℝ) ≤ 2 * w := (Nat.ceil_lt_add_one hw₀.le).le.trans (by linarith)
  unfold normSqSites
  rw [sum_block_coordinates r]
  have hpoint (z : TorusSite N) (p : Cube k) :
      (interiorProfile r w y (blockPoint r z p) -
        s * blockAvg (k + 1) N y (blockPoint r z p)) ^ 2 =
        if z = y then ((s ^ 2)⁻¹ * ramp w (depth p) - (s ^ 2)⁻¹) ^ 2 else 0 := by
    change (interiorProfile r w y (blockPoint r z p) -
      ((k + 1 : ℕ) : ℝ) * blockAvg (k + 1) N y (blockPoint r z p)) ^ 2 = _
    rw [interiorProfile_at, indicator_at hr]
    by_cases h : z = y <;> simp [h, s]
  change (∑ z : TorusSite N, ∑ p : Cube k,
    (interiorProfile r w y (blockPoint r z p) -
      s * blockAvg (k + 1) N y (blockPoint r z p)) ^ 2) ≤ 16 * w / s
  simp_rw [hpoint, sum_coord_if]
  have he (p : Cube k) : ((s ^ 2)⁻¹ * ramp w (depth p) - (s ^ 2)⁻¹) ^ 2 ≤
      if p ∈ cut then (s ^ 2)⁻¹ ^ 2 else 0 := by
    split
    · rw [← sq_abs ((s ^ 2)⁻¹ * ramp w (depth p) - (s ^ 2)⁻¹)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have h := ramp_mem_Icc hw₀.le (depth p)
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith only [mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) h.1]
      · linarith only [mul_le_of_le_one_right (inv_nonneg.mpr (sq_nonneg s)) h.2, inv_nonneg.mpr (sq_nonneg s)]
    · rename_i hpc
      have hh : w ≤ (depth p : ℝ) := (Nat.le_ceil w).trans (by
        exact_mod_cast not_lt.mp (fun h => hpc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
      rw [(ramp_eq_one_iff hw₀ _).mpr hh]
      simp
  calc
    _ ≤ ∑ p : Cube k, if p ∈ cut then (s ^ 2)⁻¹ ^ 2 else 0 := Finset.sum_le_sum fun p _ => he p
    _ = cut.card * (s ^ 2)⁻¹ ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ (8 * (t : ℝ) * s ^ 3) * (s ^ 2)⁻¹ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [s]
      exact_mod_cast hcard
    _ ≤ (8 * (2 * w) * s ^ 3) * (s ^ 2)⁻¹ ^ 2 := by gcongr
    _ = _ := by
      field_simp [hs.ne']
      ring

private theorem bond_profile_bound {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) {w : ℝ} (hw : 0 < w) (y z : TorusSite N) (p : Cube k) (i : Fin 4) :
    let x := blockPoint r z p
    |interiorProfile r w y (x + unitSite i) - interiorProfile r w y x| ≤
      if z = y ∧ depth p < ⌈w + 1⌉₊ then (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ * w⁻¹ else 0 := by
  intro x
  let a := (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
  have ha : 0 ≤ a := by positivity
  change |interiorProfile r w y (blockPoint r z p + unitSite i) - interiorProfile r w y (blockPoint r z p)| ≤ _
  rw [interiorProfile_at]
  by_cases hp : (p i).val < k
  · rw [← blockPoint_step _ _ _ i hp, interiorProfile_at]
    let q := Function.update p i (Fin.ofNat (k + 1) ((p i).val + 1))
    have hstep := depth_step_le p i hp
    change depth p ≤ depth q + 1 ∧ depth q ≤ depth p + 1 at hstep
    by_cases hz : z = y
    · simp only [hz, ite_true, true_and]
      change |a * ramp w (depth q) - a * ramp w (depth p)| ≤
        if depth p < ⌈w + 1⌉₊ then a * w⁻¹ else 0
      by_cases hh : depth p < ⌈w + 1⌉₊
      · rw [ite_eq_left hh, ← mul_sub, abs_mul, abs_of_nonneg ha]
        exact mul_le_mul_of_nonneg_left (ramp_step hw hstep.2 hstep.1) ha
      · have ht : w + 1 ≤ (depth p : ℝ) := (Nat.le_ceil (w + 1)).trans
          (by exact_mod_cast not_lt.mp hh)
        have hq : w ≤ (depth q : ℝ) := by
          have ht' : (depth p : ℝ) ≤ depth q + 1 := by exact_mod_cast hstep.1
          linarith
        have hp' : w ≤ (depth p : ℝ) := by linarith
        simp only [ite_eq_right hh, (ramp_eq_one_iff hw _).mpr hq, (ramp_eq_one_iff hw _).mpr hp',
          mul_one, sub_self, abs_zero, le_refl]
    · simp [hz]
  · have hh : (p i).val = k := by have := (p i).isLt; omega
    rw [← blockPoint_boundary hN _ _ _ i hh, interiorProfile_at]
    have hq : depth (Function.update p i (0 : Fin (k + 1))) = 0 :=
      depth_eq_zero_of_face _ i (Or.inl (by rw [Function.update_self]; rfl))
    have hp' : depth p = 0 := depth_eq_zero_of_face _ i (Or.inr hh)
    simp only [hq, hp', ramp, Nat.cast_zero, zero_div, min_eq_right zero_le_one,
      mul_zero, ite_self, sub_self, abs_zero]
    split <;> positivity

/-- The spatial energy of the tapered profile is at most `96/(s w)`
for a block of width `s=k+1` and ramp width `w ≥ 1`. -/
public theorem interiorProfile_gradSq_le {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) {w : ℝ} (hw : 1 ≤ w) (y : TorusSite N) :
    gradSqSites (interiorProfile (k := k) r w y) ≤ 96 / (((k + 1 : ℕ) : ℝ) * w) := by
  let s := ((k + 1 : ℕ) : ℝ)
  let t := ⌈w + 1⌉₊
  let cut : Finset (Cube k) := Finset.univ.filter fun p => depth p < t
  have hs : 0 < s := by positivity
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hcard : cut.card ≤ 8 * t * (k + 1) ^ 3 := by
    simpa only [cut, depth_lt_iff, Nat.add_sub_cancel] using card_boundary_layer (k + 1) t
  have ht : (t : ℝ) ≤ 3 * w := (Nat.ceil_lt_add_one (by positivity : 0 ≤ w + 1)).le.trans (by linarith)
  unfold gradSqSites
  rw [sum_block_coordinates r]
  change (∑ z : TorusSite N, ∑ p : Cube k, ∑ i : Fin 4, _) ≤ 96 / (s * w)
  calc
    _ ≤ ∑ z : TorusSite N, ∑ p : Cube k, ∑ i : Fin 4,
        (if z = y then (if p ∈ cut then ((s ^ 2)⁻¹ * w⁻¹) ^ 2 else 0) else 0) := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun i _ => ?_
      have he := bond_profile_bound hN r hw₀ y z p i
      have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs] at hh
      simpa only [ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), ← ite_and,
        cut, Finset.mem_filter, Finset.mem_univ, true_and] using hh
    _ = (4 * cut.card : ℝ) * ((s ^ 2)⁻¹ * w⁻¹) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
      simp_rw [mul_ite, mul_zero, sum_coord_if, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    _ ≤ (4 * (8 * (3 * w) * s ^ 3)) * ((s ^ 2)⁻¹ * w⁻¹) ^ 2 := by
      have hc : (cut.card : ℝ) ≤ 8 * (t : ℝ) * s ^ 3 := by dsimp only [s]; exact_mod_cast hcard
      gcongr
      exact hc.trans (by gcongr)
    _ = _ := by
      field_simp [hs.ne', hw₀.ne']
      ring

/-- The spatial cutoff equals one on the support of the shifted
ramp. Its transition lies inside the same block as the profile. -/
public noncomputable def interiorCutoff {k N : ℕ} [NeZero N] (r : ℕ) (w : ℝ)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N)) : ℝ :=
  (((k + 1 : ℕ) : ℝ) ^ 2) * interiorProfile r w y x

/-- A profile with the ramp shifted inward by one transition width,
so the cutoff has value one on its support. -/
public noncomputable def innerProfile {k N : ℕ} [NeZero N] (r : ℕ) (w : ℝ)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N)) : ℝ :=
  ((((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) * max 0 (2 * interiorCutoff r (2 * w) y x - 1)

private theorem interiorCutoff_at {k N : ℕ} [NeZero N] (r : ℕ) (w : ℝ)
    (y z : TorusSite N) (p : Cube k) :
    interiorCutoff r w y (blockPoint r z p) =
      if z = y then ramp w (depth p) else 0 := by
  have hs : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [interiorCutoff, interiorProfile_at, mul_ite, mul_zero, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- At every site, at most one cutoff is nonzero. Its value lies in
the unit interval. -/
public theorem interiorCutoff_range {k N : ℕ} [NeZero N] (r : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (x : TorusSite ((k + 1) * N)) :
    ∃ z, (∀ y ≠ z, interiorCutoff r w y x = 0) ∧
      ∀ y, interiorCutoff r w y x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨z,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  refine ⟨z, ?_, ?_⟩
  · intro y hy
    rw [interiorCutoff_at, ite_eq_right hy.symm]
  · intro y
    rw [interiorCutoff_at]
    split
    · exact ramp_mem_Icc hw _
    · exact ⟨le_rfl, zero_le_one⟩

/-- The cutoff slope is at most the reciprocal of its transition
width along every torus bond. -/
public theorem interiorCutoff_bond_le {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) {w : ℝ} (hw : 0 < w) (y : TorusSite N)
    (x : TorusSite ((k + 1) * N)) (i : Fin 4) :
    |interiorCutoff r w y (x + unitSite i) - interiorCutoff r w y x| ≤ w⁻¹ := by
  obtain ⟨⟨z,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  let s := ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by positivity
  have H := bond_profile_bound hN r hw y z p i
  have hh : |interiorProfile r w y (blockPoint r z p + unitSite i) -
      interiorProfile r w y (blockPoint r z p)| ≤ (s ^ 2)⁻¹ * w⁻¹ := by
    refine H.trans ?_
    split
    · rfl
    · positivity
  unfold interiorCutoff
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg s)).trans_eq ?_
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]

/-- The profile is supported in its own cutoff's unit region. -/
public theorem innerProfile_support {k N : ℕ} [NeZero N] (r : ℕ) {w : ℝ} (hw : 0 < w)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N))
    (h : innerProfile r w y x ≠ 0) : interiorCutoff r w y x = 1 := by
  obtain ⟨⟨z,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  unfold innerProfile at h
  rw [interiorCutoff_at] at h ⊢
  have hz : z = y := by
    by_contra hn
    simp [hn] at h
  subst z
  simp only [ite_true] at h ⊢
  have ht : (1 / 2 : ℝ) < ramp (2 * w) (depth p) := by
    by_contra hn
    have hh : 2 * ramp (2 * w) (depth p) - 1 ≤ 0 := by linarith only [not_lt.mp hn]
    exact h (by rw [max_eq_left hh, mul_zero])
  have hd : (1 / 2 : ℝ) < (depth p : ℝ) / (2 * w) := ht.trans_le (min_le_right _ _)
  apply (ramp_eq_one_iff hw _).mpr
  have hh := (lt_div_iff₀ (show 0 < 2 * w by positivity)).mp hd
  linarith only [hh]

/-- The inward-shifted ramp has the same order of spatial error as
the ramp in line 5275. -/
public theorem innerProfile_indicator_error {k N : ℕ} [NeZero N] {r : ℕ}
    (hr : k = 2 * r) {w : ℝ} (hw : 1 ≤ w) (y : TorusSite N) :
    normSqSites (fun x => innerProfile r w y x -
      ((k + 1 : ℕ) : ℝ) * blockAvg (k + 1) N y x) ≤ 128 * w / ((k + 1 : ℕ) : ℝ) := by
  let s := ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by positivity
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hpt (x : TorusSite ((k + 1) * N)) :
      (innerProfile r w y x - s * blockAvg (k + 1) N y x) ^ 2 ≤
        4 * (interiorProfile r (2 * w) y x - s * blockAvg (k + 1) N y x) ^ 2 := by
    obtain ⟨⟨z,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
    unfold innerProfile
    rw [interiorCutoff_at, interiorProfile_at,
      show s * blockAvg (k + 1) N y (blockPoint r z p) =
        if z = y then (s ^ 2)⁻¹ else 0 from indicator_at hr y z p]
    by_cases hz : z = y
    · simp only [hz, ite_true]
      let u := ramp (2 * w) (depth p)
      change ((s ^ 2)⁻¹ * max 0 (2 * u - 1) - (s ^ 2)⁻¹) ^ 2 ≤
        4 * ((s ^ 2)⁻¹ * u - (s ^ 2)⁻¹) ^ 2
      have hU := ramp_mem_Icc (show 0 ≤ 2 * w by positivity) (depth p)
      have hnon : 0 ≤ (s ^ 2)⁻¹ := by positivity
      have hmax : max 0 (2 * u - 1) ≤ 1 := max_le zero_le_one (by linarith only [hU.2])
      have hle : (s ^ 2)⁻¹ * max 0 (2 * u - 1) ≤ (s ^ 2)⁻¹ :=
        mul_le_of_le_one_right hnon hmax
      have hramp : (s ^ 2)⁻¹ * u ≤ (s ^ 2)⁻¹ := mul_le_of_le_one_right hnon hU.2
      have hn := mul_le_mul_of_nonneg_left (le_max_right 0 (2 * u - 1)) hnon
      rw [← sq_abs ((s ^ 2)⁻¹ * max 0 (2 * u - 1) - (s ^ 2)⁻¹),
        ← sq_abs ((s ^ 2)⁻¹ * u - (s ^ 2)⁻¹), abs_of_nonpos (sub_nonpos.mpr hle),
        abs_of_nonpos (sub_nonpos.mpr hramp), show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
      exact pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr hle)) (by linarith only [hn]) 2
    · simp [hz]
  unfold normSqSites
  calc
    _ ≤ ∑ x, 4 * (interiorProfile r (2 * w) y x - s * blockAvg (k + 1) N y x) ^ 2 :=
      Finset.sum_le_sum fun x _ => hpt x
    _ ≤ 4 * (16 * (2 * w) / s) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (interiorProfile_indicator_error hr (by linarith) y) (by norm_num)
    _ = _ := by ring

/-- The inward-shifted ramp has the same order of spatial energy
as the original profile. -/
public theorem innerProfile_gradSq_le {k N : ℕ} [NeZero N] (hN : 1 < N)
    (r : ℕ) {w : ℝ} (hw : 1 ≤ w) (y : TorusSite N) :
    gradSqSites (innerProfile (k := k) r w y) ≤ 192 / (((k + 1 : ℕ) : ℝ) * w) := by
  let s := ((k + 1 : ℕ) : ℝ)
  have hs : 0 < s := by positivity
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hpt (x : TorusSite ((k + 1) * N)) (i : Fin 4) :
      (innerProfile r w y (x + unitSite i) - innerProfile r w y x) ^ 2 ≤
        4 * (interiorProfile r (2 * w) y (x + unitSite i) - interiorProfile r (2 * w) y x) ^ 2 := by
    let r₁ := interiorProfile r (2 * w) y (x + unitSite i)
    let r₂ := interiorProfile r (2 * w) y x
    change ((s ^ 2)⁻¹ * max 0 (2 * (s ^ 2 * r₁) - 1) -
      (s ^ 2)⁻¹ * max 0 (2 * (s ^ 2 * r₂) - 1)) ^ 2 ≤ 4 * (r₁ - r₂) ^ 2
    rw [← mul_sub]
    rw [← sq_abs ((s ^ 2)⁻¹ * (max 0 (2 * (s ^ 2 * r₁) - 1) - max 0 (2 * (s ^ 2 * r₂) - 1))),
      abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
      ← sq_abs (r₁ - r₂), show (4 : ℝ) = 2 ^ 2 by norm_num, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h := abs_max_sub_max_le_abs (2 * (s ^ 2 * r₁) - 1) (2 * (s ^ 2 * r₂) - 1) (0 : ℝ)
    rw [max_comm _ 0, max_comm _ 0,
      show 2 * (s ^ 2 * r₁) - 1 - (2 * (s ^ 2 * r₂) - 1) = (2 * s ^ 2) * (r₁ - r₂) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s ^ 2)] at h
    refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg _))).trans_eq ?_
    field_simp [hs.ne']
  have hB := interiorProfile_gradSq_le (k := k) hN r (show 1 ≤ 2 * w by linarith) y
  unfold gradSqSites at hB ⊢
  calc
    _ ≤ ∑ x, ∑ i : Fin 4, 4 * (interiorProfile r (2 * w) y (x + unitSite i) -
        interiorProfile r (2 * w) y x) ^ 2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => hpt x i
    _ ≤ 4 * (96 / (s * (2 * w))) := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by
      change 4 * (96 / (s * (2 * w))) = 192 / (s * w)
      field_simp [hs.ne', hw₀.ne']
      ring

/-- All values of the inward-shifted profile lie between zero and
the normalized height. -/
public theorem innerProfile_nonneg_le {k N : ℕ} [NeZero N] (r : ℕ)
    {w : ℝ} (hw : 0 ≤ w) (y : TorusSite N) (x : TorusSite ((k + 1) * N)) :
    0 ≤ innerProfile r w y x ∧ innerProfile r w y x ≤ (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
  obtain ⟨_, _, hcut⟩ := interiorCutoff_range r (show 0 ≤ 2 * w by positivity) x
  have h := (hcut y).2
  unfold innerProfile
  exact ⟨mul_nonneg (by positivity) (le_max_left _ _),
    mul_le_of_le_one_right (by positivity) (max_le zero_le_one (by linarith))⟩

/-- A nonzero value of the inward-shifted profile lies in the same
block as the unshifted profile used to construct it. -/
public theorem innerProfile_ne_zero_imp {k N : ℕ} [NeZero N] (r : ℕ) (w : ℝ)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N)) :
    innerProfile r w y x ≠ 0 → interiorProfile r (2 * w) y x ≠ 0 := by
  intro hi h
  exact hi (by simp [innerProfile, interiorCutoff, h])

/-- Every nonzero inward-shifted profile lies within its block. -/
public theorem innerProfile_inBlock {k N : ℕ} [NeZero N] {r : ℕ} (hr : k = 2 * r) (w : ℝ)
    (y : TorusSite N) (x : TorusSite ((k + 1) * N)) :
    innerProfile r w y x ≠ 0 → inBlock (k + 1) y x := by
  obtain ⟨⟨t, δ⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  intro hn
  have hh := innerProfile_ne_zero_imp r w y _ hn
  rw [interiorProfile_at] at hh
  have hty : t = y := by
    by_contra hty
    exact hh (ite_eq_right hty)
  exact (inBlock_iff_coordinates hr _ _).mpr ⟨δ, by rw [hty]⟩

/-- The set of nonzero profiles at a given site has at most one
member. -/
public theorem innerProfile_disjoint_at {k N : ℕ} [NeZero N]
    (r : ℕ) (w : ℝ) {y z : TorusSite N} (hyz : y ≠ z) (x : TorusSite ((k + 1) * N)) :
    innerProfile r w y x = 0 ∨ innerProfile r w z x = 0 := by
  obtain ⟨⟨a,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  by_cases ha : a = y
  · right
    unfold innerProfile
    rw [interiorCutoff_at, ite_eq_right (ha.trans_ne hyz)]
    simp
  · left
    unfold innerProfile
    rw [interiorCutoff_at, ite_eq_right ha]
    simp

/-- At every bond, different inward-shifted profiles have
no cross terms. -/
public theorem innerProfiles_separated {k N : ℕ} [NeZero N]
    (r : ℕ) (w : ℝ) (y z : TorusSite N) (hyz : y ≠ z)
    (x : TorusSite ((k + 1) * N)) (i : Fin 4) :
    innerProfile r w y x = 0 ∨ innerProfile r w z (x + unitSite i) = 0 := by
  rcases interiorProfiles_separated r (2 * w) y z hyz x i with hy | hz
  · exact Or.inl (not_ne_iff.mp (fun h => innerProfile_ne_zero_imp r w y x h hy))
  · exact Or.inr (not_ne_iff.mp (fun h => innerProfile_ne_zero_imp r w z _ h hz))

/-- The inward-shifted profile also has squared spatial norm
at most one. -/
public theorem innerProfile_normSq_le {k N : ℕ} [NeZero N]
    (r : ℕ) {w : ℝ} (hw : 0 ≤ w) (y : TorusSite N) :
    normSqSites (innerProfile (k := k) r w y) ≤ 1 := by
  refine le_trans ?_ (interiorProfile_normSq_le (k := k) r (show 0 ≤ 2 * w by positivity) y)
  unfold normSqSites
  refine Finset.sum_le_sum fun x _ => pow_le_pow_left₀ (innerProfile_nonneg_le r hw y x).1 ?_ _
  obtain ⟨⟨z,p⟩, rfl⟩ := (blockPoint_bijective r).surjective x
  unfold innerProfile
  rw [interiorCutoff_at, interiorProfile_at]
  by_cases hz : z = y
  · rw [ite_eq_left hz, ite_eq_left hz]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := ramp_mem_Icc (show 0 ≤ 2 * w by positivity) (depth p)
    exact max_le h.1 (by linarith only [h.2])
  · rw [ite_eq_right hz, ite_eq_right hz]
    simp

end Phi44.Proofs.TwoGrad
