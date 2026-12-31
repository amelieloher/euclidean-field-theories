module

public import Phi44.Defs.S8b.Waves
public import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-! A uniform discrete bound for the inverse-square singularity in the
Riemann sums at paper line 3352. -/

namespace Phi44.Proofs

private def gridCube (r : ℕ) : Finset Site :=
  Finset.Icc (fun _ => -(r : ℤ)) (fun _ => (r : ℤ))

private theorem mem_gridCube {r : ℕ} {z : Site} :
    z ∈ gridCube r ↔ ∀ i, (z i).natAbs ≤ r := by
  change _ ∈ Finset.Icc _ _ ↔ _
  rw [Finset.mem_Icc]
  constructor
  · intro h i
    have hh := abs_le.mpr ⟨h.1 i, h.2 i⟩
    rw [Int.abs_eq_natAbs] at hh
    exact Int.ofNat_le.mp hh
  · intro h
    have hh (i : Fin 4) : |z i| ≤ (r : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h i
    exact ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

private theorem gridCube_card (r : ℕ) : (gridCube r).card = (2 * r + 1) ^ 4 := by
  unfold gridCube
  rw [Pi.card_Icc]
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem grid_shell_card (r : ℕ) :
    (((gridCube (r + 1) \ gridCube r).card : ℕ) : ℝ) ≤ 80 * ((r : ℝ) + 1) ^ 3 := by
  have hsub : gridCube r ⊆ gridCube (r + 1) := by
    intro z hz
    exact mem_gridCube.mpr fun i => (mem_gridCube.mp hz i).trans (Nat.le_succ r)
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [gridCube_card r, gridCube_card (r + 1)] at hc
  have he := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at he
  have hr : 1 ≤ (r : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have ht := mul_nonneg (show 0 ≤ (r : ℝ) by positivity)
    (show 0 ≤ ((r : ℝ) + 1) * ((r : ℝ) + 2) by positivity)
  nlinarith only [he, hr, ht]

private theorem grid_shell_inverse_square (r : ℕ) {z : Site}
    (hz : z ∈ gridCube (r + 1) \ gridCube r) :
    (∑ i, (z i : ℝ) ^ 2)⁻¹ ≤ (((r : ℝ) + 1) ^ 2)⁻¹ := by
  have hout := (Finset.mem_sdiff.mp hz).2
  rw [mem_gridCube] at hout
  push Not at hout
  obtain ⟨i, hi⟩ := hout
  have habs : (r : ℝ) + 1 ≤ |(z i : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Nat.succ_le_of_lt hi
  refine inv_anti₀ (by positivity) ?_
  calc
    _ ≤ (z i : ℝ) ^ 2 := by
      rw [← sq_abs (z i : ℝ)]
      exact pow_le_pow_left₀ (by positivity) habs 2
    _ ≤ _ := Finset.single_le_sum (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i)

/-- The four-dimensional reciprocal-square sum over a cube of integer
momenta grows at most quadratically in its radius. -/
public theorem coupling_grid_cube_inverse_square (r : ℕ) :
    (∑ z ∈ Finset.Icc (fun _ : Fin 4 => -(r : ℤ)) (fun _ => (r : ℤ)),
      (∑ i, (z i : ℝ) ^ 2)⁻¹) ≤ 40 * (r : ℝ) * ((r : ℝ) + 1) := by
  classical
  let f (z : Site) := (∑ i, (z i : ℝ) ^ 2)⁻¹
  change ∑ z ∈ gridCube r, f z ≤ _
  induction r with
  | zero =>
    have hz : gridCube 0 = {0} := by
      ext z
      rw [mem_gridCube, Finset.mem_singleton]
      simp only [Nat.le_zero, Int.natAbs_eq_zero, funext_iff, Pi.zero_apply]
    rw [hz, Finset.sum_singleton]
    simp [f]
  | succ r ih =>
    have hsub : gridCube r ⊆ gridCube (r + 1) := by
      intro z hz
      exact mem_gridCube.mpr fun i => (mem_gridCube.mp hz i).trans (Nat.le_succ r)
    have htail :
        (∑ z ∈ gridCube (r + 1) \ gridCube r, f z) ≤ 80 * ((r : ℝ) + 1) := by
      calc
        _ ≤ ∑ _ ∈ gridCube (r + 1) \ gridCube r, (((r : ℝ) + 1) ^ 2)⁻¹ :=
          Finset.sum_le_sum fun _ hz => grid_shell_inverse_square r hz
        _ ≤ (80 * ((r : ℝ) + 1) ^ 3) * (((r : ℝ) + 1) ^ 2)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (grid_shell_card r) (by positivity)
        _ = _ := by
          have hr : (0 : ℝ) < (r : ℝ) + 1 := by positivity
          field_simp [hr.ne']
    rw [← Finset.sum_sdiff hsub, Nat.cast_succ]
    nlinarith only [ih, htail]

/-- The singular portion of the grid sum is controlled by the integer cube
containing the centered grid indices. For physical radius δ, take the
integer radius to be the floor of δ times N divided by 2π. -/
public theorem coupling_grid_inverse_square_tail (N : ℕ) [NeZero N] (r : ℕ) :
    (∑ j ∈ Finset.univ.filter (fun j : TorusSite N =>
      momNorm j ≤ 2 * Real.pi / (N : ℝ) * r), ((momNorm j) ^ 2)⁻¹) ≤
      ((N : ℝ) / (2 * Real.pi)) ^ 2 * (40 * (r : ℝ) * ((r : ℝ) + 1)) := by
  classical
  let d : ℝ := 2 * Real.pi / (N : ℝ)
  let coord (j : TorusSite N) : Site := fun i => (j i).valMinAbs
  let S := Finset.univ.filter (fun j : TorusSite N => momNorm j ≤ d * r)
  let f (z : Site) := (∑ i, (z i : ℝ) ^ 2)⁻¹
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hi : Function.Injective coord :=
    fun _ _ h => funext fun i => ZMod.injective_valMinAbs (congrFun h i)
  have hsq (j : TorusSite N) : (momNorm j) ^ 2 = d ^ 2 * ∑ i, (coord j i : ℝ) ^ 2 := by
    unfold momNorm
    rw [Real.sq_sqrt (by positivity), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [d, coord]
    rw [← mul_pow]
    ring
  have hsub : S.image coord ⊆ gridCube r := by
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    apply mem_gridCube.mpr
    intro i
    have hcut : momNorm j ≤ d * r := (Finset.mem_filter.mp hj).2
    have hsq' : (momNorm j) ^ 2 ≤ (d * r) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hcut 2
    rw [hsq, mul_pow, mul_le_mul_iff_right₀ (sq_pos_of_pos hd)] at hsq'
    have hsingle := Finset.single_le_sum (f := fun a => (coord j a : ℝ) ^ 2)
      (fun a _ => sq_nonneg (coord j a : ℝ)) (Finset.mem_univ i)
    have h := hsingle.trans hsq'
    rw [← sq_abs (coord j i : ℝ)] at h
    have hc : |(coord j i : ℝ)| ≤ (r : ℝ) := by
      nlinarith only [h, abs_nonneg (coord j i : ℝ), Nat.cast_nonneg (α := ℝ) r]
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at hc
    exact_mod_cast hc
  change (∑ j ∈ S, ((momNorm j) ^ 2)⁻¹) ≤ _
  simp_rw [hsq, mul_inv, ← inv_pow]
  change (∑ j ∈ S, d⁻¹ ^ 2 * f (coord j)) ≤ _
  rw [← Finset.mul_sum, ← Finset.sum_image (fun _ _ _ _ h => hi h)]
  have he : d⁻¹ = (N : ℝ) / (2 * Real.pi) := by dsimp only [d]; rw [inv_div]
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun z _ _ => inv_nonneg.mpr (Finset.sum_nonneg fun i _ => sq_nonneg (z i : ℝ)))).trans
      (coupling_grid_cube_inverse_square r)

/-- A shrinking neighborhood contributes quadratically in its radius and
the mesh size to the normalized grid average. -/
public theorem coupling_grid_inverse_square_small_ball (N : ℕ) [NeZero N] {δ : ℝ}
    (hδ : 0 ≤ δ) :
    (N : ℝ)⁻¹ ^ 4 * (∑ j ∈ Finset.univ.filter (fun j : TorusSite N => momNorm j ≤ δ),
      ((momNorm j) ^ 2)⁻¹) ≤ 40 * (δ + 2 * (N : ℝ)⁻¹) ^ 2 := by
  let d : ℝ := 2 * Real.pi / (N : ℝ)
  let r := ⌈δ / d⌉₊
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.one_le_pi_div_two]
  have hcut : δ ≤ d * r := by
    have hh : δ / d ≤ (r : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hd).mp hh |>.trans_eq (mul_comm _ _)
  have hden : 0 < 2 * Real.pi := by positivity
  have hrat : (N : ℝ) / (2 * Real.pi) ≤ N := div_le_self hN.le hπ
  have hr : (r : ℝ) + 1 ≤ δ * N + 2 := by
    have hceil : (r : ℝ) ≤ δ / d + 1 := by
      have hh := Nat.ceil_le_floor_add_one (δ / d)
      have hh' : (r : ℝ) ≤ (⌊δ / d⌋₊ : ℝ) + 1 := by exact_mod_cast hh
      linarith only [hh', Nat.floor_le (div_nonneg hδ hd.le)]
    have he : δ / d = δ * ((N : ℝ) / (2 * Real.pi)) := by
      dsimp only [d]
      rw [div_eq_mul_inv δ, inv_div]
    rw [he] at hceil
    linarith only [hceil, mul_le_mul_of_nonneg_left hrat hδ]
  have htail :
      (∑ j ∈ Finset.univ.filter (fun j : TorusSite N => momNorm j ≤ δ), ((momNorm j) ^ 2)⁻¹) ≤
        ((N : ℝ) / (2 * Real.pi)) ^ 2 * (40 * (r : ℝ) * ((r : ℝ) + 1)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (coupling_grid_inverse_square_tail N r)
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hcut⟩
  have hgeom : 40 * (r : ℝ) * ((r : ℝ) + 1) ≤ 40 * (δ * N + 2) ^ 2 := by
    calc
      _ ≤ 40 * ((r : ℝ) + 1) ^ 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) r]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
  calc
    _ ≤ (N : ℝ)⁻¹ ^ 4 * (((N : ℝ) / (2 * Real.pi)) ^ 2 * (40 * (r : ℝ) * ((r : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (N : ℝ)⁻¹ ^ 4 * ((N : ℝ) ^ 2 * (40 * (δ * N + 2) ^ 2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hrat 2) hgeom (by positivity) (by positivity))
        (by positivity)
    _ = _ := by field_simp [hN.ne']

end Phi44.Proofs
