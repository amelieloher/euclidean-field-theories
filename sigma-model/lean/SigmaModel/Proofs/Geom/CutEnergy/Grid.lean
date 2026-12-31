module

public import SigmaModel.Proofs.Bg.Lattice.Cell.Geometry
public import Mathlib.Data.Fintype.Pi

/-! Counting translated lattice sites, for P2:L3976 and L3986. -/

public section

namespace SigmaModel.CutEnergy

open Set

/-- A finite box covering all the translated unit grid points in a ball. -/
theorem grid_cover (a : Amb 2) {R : ℝ} (hR : 0 ≤ R) :
    ∃ S : Finset Bg.Lattice, (S.card : ℝ) ≤ (2 * R + 3)^2 ∧
      ∀ z : Bg.Lattice, ‖a + WithLp.toLp 2 (fun i => (z i : ℝ))‖ ≤ R → z ∈ S := by
  classical
  let l (i : Fin 2) := ⌊-R - a i⌋
  let u (i : Fin 2) := ⌈R - a i⌉
  let S := Fintype.piFinset (fun i => Finset.Icc (l i) (u i))
  have hcard (i : Fin 2) : ((Finset.Icc (l i) (u i)).card : ℝ) ≤ 2 * R + 3 := by
    have hlu : l i ≤ u i := by
      have hl := Int.floor_le (-R - a i)
      have hu := Int.le_ceil (R - a i)
      exact_mod_cast (show (l i : ℝ) ≤ (u i : ℝ) by dsimp [l, u]; linarith)
    have hn : 0 ≤ u i + 1 - l i := by omega
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg hn]
    push_cast
    dsimp [u, l]
    linarith [Int.ceil_lt_add_one (R - a i), Int.lt_floor_add_one (-R - a i)]
  refine ⟨S, ?_, ?_⟩
  · rw [show S = Fintype.piFinset (fun i => Finset.Icc (l i) (u i)) from rfl,
      Fintype.card_piFinset, Fin.prod_univ_two, Nat.cast_mul, pow_two]
    exact mul_le_mul (hcard 0) (hcard 1) (by positivity) (by positivity)
  · intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    have hc : |a i + (z i : ℝ)| ≤ R := by
      exact (PiLp.norm_apply_le (a + WithLp.toLp 2 (fun i => (z i : ℝ))) i).trans hz
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    apply Finset.mem_Icc.mpr
    constructor
    · have := Int.floor_le (-R - a i)
      exact_mod_cast (show (l i : ℝ) ≤ (z i : ℝ) by dsimp [l]; linarith)
    · have := Int.le_ceil (R - a i)
      exact_mod_cast (show (z i : ℝ) ≤ (u i : ℝ) by dsimp [u]; linarith)

open MeasureTheory

/-- A unit-grid Riemann estimate for a Lipschitz function supported in a ball. -/
theorem grid_riemann (f : Amb 2 → ℝ) (hf : Continuous f) (a : Amb 2)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hz : ∀ x, R < ‖x‖ → f x = 0)
    (hlip : ∀ x y, |f x - f y| ≤ L * ‖x - y‖) :
    Summable (fun z : Bg.Lattice => f (a + WithLp.toLp 2 (fun i => (z i : ℝ)))) ∧
      Integrable f ∧
      |(∑' z : Bg.Lattice, f (a + WithLp.toLp 2 (fun i => (z i : ℝ)))) -
        ∫ x, f x| ≤ (2 * R + 7)^2 * (2 * L) := by
  classical
  let c (z : Bg.Lattice) := a + WithLp.toLp 2 (fun i => (z i : ℝ))
  let g (z : Bg.Lattice) := f (c z)
  let m (z : Bg.Lattice) := ∫ x in Bg.gridCell a 1 z, f x
  have hcell (z : Bg.Lattice) : Bg.gridCell a 1 z = Bg.planeCell (c z) 1 := by
    simp [Bg.gridCell, c]
  have hcorner (z : Bg.Lattice) : c z ∈ Bg.gridCell a 1 z := by
    rw [hcell]
    intro i
    exact ⟨le_rfl, by linarith⟩
  have hdist (z : Bg.Lattice) (x : Amb 2) (hx : x ∈ Bg.gridCell a 1 z) :
      ‖x - c z‖ ≤ 2 := by
    have hc := hcorner z
    rw [hcell] at hc hx
    have hb := Bg.Cell.norm_sq_sub_le hx hc
    norm_num at hb
    nlinarith [norm_nonneg (x - c z)]
  have hi : Integrable f := hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) (by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_of_not_gt fun h => hx (hz x h)))
  obtain ⟨S, hS, hcover⟩ := grid_cover a (show 0 ≤ R + 2 by linarith)
  have hzero (z : Bg.Lattice) (h : z ∉ S) : g z = 0 ∧ m z = 0 := by
    have hc : R + 2 < ‖c z‖ := lt_of_not_ge fun h' => h (hcover z h')
    refine ⟨hz _ (by linarith), ?_⟩
    have hx (x : Amb 2) (hx : x ∈ Bg.gridCell a 1 z) : f x = 0 := by
      apply hz
      have hb := hdist z x hx
      have ht' : ‖c z‖ ≤ ‖c z - x‖ + ‖x‖ := by
        simpa using (norm_add_le (c z - x) x)
      rw [norm_sub_rev] at ht'
      linarith
    unfold m
    rw [setIntegral_congr_fun (Bg.Cell.measurableSet_gridCell _ _ _) hx]
    simp
  have hg : Summable g := summable_of_ne_finset_zero fun z hz => (hzero z hz).1
  have hm := Bg.Cell.hasSum_gridIntegral a (by norm_num : (0 : ℝ) < 1) hi
  have hlocal (z : Bg.Lattice) : |g z - m z| ≤ 2 * L := by
    have harea : volume.real (Bg.gridCell a 1 z) = 1 := by
      rw [hcell, Bg.Cell.volumeReal_planeCell _ (by norm_num)]
      norm_num
    have hvol : volume (Bg.gridCell a 1 z) < ⊤ := by
      rw [hcell, Bg.Cell.volume_planeCell _ (by norm_num)]
      exact ENNReal.ofReal_lt_top
    have hconst : (∫ _ in Bg.gridCell a 1 z, g z) = g z := by
      rw [setIntegral_const, harea, one_smul]
    have hci : IntegrableOn (fun _ : Amb 2 => g z) (Bg.gridCell a 1 z) :=
      integrableOn_const hvol.ne
    rw [← hconst, ← integral_sub hci hi.integrableOn]
    have hb := norm_setIntegral_le_of_norm_le_const hvol
      (f := fun x => g z - f x) (C := 2 * L) (fun x hx => by
        rw [Real.norm_eq_abs]
        calc
          |g z - f x| ≤ L * ‖c z - x‖ := hlip _ _
          _ ≤ 2 * L := by rw [norm_sub_rev]; nlinarith [hdist z x hx])
    simpa [Real.norm_eq_abs, harea] using hb
  refine ⟨hg, hi, ?_⟩
  change |(∑' z, g z) - ∫ x, f x| ≤ _
  rw [← hm.tsum_eq, tsum_eq_sum (fun z hz => (hzero z hz).1),
    tsum_eq_sum (fun z hz => (hzero z hz).2), ← Finset.sum_sub_distrib]
  calc
    |∑ z ∈ S, (g z - m z)| ≤ ∑ z ∈ S, |g z - m z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ S, 2 * L := Finset.sum_le_sum fun z _ => hlocal z
    _ = (S.card : ℝ) * (2 * L) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by convert hS using 1; ring) (by positivity)

end SigmaModel.CutEnergy
