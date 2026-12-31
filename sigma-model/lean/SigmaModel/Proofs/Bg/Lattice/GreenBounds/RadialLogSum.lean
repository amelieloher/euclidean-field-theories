module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EnergyBounds
public import SigmaModel.Proofs.Bg.Kernels.LogSum.LatticeLogSum

/-!
# The logarithmic radial sum

At L2606–L2610 the disk sum has the same leading logarithm as the
centered square sum, with a bounded discrepancy in the outer annulus.
-/

public section

namespace SigmaModel.Bg.GreenBounds

/-- Nonzero representatives within one quarter period. -/
@[expose] noncomputable def innerGreenSites (s : ℕ) [NeZero s] : Finset (Site s s) :=
  Finset.univ.filter fun x => 1 ≤ latticeRadius (centeredSite x) ∧
    latticeRadius (centeredSite x) ≤ (s : ℝ) / 4

private theorem centeredSite_zero (s : ℕ) : centeredSite (0 : Site s s) = 0 := by
  ext i
  fin_cases i <;> simp [centeredSite]

private theorem centeredSite_ne_zero (s : ℕ) [NeZero s] {x : Site s s} (hx : x ≠ 0) :
    centeredSite x ≠ 0 := by
  intro he
  apply hx
  rw [← reduce_centeredSite s x, he, map_zero]

private theorem torusMomentum_sq_sum (s : ℕ) [NeZero s] (x : Site s s) :
    (∑ i, torusMomentum x i ^ 2) =
      ((2 * Real.pi) ^ 2 / (s : ℝ) ^ 2) * latticeRadius (centeredSite x) ^ 2 := by
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  rw [latticeRadius_sq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [torusMomentum, centeredSite, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp

private theorem square_harmonic_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℕ) [NeZero s],
      |(∑ x ∈ Finset.univ.erase (0 : Site s s), (latticeRadius (centeredSite x) ^ 2)⁻¹) -
        2 * Real.pi * Real.log s| ≤ C := by
  obtain ⟨B, hB, hb⟩ := LatticeLogSum.proof
  refine ⟨(2 * Real.pi) ^ 2 * B, by positivity, ?_⟩
  intro s _
  have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
  have h := hb s
  have hEq :
      (∑ k ∈ Finset.univ.erase (0 : Site s s), (∑ i, torusMomentum k i ^ 2)⁻¹) /
        (s : ℝ) ^ 2 =
      (∑ k ∈ Finset.univ.erase (0 : Site s s), (latticeRadius (centeredSite k) ^ 2)⁻¹) /
        (2 * Real.pi) ^ 2 := by
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hp : 0 < latticeRadius (centeredSite k) :=
      zero_lt_one.trans_le
        (latticeRadius_ge_one (centeredSite_ne_zero s (Finset.ne_of_mem_erase hk)))
    rw [torusMomentum_sq_sum]
    field_simp [Real.pi_ne_zero, hp.ne']
  rw [hEq] at h
  have hC : 0 < (2 * Real.pi) ^ 2 := by positivity
  have he :
      (∑ k ∈ Finset.univ.erase (0 : Site s s), (latticeRadius (centeredSite k) ^ 2)⁻¹) -
          2 * Real.pi * Real.log s =
        (2 * Real.pi) ^ 2 *
          ((∑ k ∈ Finset.univ.erase (0 : Site s s), (latticeRadius (centeredSite k) ^ 2)⁻¹) /
            (2 * Real.pi) ^ 2 - Real.log s / (2 * Real.pi)) := by
    field_simp [Real.pi_ne_zero]
  rw [he, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left h hC.le

private theorem inner_green_box (s : ℕ) [NeZero s] (hs : 3 ≤ s) :
    ∃ m : ℕ, ∃ _hm : NeZero m, (s : ℝ) ≤ 8 * (m : ℝ) ∧ m ≤ s ∧
      ∃ S : Finset (Site s s), S ⊆ innerGreenSites s ∧
        (∑ x ∈ S, (latticeRadius (centeredSite x) ^ 2)⁻¹) =
          (∑ x ∈ Finset.univ.erase (0 : Site m m), (latticeRadius (centeredSite x) ^ 2)⁻¹) ∧
        ∀ x ∈ innerGreenSites s \ S, (m : ℝ) / 2 ≤ latticeRadius (centeredSite x) := by
  classical
  let m := max 1 (s / 4)
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
  let _ : NeZero m := ⟨hm0.ne'⟩
  have hmS : m ≤ s := max_le (by omega) (Nat.div_le_self _ _)
  have hmB : s ≤ 8 * m := by
    have h : s / 4 ≤ m := le_max_right .. 
    omega
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hrep (x : Site m m) : latticeRadius (centeredSite x) ≤ (s : ℝ) / 4 := by
    by_cases hm₁ : m = 1
    · revert x
      rw [hm₁]
      intro x
      have h : x = 0 := Subsingleton.elim _ _
      rw [h, centeredSite_zero]
      have := latticeRadius_nonneg (0 : Lattice)
      have hz : latticeRadius (0 : Lattice) = 0 := by
        have he : (fun i : Fin 2 => (((0 : Lattice) i : ℤ) : ℝ)) = 0 := by funext i; simp
        rw [latticeRadius, he, WithLp.toLp_zero, norm_zero]
      rw [hz]
      positivity
    · have h : m ≤ s / 4 := by dsimp [m] at hm₁ ⊢; omega
      exact (latticeRadius_centeredSite_le m x).trans (by
        nlinarith only [show 4 * (m : ℝ) ≤ s by exact_mod_cast (show 4 * m ≤ s by omega)])
  have he (x : Site m m) :
      centeredSite (reduceSite s s (centeredSite x)) = centeredSite x :=
    centeredSite_reduce_of_radius_lt s _ ((hrep x).trans_lt (by linarith))
  let e : Site m m ↪ Site s s :=
    ⟨fun x => reduceSite s s (centeredSite x), fun {x y} h => by
      have hh := congrArg centeredSite h
      change centeredSite (reduceSite s s (centeredSite x)) =
        centeredSite (reduceSite s s (centeredSite y)) at hh
      rw [he, he] at hh
      simpa only [reduce_centeredSite] using congrArg (reduceSite m m) hh⟩
  let S := (Finset.univ.erase (0 : Site m m)).map e
  refine ⟨m, inferInstance, by exact_mod_cast hmB, hmS, S, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    rw [innerGreenSites, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    change 1 ≤ latticeRadius (centeredSite (reduceSite s s (centeredSite x))) ∧
      latticeRadius (centeredSite (reduceSite s s (centeredSite x))) ≤ (s : ℝ) / 4
    rw [he]
    exact ⟨latticeRadius_ge_one (centeredSite_ne_zero m (Finset.ne_of_mem_erase hx)), hrep x⟩
  · dsimp only [S]
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => by
      change (latticeRadius (centeredSite (reduceSite s s (centeredSite x))) ^ 2)⁻¹ = _
      rw [he]
  · intro x hx
    rw [Finset.mem_sdiff] at hx
    by_contra! hn
    apply hx.2
    let y := reduceSite m m (centeredSite x)
    have hy := centeredSite_reduce_of_radius_lt m _ hn
    have hR : 1 ≤ latticeRadius (centeredSite x) := (Finset.mem_filter.mp hx.1).2.1
    have hy₀ : y ≠ 0 := by
      intro h0
      change centeredSite y = centeredSite x at hy
      rw [h0, centeredSite_zero] at hy
      rw [← hy] at hR
      have hZ : latticeRadius (0 : Lattice) = 0 := by
        have he : (fun i : Fin 2 => (((0 : Lattice) i : ℤ) : ℝ)) = 0 := by funext i; simp
        rw [latticeRadius, he, WithLp.toLp_zero, norm_zero]
      linarith only [hR, hZ]
    refine Finset.mem_map.mpr ⟨y, Finset.mem_erase.mpr ⟨hy₀, Finset.mem_univ _⟩, ?_⟩
    change reduceSite s s (centeredSite y) = x
    rw [hy, reduce_centeredSite]

/-- The truncated radial inverse-square lattice sum has leading coefficient `2π`. -/
theorem radial_harmonic_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      |(∑ x ∈ innerGreenSites s, (latticeRadius (centeredSite x) ^ 2)⁻¹) -
        2 * Real.pi * Real.log s| ≤ C := by
  classical
  obtain ⟨B, hB, hb⟩ := square_harmonic_sum
  let C := B + 256 + 2 * Real.pi * Real.log 8
  have hlog : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s _ hs
  obtain ⟨m, hm, hm₁, hm₂, S, hS, hEq, hcomp⟩ := inner_green_box s hs
  let p (x : Site s s) := (latticeRadius (centeredSite x) ^ 2)⁻¹
  let I := innerGreenSites s
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast NeZero.pos s
  have hm₀ : 0 < (m : ℝ) := by exact_mod_cast NeZero.pos m
  have ht : |(∑ x ∈ I, p x) - ∑ x ∈ S, p x| ≤ 256 := by
    rw [← Finset.sum_sdiff hS, add_sub_cancel_right,
      abs_of_nonneg (Finset.sum_nonneg fun x _ => by dsimp [p]; positivity)]
    have hf (x : Site s s) (hx : x ∈ I \ S) : p x ≤ 256 / (s : ℝ) ^ 2 := by
      have hR : (s : ℝ) / 16 ≤ latticeRadius (centeredSite x) := by
        linarith only [hm₁, hcomp x hx]
      calc
        _ ≤ (((s : ℝ) / 16) ^ 2)⁻¹ := by
          have h : 0 < latticeRadius (centeredSite x) :=
            (by positivity : 0 < (s : ℝ) / 16).trans_le hR
          exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
            (pow_le_pow_left₀ (by positivity) hR _)
        _ = _ := by rw [div_pow, inv_div]; norm_num
    refine (Finset.sum_le_sum hf).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((I \ S).card : ℝ) ≤ (s : ℝ) ^ 2 := by
      have h := Finset.card_le_univ (I \ S)
      simp only [Fintype.card_prod, ZMod.card] at h
      exact_mod_cast (by simpa only [pow_two] using h : (I \ S).card ≤ s ^ 2)
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
  have hlog' : |Real.log m - Real.log s| ≤ Real.log 8 := by
    have hsm : (s : ℝ) / (m : ℝ) ≤ 8 :=
      (div_le_iff₀ hm₀).mpr (by linarith only [hm₁])
    have hms : (m : ℝ) ≤ s := by exact_mod_cast hm₂
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hm₀ hms)), neg_sub,
      ← Real.log_div hs₀.ne' hm₀.ne']
    exact Real.log_le_log (by positivity) hsm
  have hd :
      |(∑ x ∈ S, p x) - 2 * Real.pi * Real.log m| ≤ B := by
    dsimp [p]
    rw [hEq]
    exact hb m
  have h := (abs_sub_le (∑ x ∈ I, p x) (∑ x ∈ S, p x) (2 * Real.pi * Real.log s)).trans
      (add_le_add ht (abs_sub_le _ (2 * Real.pi * Real.log m) _))
  have hj : |2 * Real.pi * Real.log m - 2 * Real.pi * Real.log s| ≤
      2 * Real.pi * Real.log 8 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left hlog' (by positivity)
  refine h.trans ((add_le_add (le_refl _) (add_le_add hd hj)).trans_eq ?_)
  unfold C
  ring

end SigmaModel.Bg.GreenBounds
