module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Mob.UpperProfile.Differences

/-! Planar cutoff and its discrete differences, L5573–L5575 and L5653–L5654. -/

public section

namespace SigmaModel.MobUpperProfile

open FiniteDifferences
open Filter Set

noncomputable section

/-- The plane cutoff in coordinates relative to the lower left corner. -/
@[expose] def planeCutoff (ζ : ℝ → ℝ) (s : ℕ) (r : ℝ) (x : Lattice) : ℝ :=
  (ζ ((x 0 + 1 : ℝ) / r) * ζ (((s : ℝ) - x 0) / r)) *
  (ζ ((x 1 + 1 : ℝ) / r) * ζ (((s : ℝ) - x 1) / r))

theorem cutoff_range {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) (t : ℝ) :
    0 ≤ ζ t ∧ ζ t ≤ 1 := by
  constructor
  · by_cases ht : t ≤ 2
    · rw [hζ.2.2.1 t ht]
    · rw [← hζ.2.2.1 2 le_rfl]
      exact hζ.2.1 (le_of_not_ge ht)
  · by_cases ht : 6 ≤ t
    · rw [hζ.2.2.2 t ht]
    · rw [← hζ.2.2.2 6 le_rfl]
      exact hζ.2.1 (le_of_not_ge ht)

theorem cutoff_derivatives {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ j ≤ 3, ∀ x, ‖iteratedDeriv j ζ x‖ ≤ M := by
  classical
  have hcompact (j : Fin 4) : ∃ M : ℝ, ∀ x ∈ Icc (2 : ℝ) 6,
      ‖iteratedDeriv (j : ℕ) ζ x‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn
      (hζ.1.continuous_iteratedDeriv _ (by simp)).continuousOn
  choose M hM using hcompact
  let C := max 1 (∑ j : Fin 4, max 0 (M j))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro j hj x
  by_cases hj0 : j = 0
  · subst j
    rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (cutoff_range hζ x).1]
    exact (cutoff_range hζ x).2.trans (le_max_left _ _)
  by_cases hx : x ∈ Icc (2 : ℝ) 6
  · let i : Fin 4 := ⟨j, by omega⟩
    exact (hM i x hx).trans ((le_max_right 0 (M i)).trans
      ((Finset.single_le_sum (f := fun i : Fin 4 => max 0 (M i))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans (le_max_right _ _)))
  · have he : iteratedDeriv j ζ x = 0 := by
      by_cases hx' : x < 2
      · have hh : ζ =ᶠ[nhds x] (fun _ => 0) :=
          Filter.Eventually.mono (Iio_mem_nhds hx') fun y hy => hζ.2.2.1 y (le_of_lt hy)
        rw [hh.iteratedDeriv_eq j]
        simp
      · have hx'' : 6 < x := by
          exact lt_of_not_ge fun h => hx ⟨le_of_not_gt hx', h⟩
        have hh : ζ =ᶠ[nhds x] (fun _ => 1) :=
          Filter.Eventually.mono (Ioi_mem_nhds hx'') fun y hy => hζ.2.2.2 y (le_of_lt hy)
        rw [hh.iteratedDeriv_eq j]
        simp [iteratedDeriv_const, hj0]
    rw [he, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- Unit coordinate shifts, including the negative direction. -/
@[expose] def unitShifts : Set Lattice := {a | ∀ i, |a i| ≤ 1}

private theorem factor_differences {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ)
    {M r : ℝ} (hr : 0 < r) (hM : ∀ j ≤ 3, ∀ x, ‖iteratedDeriv j ζ x‖ ≤ M)
    (i : Fin 2) (sign c : ℝ) (hsgn : |sign| ≤ 1)
    (w : List Lattice) (hw : w.length ≤ 3) (hs : ∀ a ∈ w, a ∈ unitShifts)
    (x : Lattice) :
    ‖differences (fun y : Lattice => ζ (sign * (y i : ℝ) / r + c)) w x‖ ≤
      M * r⁻¹ ^ w.length := by
  let p : Lattice →+ ℝ :=
    { toFun := fun y => sign * (y i : ℝ) / r
      map_zero' := by simp
      map_add' := by intro a b; simp [mul_add, add_div] }
  change ‖differences (fun y => ζ (p y + c)) w x‖ ≤ _
  rw [differences_affine]
  have hb : ∀ a ∈ w.map p, ‖a‖ ≤ r⁻¹ := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    change |sign * (b i : ℝ) / r| ≤ r⁻¹
    rw [abs_div, abs_mul, abs_of_pos hr, div_eq_mul_inv]
    have hbi : |(b i : ℝ)| ≤ 1 := by exact_mod_cast hs b hb i
    calc
      _ ≤ (1 * 1) * r⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsgn hbi (abs_nonneg _) zero_le_one)
          (inv_nonneg.mpr hr.le)
      _ = _ := by ring
  simpa only [List.length_map] using
    differences_le_of_deriv hζ.1 (w.map p) (inv_nonneg.mpr hr.le) hb
      (by simpa using hM w.length hw) (p x + c)

theorem planeCutoff_differences {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℕ) (r : ℝ), 1 ≤ r →
      ∀ (w : List Lattice), w.length ≤ 3 → (∀ a ∈ w, a ∈ unitShifts) →
      ∀ x, ‖differences (planeCutoff ζ s r) w x‖ ≤ C * (4 / r) ^ w.length := by
  obtain ⟨M, hM, hd⟩ := cutoff_derivatives hζ
  refine ⟨M ^ 4, one_le_pow₀ hM, ?_⟩
  intro s r hr w hw hs x
  have hr' : 0 < r := by linarith
  have hM' : 0 ≤ M := by linarith
  let f (i : Fin 2) (y : Lattice) := ζ ((y i + 1 : ℝ) / r)
  let g (i : Fin 2) (y : Lattice) := ζ (((s : ℝ) - y i) / r)
  have hf (i : Fin 2) (v : List Lattice) (hv : v.length ≤ 3)
      (hvs : ∀ a ∈ v, a ∈ unitShifts) (y : Lattice) :
      ‖differences (f i) v y‖ ≤ M * r⁻¹ ^ v.length := by
    simpa [f, add_div] using factor_differences hζ hr' hd i 1 r⁻¹ (by norm_num) v hv hvs y
  have hg (i : Fin 2) (v : List Lattice) (hv : v.length ≤ 3)
      (hvs : ∀ a ∈ v, a ∈ unitShifts) (y : Lattice) :
      ‖differences (g i) v y‖ ≤ M * r⁻¹ ^ v.length := by
    simpa [g, sub_eq_add_neg, add_div, add_comm] using
      factor_differences hζ hr' hd i (-1) (s / r) (by norm_num) v hv hvs y
  have hp (i : Fin 2) (v : List Lattice) (hv : v.length ≤ 3)
      (hvs : ∀ a ∈ v, a ∈ unitShifts) (y : Lattice) :
      ‖differences (f i * g i) v y‖ ≤ (M * M) * (2 * r⁻¹) ^ v.length :=
    differences_mul_bound unitShifts v hvs _ _ hM' hM' (inv_nonneg.mpr hr'.le)
      (fun u hu => hf i u (hu.trans hv)) (fun u hu => hg i u (hu.trans hv)) y
  have h := differences_mul_bound unitShifts w hs (f 0 * g 0) (f 1 * g 1)
    (mul_nonneg hM' hM') (mul_nonneg hM' hM')
    (mul_nonneg (by norm_num) (inv_nonneg.mpr hr'.le))
    (fun v hv => hp 0 v (hv.trans hw)) (fun v hv => hp 1 v (hv.trans hw)) x
  change ‖differences ((f 0 * g 0) * (f 1 * g 1)) w x‖ ≤ _
  convert h using 1; ring

end

end SigmaModel.MobUpperProfile
