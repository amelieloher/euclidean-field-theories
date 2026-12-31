module

public import SigmaModel.Defs.Obs.Grid
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import SigmaModel.Proofs.Obs.Grid.Geometry

/-!
# Discrete difference estimates for GridInstances (L853, L6654)

The mean value estimate applies to every derivative of a translated bump difference.
Iterating the estimate gains one inverse side length per step.
-/

public section

namespace SigmaModel

namespace GridInstances

private abbrev Plane := Fin 2 → ℝ

private def bumpProduct (φ : ℝ → ℝ) (p : Plane) : ℝ :=
  φ (p 0) * φ (p 1)

private theorem bumpProduct_smooth {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ContDiff ℝ (↑(⊤ : ENat)) (bumpProduct φ) := by
  have h₀ := hφ.smooth.comp (contDiff_apply ℝ ℝ (0 : Fin 2))
  have h₁ := hφ.smooth.comp (contDiff_apply ℝ ℝ (1 : Fin 2))
  exact h₀.mul h₁

private theorem bumpProduct_compact {φ : ℝ → ℝ} (hφ : IsBump φ) :
    HasCompactSupport (bumpProduct φ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1)
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (x := p) zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  by_contra! h
  have hz := hφ.support (p i) (by linarith)
  apply hp
  fin_cases i
  · change φ (p 0) = 0 at hz
    simp [bumpProduct, hz]
  · change φ (p 1) = 0 at hz
    simp [bumpProduct, hz]

private theorem bumpProduct_bounds {φ : ℝ → ℝ} (hφ : IsBump φ) :
    ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ j p, ‖iteratedFDeriv ℝ j (bumpProduct φ) p‖ ≤ M j := by
  have H (j : ℕ) : ∃ M, ∀ p, ‖iteratedFDeriv ℝ j (bumpProduct φ) p‖ ≤ M :=
    Continuous.bounded_above_of_compact_support
      ((bumpProduct_smooth hφ).continuous_iteratedFDeriv (m := j) (by simp))
      ((bumpProduct_compact hφ).iteratedFDeriv j)
  choose M hM using H
  exact ⟨M, fun j => (norm_nonneg _).trans (hM j 0), hM⟩

private theorem deriv_difference_le (f : Plane → ℝ) (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (j : ℕ) (h : Plane) (C : ℝ) (hC : ∀ p, ‖iteratedFDeriv ℝ (j + 1) f p‖ ≤ C)
    (p : Plane) : ‖iteratedFDeriv ℝ j (fun z => f (z + h) - f z) p‖ ≤ C * ‖h‖ := by
  have hf' : ContDiff ℝ (↑(⊤ : ENat)) (fun z => f (z + h)) :=
    hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ j ((fun z => f (z + h)) - f) p‖ ≤ _
  rw [iteratedFDeriv_sub (hf'.of_le (by simp)) (hf.of_le (by simp)),
    Pi.sub_apply, iteratedFDeriv_comp_add_right]
  have hd := (convex_univ : Convex ℝ (Set.univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (fun x _ => hf.differentiable_iteratedFDeriv (m := j)
      (by exact_mod_cast ENat.natCast_lt_top j) x)
    (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact hC x)
    (Set.mem_univ p) (Set.mem_univ (p + h))
  simpa using hd

private noncomputable def direction (g : StepGrid) (i : Fin 2) : Plane :=
  fun j => g.coord (unitStep i) j - g.coord 0 j

private theorem coord_add_step (g : StepGrid) (i : Fin 2) (x : Lattice) :
    g.coord (x + unitStep i) = g.coord x + direction g i := by
  obtain ⟨h₀, h₁⟩ := ObsGrid.coord_formulas g (x + unitStep i)
  obtain ⟨hx₀, hx₁⟩ := ObsGrid.coord_formulas g x
  obtain ⟨hs₀, hs₁⟩ := ObsGrid.coord_formulas g (unitStep i)
  obtain ⟨hz₀, hz₁⟩ := ObsGrid.coord_formulas g 0
  funext j
  fin_cases j
  · change g.coord (x + unitStep i) 0 = g.coord x 0 + direction g i 0
    rw [direction, h₀, hx₀, hs₀, hz₀, ← sub_div, ← add_div]
    simp only [Pi.add_apply, Int.cast_add, Pi.zero_apply, Int.cast_zero]
    congr 1
    ring
  · change g.coord (x + unitStep i) 1 = g.coord x 1 + direction g i 1
    rw [direction, h₁, hx₁, hs₁, hz₁, ← sub_div, ← add_div]
    simp only [Pi.add_apply, Int.cast_add, Pi.zero_apply, Int.cast_zero]
    congr 1
    ring

private theorem direction_le {g : StepGrid} (hg : g.IsLawful) (i : Fin 2) :
    ‖direction g i‖ ≤ 1 / (g.side : ℝ) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  obtain ⟨ha, hb⟩ := (ObsGrid.coeff_le hg)
  obtain ⟨h₀, h₁⟩ := ObsGrid.coord_formulas g (unitStep i)
  obtain ⟨hz₀, hz₁⟩ := ObsGrid.coord_formulas g 0
  have d₀ : direction g i 0 = ((g.re : ℝ) * (unitStep i 0 : ℝ) +
      (g.im : ℝ) * (unitStep i 1 : ℝ)) / (g.side : ℝ) ^ 2 := by
    rw [direction, h₀, hz₀, ← sub_div]
    simp only [Pi.zero_apply, Int.cast_zero]
    congr 1
    ring
  have d₁ : direction g i 1 = (-(g.im : ℝ) * (unitStep i 0 : ℝ) +
      (g.re : ℝ) * (unitStep i 1 : ℝ)) / (g.side : ℝ) ^ 2 := by
    rw [direction, h₁, hz₁, ← sub_div]
    simp only [Pi.zero_apply, Int.cast_zero]
    congr 1
    ring
  have bound (a : ℝ) (ha : |a| ≤ g.side) :
      |a / (g.side : ℝ) ^ 2| ≤ 1 / (g.side : ℝ) := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (g.side : ℝ))]
    calc
      _ ≤ (g.side : ℝ) / (g.side : ℝ) ^ 2 := div_le_div_of_nonneg_right ha (sq_nonneg _)
      _ = _ := by field_simp
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  fin_cases j
  · change |direction g i 0| ≤ _
    rw [d₀]
    fin_cases i
    · simpa [unitStep] using bound _ ha
    · simpa [unitStep] using bound _ hb
  · change |direction g i 1| ≤ _
    rw [d₁]
    fin_cases i
    · simpa [unitStep] using bound _ (abs_neg (g.im : ℝ) ▸ hb)
    · simpa [unitStep] using bound _ ha

private theorem latticeDiff_continuous_bound {g : StepGrid} (hg : g.IsLawful)
    (ds : List (Fin 2)) (f : Plane → ℝ) (hf : ContDiff ℝ (↑(⊤ : ENat)) f)
    (M : ℕ → ℝ) (hM : ∀ j p, ‖iteratedFDeriv ℝ j f p‖ ≤ M j) (x : Lattice) :
    |latticeDiff ds (fun z => f (g.coord z)) x| ≤ M ds.length / (g.side : ℝ) ^ ds.length := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  induction ds generalizing f M with
  | nil =>
    simpa only [latticeDiff, List.length_nil, pow_zero, div_one, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] using hM 0 (g.coord x)
  | cons i ds ih =>
    let f' := fun p => f (p + direction g i) - f p
    have hf' : ContDiff ℝ (↑(⊤ : ENat)) f' :=
      (hf.comp (contDiff_id.add contDiff_const)).sub hf
    have hb (j : ℕ) (p : Plane) :
        ‖iteratedFDeriv ℝ j f' p‖ ≤ M (j + 1) / g.side := by
      calc
        _ ≤ M (j + 1) * ‖direction g i‖ :=
          deriv_difference_le f hf j (direction g i) _ (hM (j + 1)) p
        _ ≤ M (j + 1) * (1 / (g.side : ℝ)) :=
          mul_le_mul_of_nonneg_left (direction_le hg i)
            ((norm_nonneg _).trans (hM (j + 1) p))
        _ = _ := by ring
    simp only [latticeDiff, coord_add_step, List.length_cons]
    exact (ih f' hf' _ hb).trans_eq (by rw [pow_succ, div_div, mul_comm (g.side : ℝ)])

private theorem rawWeight_eq_sample {g : StepGrid} (hg : g.IsLawful) (hφ : IsBump g.bump)
    (x : Lattice) :
    g.rawWeight x = bumpProduct g.bump (g.coord x) := by
  by_cases hi : g.index x = 0
  · simp only [StepGrid.rawWeight, ite_eq_left hi, bumpProduct]
  · rw [StepGrid.rawWeight, ite_eq_right hi]
    by_contra hh
    have hcoord (i : Fin 2) : |g.coord x i| < 1 / 2 := by
      by_contra! hc
      apply hh
      have hz := hφ.support (g.coord x i) (by linarith)
      fin_cases i
      · change g.bump (g.coord x 0) = 0 at hz
        simp [bumpProduct, hz]
      · change g.bump (g.coord x 1) = 0 at hz
        simp [bumpProduct, hz]
    exact hi (ObsGrid.index_zero_of_coord hg x hcoord)

private theorem diff_outside (ds : List (Fin 2)) (f : Lattice → ℝ) (R : ℤ)
    (hf : ∀ x i, R < |x i| → f x = 0) (x : Lattice) (j : Fin 2)
    (hx : R + ds.length < |x j|) : latticeDiff ds f x = 0 := by
  induction ds generalizing f R with
  | nil => simpa [latticeDiff] using hf x j (by simpa using hx)
  | cons i ds ih =>
    apply ih (fun x => f (x + unitStep i) - f x) (R + 1) _ (by simpa [add_assoc,
      add_comm, add_left_comm] using hx)
    intro y k hy
    have hu : 0 ≤ unitStep i k ∧ unitStep i k ≤ 1 := by
      by_cases hk : k = i
      · subst k
        simp [unitStep]
      · simp [unitStep, hk]
    have h₀ : |unitStep i k| ≤ 1 := by simpa only [abs_of_nonneg hu.1] using hu.2
    have he : |y k| ≤ |y k + unitStep i k| + 1 := by
      have e : |y k| ≤ |y k - (y k + unitStep i k)| + |y k + unitStep i k| := by
        simpa only [sub_zero] using abs_sub_le (y k) (y k + unitStep i k) 0
      rw [show y k - (y k + unitStep i k) = -unitStep i k by omega, abs_neg] at e
      omega
    rw [hf y k (by omega), hf (y + unitStep i) k (by simp only [Pi.add_apply]; omega),
      sub_self]

private theorem weight_outside {g : StepGrid} (hg : g.IsLawful) (x : Lattice) (i : Fin 2)
    (hx : 2 * (g.side : ℤ) < |x i|) : g.weight x = 0 := by
  have hn : g.index x ≠ 0 := fun hi =>
    (not_le.mpr hx) (ObsGrid.site_coord_abs_le hg ((ObsGrid.mem_block_iff_index hg x).mpr hi) i)
  rw [StepGrid.weight, StepGrid.rawWeight, ite_eq_right hn, zero_div]

private theorem box_card_le (g : StepGrid) (hg : g.IsLawful) (j : ℕ) :
    let t := Finset.Icc (fun _ : Fin 2 => -(2 * (g.side : ℤ) + j))
      (fun _ => 2 * (g.side : ℤ) + j)
    (t.card : ℝ) ≤ (5 + 2 * (j : ℝ)) ^ 2 * (g.side : ℝ) ^ 2 := by
  intro t
  let I := Finset.Icc (-(2 * (g.side : ℤ) + j)) (2 * (g.side : ℤ) + j)
  have hI : I.card = 4 * g.side + 2 * j + 1 := by
    rw [Int.card_Icc]
    omega
  have hc : t.card ≤ (I ×ˢ I).card := by
    apply Finset.card_le_card_of_injOn (fun x => (x 0, x 1))
    · intro x hx
      simp only [t, Finset.mem_coe, Finset.mem_Icc] at hx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hx.1 0, hx.2 0⟩, Finset.mem_Icc.mpr ⟨hx.1 1, hx.2 1⟩⟩
    · intro x _ y _ he
      funext i
      fin_cases i
      · exact congrArg Prod.fst he
      · exact congrArg Prod.snd he
  rw [Finset.card_product, hI] at hc
  have hside : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have hmul : 2 * (j : ℝ) ≤ 2 * (j : ℝ) * g.side := by
    simpa using mul_le_mul_of_nonneg_left hside (show 0 ≤ 2 * (j : ℝ) by positivity)
  have hb : 4 * (g.side : ℝ) + 2 * (j : ℝ) + 1 ≤ (5 + 2 * (j : ℝ)) * g.side := by
    linarith
  calc
    _ ≤ (4 * (g.side : ℝ) + 2 * (j : ℝ) + 1) ^ 2 := by
      rw [pow_two]
      exact_mod_cast hc
    _ ≤ ((5 + 2 * (j : ℝ)) * (g.side : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow]

private theorem latticeDiff_div (ds : List (Fin 2)) (f : Lattice → ℝ) (m : ℝ) (x : Lattice) :
    latticeDiff ds (fun y => f y / m) x = latticeDiff ds f x / m := by
  induction ds generalizing f with
  | nil => rfl
  | cons i ds ih =>
    simpa only [latticeDiff, ← sub_div] using ih (fun y => f (y + unitStep i) - f y)

private theorem normalized_diff_le {g : StepGrid} (hg : g.IsLawful) (hφ : IsBump g.bump)
    {c : ℝ} (hc : 0 < c) (hm : c * (g.side : ℝ) ^ 2 ≤ ∑ z ∈ g.block, g.rawWeight z)
    (M : ℕ → ℝ) (hM : ∀ j p, ‖iteratedFDeriv ℝ j (bumpProduct g.bump) p‖ ≤ M j)
    (ds : List (Fin 2)) (x : Lattice) :
    |latticeDiff ds g.weight x| ≤ (M ds.length / c) / (g.side : ℝ) ^ (ds.length + 2) := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  have hm' : 0 < ∑ z ∈ g.block, g.rawWeight z := (by positivity : 0 < c * (g.side : ℝ) ^ 2)
    |>.trans_le hm
  have hraw : g.rawWeight = fun z => bumpProduct g.bump (g.coord z) :=
    funext (rawWeight_eq_sample hg hφ)
  rw [show g.weight = fun x => g.rawWeight x / ∑ z ∈ g.block, g.rawWeight z by rfl,
    latticeDiff_div, abs_div, abs_of_pos hm']
  calc
    _ ≤ |latticeDiff ds g.rawWeight x| / (c * (g.side : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hm
    _ ≤ (M ds.length / (g.side : ℝ) ^ ds.length) / (c * (g.side : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [hraw]
      exact latticeDiff_continuous_bound hg ds _ (bumpProduct_smooth hφ) M hM x
    _ = _ := by rw [div_div, div_div, pow_add]; ring

private theorem sum_diff_le {g : StepGrid} (hg : g.IsLawful)
    (ds : List (Fin 2)) (S : Finset Lattice) {R : ℝ} (hR : 0 ≤ R)
    (hpoint : ∀ x, |latticeDiff ds g.weight x| ≤ R / (g.side : ℝ) ^ (ds.length + 2)) :
    ∑ x ∈ S, |latticeDiff ds g.weight x| ≤
      R * (5 + 2 * (ds.length : ℝ)) ^ 2 / (g.side : ℝ) ^ ds.length := by
  let j := ds.length
  let t := Finset.Icc (fun _ : Fin 2 => -(2 * (g.side : ℤ) + j))
    (fun _ => 2 * (g.side : ℤ) + j)
  have hs : (0 : ℝ) < g.side := by exact_mod_cast hg.side_pos
  classical
  have hzero (x : Lattice) (hx : x ∉ t) : latticeDiff ds g.weight x = 0 := by
    have h : ¬ ∀ i, |x i| ≤ 2 * (g.side : ℤ) + j := by
      intro hi
      exact hx (Finset.mem_Icc.mpr
        ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩)
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact diff_outside ds g.weight (2 * (g.side : ℤ)) (weight_outside hg) x i hi
  calc
    _ = ∑ x ∈ S ∩ t, |latticeDiff ds g.weight x| := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro x hx hn
      have he : x ∉ t := fun ht => hn (Finset.mem_inter.mpr ⟨hx, ht⟩)
      rw [hzero x he, abs_zero]
    _ ≤ ∑ x ∈ t, |latticeDiff ds g.weight x| :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ _ ∈ t, R / (g.side : ℝ) ^ (j + 2) := Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ ((5 + 2 * (j : ℝ)) ^ 2 * (g.side : ℝ) ^ 2) * (R / (g.side : ℝ) ^ (j + 2)) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (box_card_le g hg j) (by positivity)
    _ = _ := by dsimp [j]; rw [pow_add]; field_simp

theorem uniform_differences {φ : ℝ → ℝ} (hφ : IsBump φ) {c : ℝ} (hc : 0 < c) :
    ∃ (B : ℕ → ℝ), (∀ j, 0 ≤ B j) ∧ ∀ g : StepGrid, g.IsLawful → g.bump = φ →
      c * (g.side : ℝ) ^ 2 ≤ (∑ x ∈ g.block, g.rawWeight x) →
      (∀ x, g.weight x ≤ B 0 / (g.side : ℝ) ^ 2) ∧
      (∀ (ds : List (Fin 2)) (S : Finset Lattice),
        ∑ x ∈ S, |latticeDiff ds g.weight x| ≤ B ds.length / (g.side : ℝ) ^ ds.length) := by
  obtain ⟨M, hm, hM⟩ := bumpProduct_bounds hφ
  let B := fun j : ℕ => M j / c * (5 + 2 * (j : ℝ)) ^ 2
  have hnonneg (j : ℕ) : 0 ≤ M j / c := div_nonneg (hm j) hc.le
  refine ⟨B, fun j => mul_nonneg (hnonneg j) (sq_nonneg _), fun g hg he hmass => ?_⟩
  have hpoint := normalized_diff_le hg (he.symm ▸ hφ) hc hmass M (he.symm ▸ hM)
  refine ⟨fun x => ?_, fun ds S => sum_diff_le hg ds S (hnonneg _) (hpoint ds)⟩
  have h : |g.weight x| ≤ (M 0 / c) / (g.side : ℝ) ^ 2 := hpoint [] x
  refine (le_abs_self _).trans (h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _)))
  have h0 := hnonneg 0
  simp only [B, Nat.cast_zero, mul_zero, add_zero]
  nlinarith

end GridInstances

end SigmaModel

