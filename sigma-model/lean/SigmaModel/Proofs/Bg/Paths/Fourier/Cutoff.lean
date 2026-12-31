module

public import SigmaModel.Statements.Bg.Paths.NegativeSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Int.Interval

/-! # CutoffFourierModes
Counting the retained frequencies and bounding the cutoff derivatives in L8299. -/

public section

namespace SigmaModel.Bg

private theorem cutoffModeCoordinate (k : Fin 2 → ℤ) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hk : modeSq k ≤ Λ ^ 2) (i : Fin 2) :
    |(k i : ℝ)| ≤ Λ := by
  have hi : (k i : ℝ) ^ 2 ≤ modeSq k :=
    Finset.single_le_sum (f := fun j => (k j : ℝ) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← sq_abs] at hi
  nlinarith [abs_nonneg (k i : ℝ), hi.trans hk]

private theorem cutoffModeCount :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 1 ≤ Λ →
      ∃ I : Finset (Fin 2 → ℤ), (∀ k, k ∈ I ↔ modeSq k ≤ Λ ^ 2) ∧
        (I.card : ℝ) ≤ C * Λ ^ 2 := by
  classical
  refine ⟨9, by norm_num, ?_⟩
  intro Λ hΛ
  let m := ⌊Λ⌋
  let B := Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-m) m)
  let I := B.filter (fun k => modeSq k ≤ Λ ^ 2)
  have hm : 0 ≤ m := Int.floor_nonneg.mpr (by linarith)
  have hB (k : Fin 2 → ℤ) (hk : modeSq k ≤ Λ ^ 2) : k ∈ B := by
    apply Fintype.mem_piFinset.mpr
    intro j
    have habs := cutoffModeCoordinate k (by linarith) hk j
    apply Finset.mem_Icc.mpr
    constructor
    · rw [neg_le]
      exact Int.le_floor.mpr (by push_cast; linarith [(abs_le.mp habs).1])
    · exact Int.le_floor.mpr (abs_le.mp habs).2
  refine ⟨I, fun k => ?_, ?_⟩
  · exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨hB k h, h⟩⟩
  · have hcard : (B.card : ℝ) = (2 * (m : ℝ) + 1) ^ 2 := by
      dsimp [B]
      rw [Fintype.card_piFinset]
      simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_pow]
      have hnat : (0 : ℤ) ≤ m + 1 - -m := by omega
      have hcast : (((m + 1 - -m).toNat : ℕ) : ℝ) = ((m + 1 - -m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnat
      rw [hcast]
      push_cast
      ring
    calc
      (I.card : ℝ) ≤ B.card := by
        have hcardNat : I.card ≤ B.card := Finset.card_filter_le _ _
        exact_mod_cast hcardNat
      _ = (2 * (m : ℝ) + 1) ^ 2 := hcard
      _ ≤ (3 * Λ) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Int.floor_le Λ]
      _ = 9 * Λ ^ 2 := by ring

private noncomputable def cutoffPhase (L : ℝ) (k : Fin 2 → ℤ) : Amb 2 →L[ℝ] ℝ :=
  (2 * Real.pi / L) • ∑ i : Fin 2, (k i : ℝ) • EuclideanSpace.proj i

private theorem cutoffPhase_apply (L : ℝ) (k : Fin 2 → ℤ) (x : Amb 2) :
    cutoffPhase L k x = 2 * Real.pi / L * ∑ i, (k i : ℝ) * x i := by
  simp [cutoffPhase, smul_eq_mul, mul_add]

private theorem cutoffPhase_norm {L Λ : ℝ} (hL : 0 < L) (hΛ : 0 ≤ Λ)
    (k : Fin 2 → ℤ) (hk : modeSq k ≤ Λ ^ 2) :
    ‖cutoffPhase L k‖ ≤ (4 * Real.pi / L) * Λ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [cutoffPhase_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 * Real.pi / L) * ∑ i, ‖(k i : ℝ) * x i‖ := by
      gcongr
      exact norm_sum_le _ _
    _ ≤ (2 * Real.pi / L) * ∑ _ : Fin 2, Λ * ‖x‖ := by
      gcongr with i
      rw [norm_mul, Real.norm_eq_abs (k i : ℝ)]
      exact mul_le_mul (cutoffModeCoordinate k hΛ hk i) (PiLp.norm_apply_le x i)
        (norm_nonneg _) hΛ
    _ = _ := by simp; ring

private theorem cutoffPhase_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hb : ∀ j t, ‖iteratedFDeriv ℝ j f t‖ ≤ 1)
    (P : Amb 2 →L[ℝ] ℝ) (a x : Amb 2) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f (P (y - a))) x‖ ≤ ‖P‖ ^ j := by
  rw [show (fun y => f (P (y - a))) = fun y => (f ∘ P) (y - a) from rfl,
    iteratedFDeriv_comp_sub, P.iteratedFDeriv_comp_right hf _ (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (hb j (P (x - a))) (pow_nonneg (norm_nonneg P) j)

private theorem cutoffSupport_deriv {χ : Amb 2 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ) :
    ∃ M : ℝ, 0 < M ∧ ∀ j ≤ 10, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ M := by
  classical
  have hbound (j : Fin 11) : ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ (j : ℕ) χ x‖ ≤ M := by
    have hc := hχ.continuous_iteratedFDeriv (m := (j : ℕ)) (by simp)
    obtain ⟨M, hM⟩ := hc.norm.bddAbove_range_of_hasCompactSupport
      (hs.iteratedFDeriv j).norm
    exact ⟨M, fun x => hM ⟨x, rfl⟩⟩
  choose B hB using hbound
  refine ⟨1 + ∑ j, max 0 (B j), by positivity, ?_⟩
  intro j hj x
  let i : Fin 11 := ⟨j, by omega⟩
  calc
    _ ≤ B i := hB i x
    _ ≤ max 0 (B i) := le_max_right _ _
    _ ≤ ∑ i, max 0 (B i) := Finset.single_le_sum (fun _ _ => le_max_left _ _) (by simp)
    _ ≤ _ := by linarith

private theorem cutoffProduct_deriv {χ f : Amb 2 → ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    {M D : ℝ} (hM : 0 < M) (hD : 0 ≤ D)
    (hχb : ∀ j ≤ 10, ∀ x, ‖iteratedFDeriv ℝ j χ x‖ ≤ M)
    (hfb : ∀ j ≤ 10, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (j : ℕ) (hj : j ≤ 10) (x : Amb 2) :
    ‖iteratedFDeriv ℝ j (fun y => χ y * f y) x‖ ≤ 1024 * M * D := by
  refine (norm_iteratedFDeriv_mul_le hχ hf x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * D := by
      apply Finset.sum_le_sum
      intro i hi
      have hij : i ≤ j := by simpa using hi
      gcongr
      · exact hχb i (hij.trans hj) x
      · exact hfb (j - i) ((Nat.sub_le ..).trans hj) x
    _ = (2 : ℝ) ^ j * M * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by
      have hj' : (2 : ℝ) ^ j ≤ 1024 := by
        calc
          _ ≤ (2 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) hj
          _ = _ := by norm_num
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj' hM.le) hD

private theorem cutoffTrig_deriv {L Λ : ℝ} (hL : 0 < L) (hΛ : 1 ≤ Λ)
    (k : Fin 2 → ℤ) (hk : modeSq k ≤ Λ ^ 2)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hb : ∀ j t, ‖iteratedFDeriv ℝ j f t‖ ≤ 1)
    (a x : Amb 2) (j : ℕ) (hj : j ≤ 10) :
    ‖iteratedFDeriv ℝ j (fun y => f (cutoffPhase L k (y - a))) x‖ ≤
      (max 1 (4 * Real.pi / L)) ^ 10 * Λ ^ 10 := by
  let K := max 1 (4 * Real.pi / L)
  have hK : 1 ≤ K := le_max_left _ _
  have hKΛ : 1 ≤ K * Λ := by nlinarith
  calc
    _ ≤ ‖cutoffPhase L k‖ ^ j := cutoffPhase_deriv f hf hb _ a x j
    _ ≤ (K * Λ) ^ j := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (cutoffPhase_norm hL (by linarith) k hk).trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
    _ ≤ (K * Λ) ^ 10 := pow_le_pow_right₀ hKΛ hj
    _ = _ := mul_pow ..

theorem CutoffFourierModes.proof : CutoffFourierModes.Stmt := by
  refine ⟨cutoffModeCount, ?_⟩
  intro a L hL χ hχ hs
  obtain ⟨M, hM, hb⟩ := cutoffSupport_deriv hχ hs
  let K : ℝ := max 1 (4 * Real.pi / L) ^ 10
  have hK : 0 < K := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _
  refine ⟨1024 * M * K, by positivity, ?_⟩
  intro Λ hΛ k hk j hj x
  have hΛ0 : 0 ≤ Λ := by linarith
  have hprod (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
      (hfb : ∀ i t, ‖iteratedFDeriv ℝ i f t‖ ≤ 1) :
      ‖iteratedFDeriv ℝ j (fun y => χ y * f (cutoffPhase L k (y - a))) x‖ ≤
        (1024 * M * K) * Λ ^ 10 := by
    have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => cutoffPhase L k (y - a)) := by fun_prop
    exact (cutoffProduct_deriv hχ (hf.comp hp) hM (by positivity) hb
      (fun i hi y => cutoffTrig_deriv hL hΛ k hk f hf hfb a y i hi) j hj x).trans
        (by rw [mul_assoc (1024 * M)])
  constructor
  · simpa only [squareMode, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re,
      cutoffPhase_apply, PiLp.sub_apply] using hprod Real.cos Real.contDiff_cos (by
        intro i t
        simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
          Real.abs_iteratedDeriv_cos_le_one i t)
  · simpa only [squareMode, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im,
      cutoffPhase_apply, PiLp.sub_apply] using hprod Real.sin Real.contDiff_sin (by
        intro i t
        simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
          Real.abs_iteratedDeriv_sin_le_one i t)

end SigmaModel.Bg
