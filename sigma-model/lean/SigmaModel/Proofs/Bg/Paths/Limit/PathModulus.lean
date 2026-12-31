module

public import SigmaModel.Proofs.Bg.Paths.Limit.Dyadic

/-!
# `PathModulus`

The dyadic moment estimate at L8274–L8278 controls the gap between grid times.
L8282–L8287 uses it for the Gaussian and spin cell tests.

-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace SigmaModel.Bg

open PathLimitDyadic

private theorem near_path_le {T : ℝ} (hT : 0 ≤ T) (hT0 : 0 < T)
    {H : Type*} [NormedAddCommGroup H] (y : C(Set.Icc (0 : ℝ) T, H))
    (j : ℕ) (s t : Set.Icc (0 : ℝ) T) (hst : dist s t ≤ T / 2 ^ j) :
    ‖y t - y s‖ₑ ≤ 2 * ∑' i, maxIncrement hT y (j + i) := by
  rw [← edist_eq_enorm_sub]
  exact near_limit_le hT hT0
    ((y.continuous.tendsto s).comp (tendsto_floorGrid hT hT0 s))
    ((y.continuous.tendsto t).comp (tendsto_floorGrid hT hT0 t)) j hst


private theorem dyadic_rate {N j : ℕ} (hN : 0 < N) (hj : N ≤ 2 ^ (j + 1))
    {q : ℝ} (hq : 1 < q) :
    ((2 : ℝ) ^ (1 - q)) ^ j ≤ 2 ^ (q - 1) * (N : ℝ) ^ (1 - q) := by
  have hj2' : (N : ℝ) ≤ 2 ^ j * 2 := by rw [← pow_succ]; exact_mod_cast hj
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : ((2 : ℝ) ^ (1 - q)) ^ j = ((2 : ℝ) ^ j) ^ (1 - q) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), mul_comm]
  have e2 : (2 : ℝ) ^ (q - 1) * (2 ^ j * 2 : ℝ) ^ (1 - q) = ((2 : ℝ) ^ j) ^ (1 - q) := by
    rw [Real.mul_rpow (by positivity) (by norm_num), mul_left_comm, ← Real.rpow_add (by norm_num)]
    simp
  rw [e1, ← e2]
  gcongr ?_ * ?_
  exact Real.rpow_le_rpow_of_nonpos hNr hj2' (by linarith)


/-- Moment bound for the modulus at the mesh size `T / N` (L8274–L8278, L8282–L8287). -/
theorem PathModulus.proof : PathModulus.Stmt := by
  intro p q hp hq
  obtain ⟨v, w, hv, hv1, hw, hw1, hwp, hvv⟩ := geometric_factors p q hp hq
  let A : ℝ := 2 ^ p * (1 - w)⁻¹ ^ p * (1 - v)⁻¹ * 2 ^ (q - 1)
  have hA0 : (0 : ℝ) ≤ (1 - w)⁻¹ := inv_nonneg.mpr (by linarith)
  have hA1 : (0 : ℝ) ≤ (1 - v)⁻¹ := inv_nonneg.mpr (by linarith)
  have hA : 0 ≤ A := by positivity
  refine ⟨A.toNNReal, ?_⟩
  intro Ω H _ _ _ _ _ P T hT I Y C hY h N hN
  have hAe : ((A.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal A := rfl
  rcases hT.eq_or_lt with h0 | hT0
  · have : ∀ o, (⨆ (s : I) (t : I) (_ : dist s t ≤ T / N), ‖Y o t - Y o s‖ₑ) ^ p = 0 := by
      intro o
      have : ∀ s t : I, s = t := fun s t => Subtype.ext (by
        have h1 : (0 : ℝ) ≤ s ∧ (s : ℝ) ≤ T := s.2
        have h2 : (0 : ℝ) ≤ t ∧ (t : ℝ) ≤ T := t.2
        rw [← h0] at h1 h2
        exact le_antisymm (h1.2.trans h2.1) (h2.2.trans h1.1))
      have h3 : (⨆ (s : I) (t : I) (_ : dist s t ≤ T / N), ‖Y o t - Y o s‖ₑ) = 0 := by
        simp only [ENNReal.iSup_eq_zero]
        intro s t _
        rw [this s t]; simp
      rw [h3, ENNReal.zero_rpow_of_pos hp]
    simp only [this, lintegral_zero, zero_le]
  let j := Nat.log 2 N
  have hj1 : (2 : ℝ) ^ j ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN.ne'
  have hj2 : N ≤ 2 ^ (j + 1) := (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have h1 (o : Ω) :
      (⨆ (s : I) (t : I) (_ : dist s t ≤ T / N), ‖Y o t - Y o s‖ₑ) ≤
        2 * ∑' i, maxIncrement hT (Y o) (j + i) := by
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    exact near_path_le hT hT0 (Y o) j s t (hst.trans (by gcongr))
  have hm : AEMeasurable (fun o => (∑' i, maxIncrement hT (Y o) (j + i)) ^ p) P :=
    (AEMeasurable.tsum fun i => maxIncrement_aemeasurable hT (fun o => Y o) hY _).pow_const p
  calc
    (∫⁻ o, (⨆ (s : I) (t : I) (_ : dist s t ≤ T / N), ‖Y o t - Y o s‖ₑ) ^ p ∂P)
      ≤ ∫⁻ o, (2 * ∑' i, maxIncrement hT (Y o) (j + i)) ^ p ∂P :=
        lintegral_mono fun o => ENNReal.rpow_le_rpow (h1 o) hp.le
    _ = 2 ^ p * ∫⁻ o, (∑' i, maxIncrement hT (Y o) (j + i)) ^ p ∂P := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        exact lintegral_const_mul'' _ hm
    _ ≤ 2 ^ p * (ENNReal.ofReal ((1 - w)⁻¹ ^ p) * (ENNReal.ofReal ((1 - v)⁻¹) *
          (C * ENNReal.ofReal (T ^ q * (2 ^ (1 - q)) ^ j)))) := by
        gcongr
        exact tail_moment hT (fun o => Y o) hY p q C hp hq hT0 h v w hv hv1 hw hw1 hwp hvv j
    _ ≤ 2 ^ p * (ENNReal.ofReal ((1 - w)⁻¹ ^ p) * (ENNReal.ofReal ((1 - v)⁻¹) *
          (C * ENNReal.ofReal (T ^ q * (2 ^ (q - 1) * (N : ℝ) ^ (1 - q)))))) := by
        gcongr
        exact dyadic_rate hN hj2 hq
    _ = _ := by
        have e2 : (2 : ℝ≥0∞) ^ p = ENNReal.ofReal (2 ^ p) := by
          rw [← ENNReal.ofReal_rpow_of_pos (by norm_num)]; norm_num
        rw [hAe, e2]
        simp only [A]
        have hscale : T ^ q * (2 ^ (q - 1) * (N : ℝ) ^ (1 - q)) =
            2 ^ (q - 1) * (T ^ q * (N : ℝ) ^ (1 - q)) := by ring
        rw [hscale,
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ (q - 1)),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ p * (1 - w)⁻¹ ^ p * (1 - v)⁻¹),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ p * (1 - w)⁻¹ ^ p),
          ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ p)]
        ring

end SigmaModel.Bg
