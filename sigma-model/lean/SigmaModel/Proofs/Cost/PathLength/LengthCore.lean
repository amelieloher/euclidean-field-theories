module

public import SigmaModel.Proofs.Cost.PathLength.Energy

/-!
# Summing the directional defects, L5074–L5079
-/

public section

open MeasureTheory
open scoped ENNReal
open Classical

namespace SigmaModel.CostPathLength.HistoryPath

open FormCalc

variable {n J : ℕ} {X : TorusChain} (D : HistoryPath X n J)

theorem energy_step_moment (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (hp : 1 ≤ p) (i : ℕ) (_hi : i + 1 < D.levels.length)
    (C K : ℝ) (hC : 0 ≤ C) (_hK : 0 ≤ K) (G : X.Grp 0 → X.LocHistory J n → ℝ)
    (hm : costSpatialMoment D.μ (4 * p) D.Q (D.size A i) ≤ ENNReal.ofReal C)
    (hg : ∀ x ∈ D.Q, AEStronglyMeasurable (G x) D.μ)
    (hG : ∀ x ∈ D.Q, eLpNorm (G x) (ENNReal.ofReal (2 * p)) D.μ ≤ ENNReal.ofReal K)
    (he : ∀ ω, |D.energy A (i + 1) ω - D.energy A i ω| ≤
      (D.Q.card : ℝ)⁻¹ * ∑ x ∈ D.Q, D.size A i x ω ^ 2 * G x ω) :
    eLpNorm (fun ω => D.energy A (i + 1) ω - D.energy A i ω) (ENNReal.ofReal p) D.μ ≤
      ENNReal.ofReal (C ^ 2 * K) := by
  have hb := spatial_sq_mul_bound hp D.Q D.Q_ne (D.size A i) G
    (fun x _ => (D.size_continuous A i x).aestronglyMeasurable) hg hG
  refine (eLpNorm_mono_ae ((D.energy_continuous A (i + 1)).sub
    (D.energy_continuous A i)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)).trans (hb.trans ?_)
  · simpa only [Real.norm_eq_abs, Pi.sub_apply] using (he ω).trans (le_abs_self _)
  · rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hC]
    gcongr

/-- Sum the per-step errors in the norm, with the dyadic scale estimate. -/
theorem energy_total (A : Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (hp : 1 ≤ p) (C K : ℝ) (hC : 0 ≤ C) (_hK : 0 ≤ K)
    (hstep : ∀ i, i + 1 < D.levels.length →
      eLpNorm (fun ω => D.energy A (i + 1) ω - D.energy A i ω) (ENNReal.ofReal p) D.μ ≤
        ENNReal.ofReal (C * D.B (D.k i) ^ (-(2 / 3 : ℝ))))
    (hsum : (D.levels.map (fun l => D.B l ^ (-(2 / 3 : ℝ)))).sum ≤
      K * D.B D.m ^ (-(1 / 3 : ℝ))) :
    eLpNorm (fun ω => D.energy A D.last ω - D.energy A 0 ω) (ENNReal.ofReal p) D.μ ≤
      ENNReal.ofReal (C * K * D.B D.m ^ (-(1 / 3 : ℝ))) := by
  have he : (fun ω => D.energy A D.last ω - D.energy A 0 ω) =
      ∑ i ∈ Finset.range D.last, fun ω => D.energy A (i + 1) ω - D.energy A i ω := by
    funext ω
    simp only [Finset.sum_apply]
    exact (Finset.sum_range_sub (fun i => D.energy A i ω) D.last).symm
  rw [he]
  refine (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range D.last, ENNReal.ofReal (C * D.B (D.k i) ^ (-(2 / 3 : ℝ))) :=
      Finset.sum_le_sum fun i hi => hstep i (by
        have := Finset.mem_range.mp hi
        have := D.last_lt
        omega)
    _ = ENNReal.ofReal (C * ∑ i ∈ Finset.range D.last, D.B (D.k i) ^ (-(2 / 3 : ℝ))) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg hC
        (Real.rpow_nonneg (D.stiffness_pos _ (D.k_le (by
          have := Finset.mem_range.mp hi
          have := D.last_lt
          omega))).le _)), Finset.mul_sum]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((sum_level_errors D.B D.m (fun l => D.B l ^ (-(2 / 3 : ℝ)))
          (fun l hl => Real.rpow_nonneg (D.stiffness_pos l
            (CostAngleSpeed.mem_levels_le hl)).le _)).trans hsum) hC

/-- At the initial projection, the coordinate planes have total squared
rotation length n - 1 at every site. -/
theorem initial_trace (ω : X.LocHistory J n) :
    (∑ q ∈ planes n, D.energy (planeGen q.1 q.2) 0 ω) =
      ((n : ℝ) - 1) * ((D.S.card : ℝ) / D.Q.card) := by
  simp only [energy, level_zero, div_self (D.stiffness_pos _ le_rfl).ne', one_mul,
    R, retainedAt_zero]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have he (x : X.Grp 0) :
      (∑ q ∈ planes n, soNormSq (horizontalPart (D.spin ω x D.m)
        (planeGen q.1 q.2))) = (n : ℝ) - 1 := by
    calc
      _ = ∑ q ∈ planes n, ‖Matrix.toEuclideanLin (planeGen q.1 q.2)
        (D.spin ω x D.m : Amb n)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro q _
        exact (PinProjections.proof n _ _ (plane_skew q.1 q.2)).2.2.2.2.2.1
      _ = _ := (LabelBasis.proof Unit n).2.2.1 _
  simp_rw [he]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- The final horizontal action has squared length equal to its rotation norm. -/
theorem final_trace (β : ℝ) (hB : D.B 0 = β) (ω : X.LocHistory J n) :
    (∑ q ∈ planes n, D.energy (planeGen q.1 q.2) D.last ω) =
      (∑ q ∈ planes n, ∑ x ∈ D.S,
        ‖Matrix.toEuclideanLin (costPathFinal (D.spin ω x) D.B D.m (planeGen q.1 q.2))
          (ω 0 x : Amb n)‖ ^ 2) / ((D.Q.card : ℝ) * (D.B D.m / β)) := by
  have hβ : 0 < β := hB ▸ D.stiffness_pos 0 (Nat.zero_le _)
  have hm := D.stiffness_pos _ le_rfl
  have hq : 0 < (D.Q.card : ℝ) := by exact_mod_cast D.Q_ne.card_pos
  have he (q : Fin n × Fin n) (x : X.Grp 0) :
      soNormSq (D.R (planeGen q.1 q.2) D.last x ω) =
        ‖Matrix.toEuclideanLin (costPathFinal (D.spin ω x) D.B D.m (planeGen q.1 q.2))
          (ω 0 x : Amb n)‖ ^ 2 := by
    have h := (PinProjections.proof n (D.spin ω x (D.k D.last))
      (D.R (planeGen q.1 q.2) D.last x ω)
      (D.R_skew _ (plane_skew _ _) _ _ _)).2.2.2.2.2.1
    have hk0 : D.k D.last = 0 := level_last D.B D.m
    rw [D.R_horizontal _ (plane_skew _ _) D.last_lt x ω, hk0] at h
    have hs : D.spin ω x 0 = ω 0 x := by
      rw [spin, ancestorSpin_eq ω (Nat.zero_le J), ancestorAt_zero]
      rfl
    rw [hs] at h
    simpa only [R, retainedAt_final] using h
  have hk0 : D.k D.last = 0 := level_last D.B D.m
  simp only [energy, hk0, he, hB, ← Finset.mul_sum]
  field_simp

/-- Sum the path errors over the coordinate planes and divide by the tangent dimension. -/
theorem trace_moment (hn : 3 ≤ n) (p : ℝ) (hp : 1 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ q ∈ planes n,
      eLpNorm (fun ω => D.energy (planeGen q.1 q.2) D.last ω -
        D.energy (planeGen q.1 q.2) 0 ω) (ENNReal.ofReal p) D.μ ≤ ENNReal.ofReal C) :
    eLpNorm (fun ω => (∑ q ∈ planes n, D.energy (planeGen q.1 q.2) D.last ω) /
      ((n : ℝ) - 1) - (D.S.card : ℝ) / D.Q.card) (ENNReal.ofReal p) D.μ ≤
        ENNReal.ofReal ((planes n).card * C / ((n : ℝ) - 1)) := by
  have hd : 0 < (n : ℝ) - 1 := by
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have he : (fun ω => (∑ q ∈ planes n, D.energy (planeGen q.1 q.2) D.last ω) /
      ((n : ℝ) - 1) - (D.S.card : ℝ) / D.Q.card) =
      ((n : ℝ) - 1)⁻¹ • ∑ q ∈ planes n, fun ω =>
        D.energy (planeGen q.1 q.2) D.last ω - D.energy (planeGen q.1 q.2) 0 ω := by
    funext ω
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_sub_distrib,
      D.initial_trace]
    field_simp
  rw [he, eLpNorm_const_smul, Real.enorm_eq_ofReal (inv_nonneg.mpr hd.le)]
  refine (mul_le_mul_of_nonneg_left (eLpNorm_sum_le (ENNReal.one_le_ofReal.mpr hp))
    bot_le).trans ?_
  calc
    _ ≤ ENNReal.ofReal (((n : ℝ) - 1)⁻¹) * ∑ q ∈ planes n, ENNReal.ofReal C := by
      gcongr
      exact h _ (by assumption)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hC),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hd.le), Finset.sum_const, nsmul_eq_mul]
      congr 1
      ring

end SigmaModel.CostPathLength.HistoryPath


