module

public import SigmaModel.Proofs.Step.WindowRetained.MatrixJets
public import SigmaModel.Proofs.Exp.FarPrediction.RotationSeries
public import SigmaModel.Proofs.Exp.IntegralBase.FactorJets
public import SigmaModel.Defs.Step.Restore

/-! Ordinary parameter jets of the common-pole external legs, LowWindowRetainedBound, L2036–L2038.
The chord subtraction preserves one small factor before division by g. -/

public section

namespace SigmaModel.WindowRetained

open LiftFlatScore

/-- The tangential readout can be applied to the difference from the pole. -/
private theorem tang_sub_pole {n : ℕ} (p q : Sph n) :
    tang (p : Amb n) (q : Amb n) = tang (p : Amb n) ((q : Amb n) - p) := by
  have h : inner ℝ (p : Amb n) (p : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    simp
  simp only [tang, inner_sub_right, h, sub_smul, one_smul]
  abel

/-- Ordinary derivatives of the scaled common-pole legs. The value and every positive
rotation derivative of a chord carry its small scale. -/
theorem common_leg_path_jet (n r : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (X : StepData) (Y : Lattice) (V : Config Lattice n) (Z : Lattice → Amb n)
      (m : ℕ) (A : Fin m → Lattice → Skew n) (U B R : ℝ), m ≤ 8 →
      0 ≤ U → U ≤ 1 → 0 ≤ B → 1 ≤ R → X.eps⁻¹ * (B + U) ≤ R →
      (∀ y ∈ Periods.plane.ball X.M' Y, ‖(V y : Amb n) - V Y‖ ≤ B) →
      (∀ y ∈ insert Y (Periods.plane.ball X.M' Y), ∀ j v,
        ‖Matrix.toEuclideanLin (A j y : Matrix (Fin n) (Fin n) ℝ) v‖ ≤ U * ‖v‖) →
      (∀ x, ‖Z x‖ ≤ R) → ∀ a,
        LiftFlatScore.JetAt r (fun t => X.legs Y (rotateSpins A t V) Z a) 0 (C * R) := by
  classical
  obtain ⟨C₀, hC₀, hspin⟩ := FarPrediction.rotated_spin_bound n r
  let D := (8 * C₀) ^ r
  let K := 2 * D + 2 ^ r * (2 ^ r * D * (2 * D)) * D
  let C := D + K
  have hD : 1 ≤ D := one_le_pow₀ (by linarith)
  have hC : 1 ≤ C := hD.trans (le_add_of_nonneg_right (by dsimp [K]; positivity))
  refine ⟨C, hC, ?_⟩
  intro X Y V Z m A U B R hm hU hU₁ hB hR hscale hch hA hZ a
  let spin (y : Lattice) (t : Fin m → ℝ) := (rotateSpins A t V y : Amb n)
  have hs (y : Lattice) (hy : y ∈ insert Y (Periods.plane.ball X.M' Y)) :
      LiftFlatScore.JetAt r (spin y) 0 D := by
    refine ⟨(hspin A V y).1.contDiffAt, fun k hk => ?_⟩
    have hh := (hspin A V y).2 U hU (hA y hy) 0 k hk
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have hbase : C₀ * (m : ℝ) * U ≤ 8 * C₀ := by
      calc
        _ ≤ C₀ * 8 * 1 := by gcongr
        _ = _ := by ring
    exact hh.trans ((pow_le_pow_left₀ (by positivity) hbase k).trans
      (pow_le_pow_right₀ (by linarith) hk))
  have hspos (y : Lattice) (hy : y ∈ insert Y (Periods.plane.ball X.M' Y))
      (k : ℕ) (hk : k ≤ r) (hk' : 0 < k) :
      ‖iteratedFDeriv ℝ k (spin y) 0‖ ≤ D * U := by
    have hh := (hspin A V y).2 U hU (hA y hy) 0 k hk
    have hm' : (m : ℝ) ≤ 8 := by exact_mod_cast hm
    have hbase : C₀ * (m : ℝ) * U ≤ (8 * C₀) * U := by
      calc
        _ ≤ C₀ * 8 * U := by gcongr
        _ = _ := by ring
    refine hh.trans ((pow_le_pow_left₀ (by positivity) hbase k).trans ?_)
    rw [mul_pow]
    have hUk : U ^ k ≤ U := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk')
      rw [pow_succ]
      exact mul_le_of_le_one_left hU (pow_le_one₀ hU hU₁)
    exact mul_le_mul (pow_le_pow_right₀ (by linarith) hk)
      hUk (by positivity) (by dsimp [D]; positivity)
  have hY := hs Y (Finset.mem_insert_self _ _)
  have hDCR : D ≤ C * R := (le_add_of_nonneg_right (by dsimp [K]; positivity)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hC) hR)
  cases a with
  | pole => exact hY.mono hDCR
  | noise i =>
    change LiftFlatScore.JetAt r (fun _ : Fin m → ℝ => Z i) 0 (C * R)
    exact (LiftFlatScore.JetAt.const r (Z i) (0 : Fin m → ℝ)).mono
      ((hZ i).trans (le_mul_of_one_le_left (zero_le_one.trans hR) hC))
  | out y =>
    by_cases hy : y ∈ Periods.plane.ball X.M' Y
    · have hy' : y ∈ insert Y (Periods.plane.ball X.M' Y) := Finset.mem_insert_of_mem hy
      have hd : LiftFlatScore.JetAt r (fun t => spin y t - spin Y t) 0 (2 * D * (B + U)) := by
        refine ⟨(hs y hy').smooth.sub hY.smooth, fun k hk => ?_⟩
        by_cases hk0 : k = 0
        · subst k
          rw [norm_iteratedFDeriv_zero]
          simp only [spin, IntegralBase.rotate_zero]
          refine (hch y hy).trans ?_
          calc
            B ≤ B + U := by linarith
            _ ≤ 2 * D * (B + U) := by
              exact le_mul_of_one_le_left (by positivity) (by linarith)
        · have hsm : ContDiffAt ℝ k (spin y) 0 :=
            (hs y hy').smooth.of_le (by exact_mod_cast hk)
          have hsm' : ContDiffAt ℝ k (spin Y) 0 :=
            hY.smooth.of_le (by exact_mod_cast hk)
          change ‖iteratedFDeriv ℝ k (spin y - spin Y) 0‖ ≤ _
          rw [iteratedFDeriv_sub_apply hsm hsm']
          exact (norm_sub_le _ _).trans
            (by nlinarith [hspos y hy' k hk (Nat.pos_of_ne_zero hk0),
              hspos Y (Finset.mem_insert_self _ _) k hk (Nat.pos_of_ne_zero hk0)])
      have ht := tangent_jet hY hd
      have hscaled := ht.smul X.eps⁻¹
      simp only [StepData.legs, legValue, hy, ite_true, tang_sub_pole]
      apply hscaled.mono
      have hpos : 0 ≤ X.eps⁻¹ := by unfold StepData.eps; positivity
      rw [Real.norm_of_nonneg hpos]
      calc
        _ = K * (X.eps⁻¹ * (B + U)) := by dsimp [K]; ring
        _ ≤ K * R := mul_le_mul_of_nonneg_left hscale (by dsimp [K]; positivity)
        _ ≤ C * R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (zero_le_one.trans hD))
          (zero_le_one.trans hR)
    · simp only [StepData.legs, legValue, hy, ite_false]
      exact (LiftFlatScore.JetAt.const r (0 : Amb n) 0).mono (by simp; positivity)

end SigmaModel.WindowRetained
