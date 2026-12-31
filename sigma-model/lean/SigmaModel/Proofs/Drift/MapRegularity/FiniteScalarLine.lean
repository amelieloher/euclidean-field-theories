module

public import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment

/-!
# Uniform finite covariance and prediction jets, L2343–2348

The scalar inverse estimate applies to the folded input variation
in the degree-two tensor norm. The output rate is measured in block units.
-/

@[expose] public section

open scoped ENNReal Matrix Matrix.Norms.Operator

namespace SigmaModel.DriftMapRegularity

noncomputable section

theorem scalar_variation_entry {X : Type} [AddCommGroup X] (P : Periods X)
    {d : ℕ} (hd : 0 < d) (T T' : DriftTensors d X) {h δ : ℝ}
    (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hb : driftTensorNorm P.dist h (T.entry 2 - T'.entry 2) ≤ ENNReal.ofReal δ)
    (x y : X) :
    |T'.K x y - T.K x y| ≤ δ * Real.exp (-h * P.dist x y) := by
  let I : Fin 2 → X := ![x, y]
  let w : Amb d := EuclideanSpace.single ⟨0,hd⟩ 1
  have hw : ‖w‖ = 1 := by simp [w]
  have he := entry_abs_le hδ hb I (fun _ => w) (fun _ => hw.le)
  have hD : P.dist x y ≤ ⨆ i : Fin 2, ⨆ j : Fin 2, P.dist (I i) (I j) := by
    exact (le_ciSup (Set.finite_range (fun j : Fin 2 => P.dist (I 0) (I j))).bddAbove 1).trans
      (le_ciSup (Set.finite_range (fun i : Fin 2 => ⨆ j : Fin 2, P.dist (I i) (I j))).bddAbove 0)
  rw [abs_sub_comm]
  refine (by simpa [DriftTensors.entry, I, hw] using he :
    |T.K x y - T'.K x y| ≤
      δ * Real.exp (-h * ⨆ i : Fin 2, ⨆ j : Fin 2, P.dist (I i) (I j))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hD (neg_nonpos.mpr hh))) hδ

theorem finite_covariance_line_estimate {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] {g : StepGrid} {Ag : ℕ → ℝ}
    (hg : g.IsRegular Ag) (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    {d : ℕ} (hd : 0 < d) (T T' : DriftTensors d X)
    {a b h R δ : ℝ} (ha : 0 < a) (hab : a < b) (hbh : b ≤ h)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hD : driftTensorNorm P.dist h (T.entry 2 - T'.entry 2) ≤ ENNReal.ofReal δ)
    (v : ℝ) (n : ℕ)
    (hUnit : IsUnit (Matrix.of (T.mix T' v).K + (driftAverageMatrix g P Q)ᵀ *
      driftAverageMatrix g P Q))
    (hb : ∀ x y, |((Matrix.of (T.mix T' v).K + (driftAverageMatrix g P Q)ᵀ *
      driftAverageMatrix g P Q)⁻¹ : Matrix X X ℝ) x y| ≤ R * Real.exp (-b * P.dist x y)) :
    let C (u : ℝ) : Matrix X X ℝ := (Matrix.of (T.mix T' u).K +
      (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q)⁻¹
    let E := latticeExpSum (b - a)
    let M := (n.factorial : ℝ) * max 1 (R * E) ^ (n + 1) * max 1 E ^ n
    (∀ x y, ContDiffAt ℝ n (fun u => C u x y) v) ∧
    ∀ j ≤ n, ∀ x y k l,
      |iteratedDeriv j (fun u => C u
        (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k))
        (ObsEnergy.blockSiteEquiv hg.lawful hPQ (y,l))) v| ≤
      (M * Real.exp (a * euclNorm (l.val - k.val))) *
        Real.exp (-(a * g.side) * Q.dist x y) * δ ^ j := by
  intro C E M
  let H := Matrix.of T.K + (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q
  let D : Matrix X X ℝ := Matrix.of T'.K - Matrix.of T.K
  have he (u : ℝ) : C u = (H + u • D)⁻¹ := by
    change _ = (precisionLine (driftAverageMatrix g P Q) (Matrix.of T.K) (Matrix.of T'.K) u)⁻¹
    rw [precisionLine_mix]
  have hu : IsUnit (H + v • D) := by
    change IsUnit (precisionLine (driftAverageMatrix g P Q) (Matrix.of T.K) (Matrix.of T'.K) v)
    rwa [precisionLine_mix]
  have hCb (x y : X) : |((H + v • D)⁻¹ : Matrix X X ℝ) x y| ≤
      R * Real.exp (-b * P.dist x y) := by rw [← he]; exact hb x y
  have hDb (x y : X) : |D x y| ≤ (1 * δ) * Real.exp (-b * P.dist x y) := by
    obtain ⟨_, _, hm⟩ := TorusSiteDist.proof
    change |T'.K x y - T.K x y| ≤ _
    refine (scalar_variation_entry P hd T T' (ha.le.trans (hab.le.trans hbh)) hδ hD x y).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hbh) ((hm X P).nonneg _ _))) hδ
  refine ⟨fun x y => ?_, fun j hj x y k l => ?_⟩
  · simp_rw [he]
    exact inverse_line_smooth (Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap H D hu n
  · simp_rw [he]
    have hh := inverse_jet_quotient P ha.le hab hR zero_le_one hδ H D v hu hCb hDb n j hj
      (ObsEnergy.blockSiteEquiv hg.lawful hPQ (x,k))
      (ObsEnergy.blockSiteEquiv hg.lawful hPQ (y,l))
    simp only [one_mul] at hh
    have hm : 0 ≤ M := by dsimp [M]; positivity
    exact hh.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (fine_bound_to_coarse hg.lawful P Q hPQ x y k l ha.le) hm)
      (pow_nonneg hδ _)).trans_eq (by ring))

end

end SigmaModel.DriftMapRegularity
