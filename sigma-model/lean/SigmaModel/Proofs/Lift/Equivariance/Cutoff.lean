module

public import SigmaModel.Proofs.Lift.Equivariance.Completion
public import SigmaModel.Proofs.Bg.Gauss.Cutoff.FlatCutoff
public import SigmaModel.Proofs.Tools.SphereBasics.Geometry

/-! Common cutoff and rotation of the auxiliary completion, L4018–L4020. -/

public section

namespace SigmaModel.LiftOneProof

open Bg

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

theorem completeV_rotate (x : X.Grp i) (V : Config (X.Grp (i + 1)) n)
    (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    completeV D X i x (rotConfig r V) = rotConfig r (completeV D X i x V) := by
  classical
  funext j
  simp only [completeV, rotConfig]
  split <;> simp_all

theorem completeQ_rotate (x : X.Grp i) (q : Config (X.Grp i) n)
    (V : Config (X.Grp (i + 1)) n) (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    completeQ D X i x (rotConfig r q) (rotConfig r V) =
      rotConfig r (completeQ D X i x q V) := by
  classical
  funext y
  simp only [completeQ, completeV_rotate, rotConfig]
  split <;> simp_all

private theorem fine_rotate (b : ℝ) (k : ℕ) (q : Config (X.Grp k) n)
    (e : EdgeOf (X.Grp k)) (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    X.liftFineChord b k (rotConfig r q) e = X.liftFineChord b k q e := by
  unfold TorusChain.liftFineChord Periods.diff
  change Real.sqrt b * ‖r (q ((X.per k).tip e)) - r (q e.1)‖ = _
  rw [← map_sub, r.norm_map]

omit [NeZero L] in
private theorem parent_rotate (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x : X.Grp i) (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    X.liftParentChord D.grid D.strength i (rotConfig r q) (rotConfig r V) x =
      X.liftParentChord D.grid D.strength i q V x := by
  unfold TorusChain.liftParentChord
  change Real.sqrt D.strength * ‖r (q x) -
    r (V ((X.per i).blockOf D.grid (X.per (i + 1)) x))‖ = _
  rw [← map_sub, r.norm_map]

omit [NeZero L] in
theorem cutoff_rotate (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x : X.Grp i) (r : Amb n ≃ₗᵢ[ℝ] Amb n) :
    X.liftCutoff D.grid D.strength D.nextStrength i x (rotConfig r q) (rotConfig r V) =
      X.liftCutoff D.grid D.strength D.nextStrength i x q V := by
  classical
  unfold TorusChain.liftCutoff
  apply Finset.prod_congr rfl
  intro e _
  rcases e with e | e | y <;>
    simp only [TorusChain.liftPatchChords, fine_rotate, parent_rotate]

omit [NeZero L] in
private theorem small_parent (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n)
    (x y : X.Grp i) (hs : 1 < Real.log D.strength)
    (hscale : 2 * Real.log D.strength < Real.sqrt D.strength)
    (hχ : X.liftCutoff D.grid D.strength D.nextStrength i x q V ≠ 0)
    (hy : (X.per i).blockOf D.grid (X.per (i + 1)) y ∈ patch D X i x) :
    0 < inner ℝ (V ((X.per i).blockOf D.grid (X.per (i + 1)) y) : Amb n) (q y) := by
  classical
  let s := Real.log D.strength
  obtain ⟨_, _, hcut⟩ := Bg.RescaledCutoff.proof 0
  obtain ⟨_, _, _, hzero, _⟩ := hcut (s ^ 2) ((2 * s) ^ 2) (by dsimp [s]; nlinarith)
  have hc : X.liftParentChord D.grid D.strength i q V y < 2 * s := by
    by_contra! h
    have hz := hzero (X.liftParentChord D.grid D.strength i q V y ^ 2)
      (by dsimp [s] at *; nlinarith)
    apply hχ
    unfold TorusChain.liftCutoff
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (Sum.inr y)))
    have hy' : y ∈ X.liftBlockSites D.grid i (patch D X i x) := by
      simp [TorusChain.liftBlockSites, hy]
    change Bg.descendingCutoff (s ^ 2) ((2 * s) ^ 2)
      (X.liftPatchChords D.grid D.strength D.nextStrength i
        (patch D X i x) q V (Sum.inr (Sum.inr y)) ^ 2) = 0
    simpa only [TorusChain.liftPatchChords, hy', ite_true] using hz
  unfold TorusChain.liftParentChord at hc
  have hn : ‖(q y : Amb n) - V ((X.per i).blockOf D.grid (X.per (i + 1)) y)‖ ≤ 1 := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn.le (Real.sqrt_nonneg D.strength)
    rw [mul_one] at hm
    exact (not_lt_of_ge hm) (hc.trans hscale)
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (Tools.inner_ge_half_of_chord _ _ hn)

theorem completion_positive (hg : D.grid.IsLawful) (hT : LiftPatchPeriod D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i + 1)) n) (x : X.Grp i)
    (hs : 1 < Real.log D.strength)
    (hscale : 2 * Real.log D.strength < Real.sqrt D.strength)
    (hχ : X.liftCutoff D.grid D.strength D.nextStrength i x q V ≠ 0) :
    ∀ y, 0 < inner ℝ (completeV D X i x V (D.chart.parent y) : Amb n)
      (completeQ D X i x q V y : Amb n) := by
  classical
  intro y
  unfold completeQ
  split_ifs with hy
  · have hp := parent_pull D X i hg hT x y
    rw [hp] at hy
    unfold completeV
    rw [ite_eq_left hy, ← hp]
    exact small_parent D X i q V x _ hs hscale hχ (hp ▸ hy)
  · have hnorm := Tools.spin_norm (completeV D X i x V (D.chart.parent y))
    simp [hnorm]

end SigmaModel.LiftOneProof
