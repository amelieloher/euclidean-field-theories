module

public import SigmaModel.Statements.FieldLimit.Observed
public import SigmaModel.Proofs.Lift.BandFine.Folding
public import SigmaModel.Proofs.Drift.HighPrediction.PredictionKernel
public import SigmaModel.Proofs.Mob.MeanCloseness.Geometry

/-! Identify the descendant average in L7981–L7986 with the planar prediction. -/

public section

namespace SigmaModel.FieldObserved

open scoped Matrix
noncomputable section

private theorem prediction_shift {φ : ℝ → ℝ} {L : ℕ} {Ag : ℕ → ℝ} {F : FormClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag)
    (hκ : ∀ a, IsForm F (κ a)) (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
    (i m : ℕ) (x Y Z : Lattice) :
    predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • Z) (Y + Z) =
      predChain (fun _ : ℕ => ordinaryGrid φ L) C i m x Y := by
  induction m generalizing x Y Z with
  | zero => simp [predChain, kerOne]
  | succ m ih =>
    let z := L • Z
    have hz : (L ^ (m + 1)) • Z = (L ^ m) • z := by rw [pow_succ, mul_smul]
    simp only [predChain, kerMul, hz]
    rw [← (Equiv.addRight z).tsum_eq
      (fun w => predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • z) w *
        (ordinaryGrid φ L).pred (C (i + m)) w (Y + Z))]
    apply tsum_congr
    intro w
    have hs : Summable (fun u => |κ (i + m) u|) := by
      simpa only [convKer, sub_zero, Real.norm_eq_abs] using
        (ObsFold.conv_abs (hκ (i + m))).row 0
    change predChain (fun _ : ℕ => ordinaryGrid φ L) C i m (x + (L ^ m) • z) (w + z) *
      (ordinaryGrid φ L).pred (C (i + m)) (w + z) (Y + Z) = _
    have hp := DriftHighPrediction.prediction_translate hg hs (ht.cov (i + m)) w Y Z
    rw [LiftBandFine.ordinary_mat] at hp
    rw [ih, hp]

private theorem folded_action {G : Type} [Fintype G] {n : ℕ}
    (P : Lattice → G) (r : Lattice → ℝ) (hr : Summable (fun v => ‖r v‖))
    (q : Config G n) :
    (∑ y, (∑' z : {z // P z = y}, r z.1) • (q y : Amb n)) =
      ∑' z, r z • (q (P z) : Amb n) := by
  let f := fun z => r z • (q (P z) : Amb n)
  have hf : Summable f := Summable.of_norm (by simpa [f, norm_smul] using hr)
  change _ = ∑' z, f z
  rw [← hf.hasSum.tsum_fiberwise P |>.tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro y _
  have H : Summable (fun z : {z // P z = y} => r z.1) := hr.of_norm.subtype _
  rw [← H.tsum_smul_const]
  apply tsum_congr
  intro z
  simp [f, z.property]

/-- Descendant linear mean is the convolution of the translated observations. -/
theorem linear_eq {φ : ℝ → ℝ} {L k n : ℕ} {Ag : ℕ → ℝ} {F : FormClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag)
    (hκ : ∀ a, IsForm F (κ a)) (ht : IsFreeTower (fun _ : ℕ => ordinaryGrid φ L) κ C)
    {G : Type} [Fintype G] (P : Lattice → G) (Y : Lattice) (q : Config G n) :
    spinCellMean (L ^ k) Y none (fun x =>
      ∑ y, (∑' z : {z // P z = y}, predChain (fun _ => ordinaryGrid φ L) C 0 k x z.1) •
        (q y : Amb n)) =
      ∑' v, fieldAveragePred (fun _ => ordinaryGrid φ L) C L k v •
        (q (P (Y + v)) : Amb n) := by
  classical
  let g := fun _ : ℕ => ordinaryGrid φ L
  let d := L ^ k
  let a : (Fin 2 → Fin d) → Lattice := fun u i => (u i : ℕ)
  have hr (x : Lattice) : Summable (fun v => ‖predChain g C 0 k x v‖) :=
    (LiftBandFine.chain_abs (fun _ => hg) ht 0 k).row x
  have hinj : Function.Injective (fun u : Fin 2 → Fin d => fun i => (d : ℤ) * Y i + u i) := by
    intro u v h
    funext i
    apply Fin.ext
    have he := congrFun h i
    exact_mod_cast (add_left_cancel he : (u i : ℤ) = (v i : ℤ))
  unfold spinCellMean
  dsimp only
  rw [SpinMeanProof.descendants_card]
  simp only [Option.isNone_none, ite_true, spinDescendants, spinCellOffsets]
  rw [Finset.sum_image hinj.injOn]
  have hrow (u : Fin 2 → Fin d) :
      (∑ y, (∑' z : {z // P z = y},
        predChain g C 0 k (fun i => (d : ℤ) * Y i + u i) z.1) • (q y : Amb n)) =
        ∑' v, predChain g C 0 k (a u) v • (q (P (Y + v)) : Amb n) := by
    rw [folded_action P _ (hr _)]
    rw [← (Equiv.addLeft Y).tsum_eq]
    apply tsum_congr
    intro v
    change predChain g C 0 k (fun i => (d : ℤ) * Y i + u i) (Y + v) • _ = _
    have he : (fun i => (d : ℤ) * Y i + u i) = a u + (L ^ k) • Y := by
      funext i
      simp [a, d, nsmul_eq_mul, add_comm]
    rw [he, add_comm Y v, prediction_shift hg hκ ht]
    change _ • (q (P (Y + v)) : Amb n) = _ • (q (P (v + Y)) : Amb n)
    rw [add_comm v Y]
  change ((d ^ 2 : ℕ) : ℝ)⁻¹ •
    ∑ u : Fin 2 → Fin d, (∑ y, (∑' z : {z // P z = y},
      predChain g C 0 k (fun i => (d : ℤ) * Y i + u i) z.1) • (q y : Amb n)) = _
  simp_rw [hrow]
  have hs (u : Fin 2 → Fin d) :
      Summable (fun v => predChain g C 0 k (a u) v • (q (P (Y + v)) : Amb n)) :=
    Summable.of_norm (by simpa [norm_smul] using hr (a u))
  rw [← Summable.tsum_finsetSum (fun u _ => hs u), ← tsum_const_smul'']
  apply tsum_congr
  intro v
  rw [← Finset.sum_smul, smul_smul]
  unfold fieldAveragePred
  dsimp [d, a, g]
  push_cast
  rw [← pow_mul, mul_comm k 2]

/-- The normalized degree-one descendant mean is the Mob cell mean. -/
theorem mean_eq {t w n d : ℕ} [NeZero t] [NeZero w]
    (ht : d ≤ t) (hw : d ≤ w) (Y : Lattice) (Z : ℝ)
    (q : Config (Site t w) n) :
    Z⁻¹ • spinCellMean d Y none (fun x => (q ((Periods.square t w).proj x) : Amb n)) =
      mobMean Z (square (fieldCorner t w d Y) d) q := by
  have h := MobMeanProof.harmonic_mean_eq ht hw Y Z q
  simp only [CostAngleChord.harmonic_one_eq, ← map_sum, ← map_smul, spinCellMean] at h
  apply (CostAngleChord.degreeOneIso n).injective
  exact h

end
end SigmaModel.FieldObserved
