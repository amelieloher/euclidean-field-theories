module

public import SigmaModel.Proofs.Mob.RadialReduction.ReferenceObservables
public import SigmaModel.Proofs.Mob.RadialReduction.ReferencePrefix
public import SigmaModel.Proofs.Mob.RadialReduction.ApproximationBudget

/-! L5188–L5191. Bounds and measurability of the reference mean on the final history. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- The two normalized means used in the reduction. -/
@[expose] noncomputable def referenceMean {n D l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) (Z : ℝ) (X : TorusChain) (a : Lattice)
    (hlk : l ≤ k) (q : X.LocHistory k n) : Amb n :=
  Z⁻¹ • spinCellMean D a none (fun x => T.amplitude l x •
    readVector (T.eval (X.per l) l x (q ⟨l,by omega⟩)))

theorem referenceMean_measurable {n D l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) (Z : ℝ) (X : TorusChain) (a : Lattice)
    (hlk : l ≤ k) (hT : ∀ x, SpinCOne (T.test l x)) :
    StronglyMeasurable (referenceMean (D := D) T Z X a hlk) := by
  unfold referenceMean spinCellMean
  have hm (x : Lattice) : StronglyMeasurable
      (fun q : X.LocHistory k n => readVector (T.eval (X.per l) l x (q ⟨l,by omega⟩))) :=
    (readVector (n := n)).continuous.comp_stronglyMeasurable
      ((SpinPredictionBounds.eval_measurable (X.per l) T x (hT x)).comp_measurable
        (measurable_pi_apply (⟨l,by omega⟩ : Fin (k+1))))
  exact ((Finset.stronglyMeasurable_fun_sum (spinDescendants D a none)
    (fun x _ => (hm x).const_smul (T.amplitude l x))).const_smul
    ((spinDescendants D a none).card:ℝ)⁻¹).const_smul Z⁻¹

theorem referenceMean_bound {n D l k : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (T : SpinPredictionData n 1 g b 0) {A Z : ℝ} (hA : 0 ≤ A) (hZ : 0 < Z)
    (X : TorusChain) (a : Lattice) (hlk : l ≤ k)
    (hweight : ∀ x, 0 ≤ T.amplitude l x/Z ∧ T.amplitude l x/Z ≤ 4)
    (hT : ∀ x (q : Config (spinPredWindow g b 0 l x) n),
      ‖T.test l x (ambientConfig q)‖ ≤ A) (q : X.LocHistory k n) :
    ‖referenceMean (D := D) T Z X a hlk q‖ ≤ 4*A := by
  classical
  unfold referenceMean spinCellMean
  rw [Finset.smul_sum,Finset.smul_sum]
  have hC : 0 ≤ ((spinDescendants D a none).card:ℝ)⁻¹ := by positivity
  let S := spinDescendants D a none
  calc
    _ ≤ ∑ x ∈ S, ‖Z⁻¹ • ((S.card:ℝ)⁻¹ • T.amplitude l x •
        readVector (T.eval (X.per l) l x (q ⟨l,by omega⟩)))‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ S, (S.card:ℝ)⁻¹*(4*A) := by
      apply Finset.sum_le_sum
      intro x hx
      have hw := hweight x
      have ha : 0 ≤ T.amplitude l x := by
        have hh := mul_nonneg hw.1 hZ.le
        rwa [div_mul_cancel₀ _ hZ.ne'] at hh
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hZ.le),
        abs_of_nonneg (show 0 ≤ (S.card:ℝ)⁻¹ by positivity),abs_of_nonneg ha,
        LinearIsometryEquiv.norm_map]
      have hh := hT x (spinRestrict (X.per l) (spinPredWindow g b 0 l x) (q ⟨l,by omega⟩))
      calc
        _ = (S.card:ℝ)⁻¹*(T.amplitude l x/Z*‖T.eval (X.per l) l x (q ⟨l,by omega⟩)‖) := by
          rw [div_eq_mul_inv]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hw.2 hh (norm_nonneg _) (by norm_num)) hC
    _ ≤ 4*A := by
      by_cases hs : S.card = 0
      · simp [hs,hA]
      · have hs' : (S.card:ℝ) ≠ 0 := by exact_mod_cast hs
        simp [← mul_assoc,mul_inv_cancel₀ hs']

/-- Transfer the finite-prefix estimate of the reference difference, and scale both means
to the target normalization. -/
theorem referenceMean_prefix_error {n L l i k : ℕ} [NeZero L] (hn : 3 ≤ n)
    (hli : l ≤ i) (hik : i ≤ k) (t w : ℕ) [NeZero t] [NeZero w]
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hX : (rectChain (towerSide L t k) (towerSide L w k)).IsCompatible g k)
    (hreg : ∀ u < k, (g u).IsRegular Ag ∧ 0 < b u)
    (p : ℝ≥0) {Z Zl C : ℝ} (hZ : 0 < Z) (hZl : 0 < Zl) (hC : 0 ≤ C)
    (hratio : Zl/Z ≤ 2) (a : Lattice) (T : SpinPredictionData n 1 g b 0)
    (hT : ∀ x, SpinCOne (T.test l x))
    (h : let t' := L^(k-i)*t
      let w' := L^(k-i)*w
      letI : NeZero t' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne t)⟩
      letI : NeZero w' := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne w)⟩
      let X := rectChain (towerSide L t' i) (towerSide L w' i)
      eLpNorm (fun q : X.LocHistory i n => spinMeanVector 0 (L^i) Zl X a none (q 0) -
        referenceMean (D := L^i) T Zl X a hli q) (p:ℝ≥0∞)
        (X.locHistoryLaw g b β i) ≤ ENNReal.ofReal C) :
    let X := rectChain (towerSide L t k) (towerSide L w k)
    SpinLpLe (X.locHistoryLaw g b β k) p
      (fun q : X.LocHistory k n => ‖spinMeanVector 0 (L^i) Z X a none (q 0) -
        referenceMean (D := L^i) T Z X a (hli.trans hik) q‖) (2*C) := by
  intro X
  have hread (v : Tensor n 1) : readVector v = WithLp.toLp 2 (fun j : Fin n => v (fun _ => j)) := by
    ext j
    simp
  have hpref := prefix_reference_estimate hn hli hik t w hX hreg p C Zl a T hT
    (by simpa only [referenceMean,hread] using h)
  have hh := scale_reference_lp hZ hZl hC hratio hpref
  simpa only [spinMeanVector,referenceMean,hread] using hh

end SigmaModel.MobRadialReduction
