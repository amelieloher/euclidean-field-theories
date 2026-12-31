module

public import SigmaModel.Proofs.Mob.Radial.ReferenceMean
public import SigmaModel.Proofs.Mob.Radial.HistoryStep
public import SigmaModel.Proofs.Cost.AngleChord.Harmonic
public import SigmaModel.Proofs.Spin.MeanLinear.Terminal
public import SigmaModel.Proofs.Spin.Prediction.PeriodTests

/-!
# Reference estimates in the degree-one tensor coordinates
L5173–L5184 and L5257–L5261. The normalized reference mean is the
degree-one isometric readout of the weighted microscopic predictions.
-/

public section

namespace SigmaModel.MobRadialBounds

open MeasureTheory Bg SpinPredictionBounds SpinGrouped SpinMeanLinear CostAngleChord
open scoped ENNReal NNReal

private theorem iso_readout {n : ℕ} (v : Tensor n 1) :
    degreeOneIso n (WithLp.toLp 2 (fun i : Fin n => v (fun _ => i))) = v := by
  let x := (degreeOneIso n).symm v
  have hx : degreeOneIso n x = v := LinearIsometryEquiv.apply_symm_apply _ _
  suffices he : x = WithLp.toLp 2 (fun i : Fin n => v (fun _ => i)) by rw [← he,hx]
  by_cases hzero : x = 0
  · rw [hzero,map_zero] at hx
    rw [← hx,hzero]
    rfl
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hzero
  let q : Sph n := ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']⟩
  have hq : x = ‖x‖ • (q : Amb n) := by
    change x = ‖x‖ • (‖x‖⁻¹ • x)
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have hv : v = ‖x‖ • degreeOneIso n (q : Amb n) := by
    rw [← hx,← map_smul,← hq]
  ext i
  rw [hv]
  change x i = ‖x‖ * degreeOneIso n (q : Amb n) (fun _ => i)
  have heq : degreeOneIso n (q : Amb n) (fun _ => i) = (q : Amb n) i := by
    rw [← harmonic_one_eq]
    unfold harmonic
    have hs : symTraceless n 1 = ⊤ := by
      apply top_unique
      intro T _
      constructor
      · intro σ J
        rw [show J ∘ σ = J from funext fun a => congrArg J (Subsingleton.elim (σ a) a)]
      · intro a b hab
        exact (hab (Subsingleton.elim _ _)).elim
    rw [show (symTraceless n 1).starProjection (tensorPow 1 (q : Amb n)) =
      tensorPow 1 (q : Amb n) from Submodule.starProjection_eq_self_iff.mpr (by rw [hs]; trivial)]
    have hz : ‖tensorPow 1 (q : Amb n)‖ = 1 := by
      have hiso : tensorPow 1 (q : Amb n) =
          LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (Equiv.funUnique (Fin 1) (Fin n)).symm (q : Amb n) := by
        ext J
        change (∏ a : Fin 1, (q : Amb n) (J a)) = (q : Amb n) (J default)
        exact Fin.prod_univ_one _
      rw [hiso,LinearIsometryEquiv.norm_map]
      simp
    rw [hz,inv_one,one_smul]
    change (∏ _a : Fin 1, (q : Amb n) i) = (q : Amb n) i
    simp
  rw [heq]
  exact congrArg (fun a : Amb n => a i) hq

theorem reference_history_lp {n L k r : ℕ} {X : TorusChain}
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ}
    (hrk : r ≤ k) (p : ℝ≥0) (a : Lattice) (s sr v t : ℝ)
    (_hs : 0 < s) (hsr : 0 < sr) (hv : 0 < v)
    (T : SpinPredictionData n 1 g b 0) (A : ℝ)
    (V : ReferenceTest (n := n) (l := 1) (S := spinWindow 0 (spinRadius 1 (b r)))
      A (fun y => A * spinDecay (euclNorm (y.1-0))))
    (hV : ∀ (q : Config Lattice n) (z : Lattice),
      sr⁻¹ • spinCellMean (L^r) z none (fun x =>
        T.amplitude r x • T.test r x (fun y => q y.1)) =
        v • V.val (fun y => q (y.1+z)))
    (hnorm :
      let I : Fin (k+1) := ⟨r,by omega⟩
      let U := fun q : X.LocHistory k n =>
        spinMeanVector 0 (L^k) sr X a none (q ⟨0,by omega⟩)
      let P := fun q : X.LocHistory k n =>
        sr⁻¹ • spinCellMean (L^k) a none (fun x =>
          T.amplitude r x • (WithLp.toLp 2 fun i : Fin n =>
            T.eval (X.per r) r x (q I) (fun _ => i)))
      eLpNorm (U-P) (p:ℝ≥0∞) (X.locHistoryLaw g b β k) ≤ ENNReal.ofReal t)
    (hT : ∀ x, SpinCOne (T.test r x)) :
    let I : Fin (k+1) := ⟨r,by omega⟩
    let E := fun q : X.LocHistory k n =>
      degreeOneIso n (spinMeanVector 0 (L^k) s X a none (q ⟨0,by omega⟩))
    SpinLpLe (X.locHistoryLaw g b β k) p
      (historyCell X I (L^(k-r)) a (spinRadius 1 (b r)) V.val - (s/sr/v) • E)
      (v⁻¹*t) := by
  intro I E
  let U := fun q : X.LocHistory k n =>
    spinMeanVector 0 (L^k) sr X a none (q ⟨0,by omega⟩)
  let P := fun q : X.LocHistory k n =>
    sr⁻¹ • spinCellMean (L^k) a none (fun x =>
      T.amplitude r x • (WithLp.toLp 2 fun i : Fin n =>
        T.eval (X.per r) r x (q I) (fun _ => i)))
  have hUm : StronglyMeasurable U := by
    change StronglyMeasurable (sr⁻¹ • (fun q : X.LocHistory k n =>
      spinCellMean (L^k) a none (fun x => (q ⟨0,by omega⟩ ((X.per 0).proj x) : Amb n))))
    apply StronglyMeasurable.const_smul
    apply cellMean_measurable
    intro x hx
    exact (continuous_subtype_val.comp
      ((continuous_apply _).comp (continuous_apply _))).stronglyMeasurable
  have hPm : StronglyMeasurable P := by
    change StronglyMeasurable (sr⁻¹ • (fun q : X.LocHistory k n =>
      spinCellMean (L^k) a none (fun x => T.amplitude r x •
        (WithLp.toLp 2 fun i : Fin n => T.eval (X.per r) r x (q I) (fun _ => i)))))
    apply StronglyMeasurable.const_smul
    apply cellMean_measurable
    intro x hx
    change StronglyMeasurable (T.amplitude r x • (fun q : X.LocHistory k n =>
      WithLp.toLp 2 fun i : Fin n => T.eval (X.per r) r x (q I) (fun _ => i)))
    apply StronglyMeasurable.const_smul
    have hp : Measurable (fun q : X.LocHistory k n => q I) := measurable_pi_apply I
    have hm := (eval_measurable (X.per r) T x (hT x)).comp_measurable hp
    have he : (fun q : X.LocHistory k n => WithLp.toLp 2 fun i : Fin n =>
        T.eval (X.per r) r x (q I) (fun _ => i)) =
      fun q => (degreeOneIso n).symm (T.eval (X.per r) r x (q I)) := by
      funext q
      apply (degreeOneIso n).injective
      rw [iso_readout,LinearIsometryEquiv.apply_symm_apply]
    rw [he]
    exact (degreeOneIso n).symm.continuous.comp_stronglyMeasurable hm
  have h := moment_isometry (degreeOneIso n) (show SpinLpLe _ p (U-P) t from
    ⟨hUm.sub hPm,hnorm⟩)
  have h' := h.smul (-v⁻¹)
  rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr hv.le)] at h'
  convert h' using 1
  funext q
  have hP : degreeOneIso n (P q) =
      v • historyCell X I (L^(k-r)) a (spinRadius 1 (b r)) V.val q := by
    have hh := normalized_reference_mean hrk T V hV
      (fun y => q I ((X.per r).proj y)) a
    unfold P spinCellMean at *
    simp only [map_smul,map_sum,iso_readout]
    exact hh
  have hU : degreeOneIso n (U q) = (s/sr) • E q := by
    unfold U E spinMeanVector
    rw [map_smul,map_smul,smul_smul]
    congr 1
    field_simp
  change historyCell X I (L^(k-r)) a (spinRadius 1 (b r)) V.val q -
    (s/sr/v) • E q = (-v⁻¹) • degreeOneIso n (U q-P q)
  rw [map_sub,hU,hP,smul_sub,smul_smul,smul_smul]
  rw [show -v⁻¹ * v = -1 by rw [neg_mul,inv_mul_cancel₀ hv.ne'],
    show -v⁻¹ * (s/sr) = -(s/sr/v) by ring, neg_smul, neg_one_smul]
  abel

end SigmaModel.MobRadialBounds
