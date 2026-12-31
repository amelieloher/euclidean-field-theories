module

public import Phi44.Proofs.S1314.TorusRev.Infra.Semigroup.Restart
public import Phi44.Proofs.S1314.TorusRev.Wiener.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Ring

/-!
# Restart of the Wiener driver

The future increment path of the driver in the diffusion of
the Langevin dynamics of the paper has the original Wiener
law and is independent of the full past. Both assertions are on path space.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal

namespace Phi44.Proofs.TorusRev.Infra

open Wiener

variable (ι : Type*) [Fintype ι]

theorem measurable_semigroupShiftDriver (s : ℝ≥0) :
    Measurable (semigroupShiftDriver s : WienerPath ι → WienerPath ι) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    ((continuous_eval_const (s + t)).sub
      (continuous_eval_const s)).measurable

private theorem wienerShift_comap_le (s u : ℝ≥0) :
    (wienerFiltration ι u : MeasurableSpace (WienerPath ι)).comap (semigroupShiftDriver s) ≤
      wienerFiltration ι (s + u) := by
  have he : wienerFiltration ι u =
      MeasurableSpace.comap (fun w : WienerPath ι => fun t : Iic u => w t.1) inferInstance :=
    Filtration.natural_eq_comap _ _ u
  rw [he, MeasurableSpace.comap_comp]
  have hm : Measurable[wienerFiltration ι (s + u)]
      (fun w : WienerPath ι => fun t : Iic u => semigroupShiftDriver s w t.1) := by
    let : MeasurableSpace (WienerPath ι) := wienerFiltration ι (s + u)
    apply measurable_pi_iff.2
    intro t
    have ht : s + t.1 ≤ s + u := add_le_add_right t.2 s
    have hs : s ≤ s + u := le_add_of_nonneg_right (zero_le : 0 ≤ u)
    exact (measurable_eval_wienerFiltration (ι := ι) ht).sub (measurable_eval_wienerFiltration (ι := ι) hs)
  exact hm.comap_le

private theorem wienerShift_increment_eq (s u v : ℝ≥0) :
    (fun w : WienerPath ι => semigroupShiftDriver s w v - semigroupShiftDriver s w u) =
      fun w => w (s + v) - w (s + u) := by
  funext w
  change w (s + v) - w s - (w (s + u) - w s) = _
  abel

/-- The Brownian future increment path has the original Wiener law. -/
theorem semigroupShiftDriver_map_wiener (s : ℝ≥0) :
    (wienerMeasure ι).map (semigroupShiftDriver s) = wienerMeasure ι := by
  let S : WienerPath ι → WienerPath ι := semigroupShiftDriver s
  have hS : Measurable S := measurable_semigroupShiftDriver ι s
  let μ := wienerMeasure ι
  have hp : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  refine (isWienerLaw_iff ι).mp ⟨hp, ?_, ?_, ?_⟩
  · have he : MeasurableSet {w : WienerPath ι | w 0 = 0} :=
      (measurableSet_singleton (0 : EuclideanSpace ℝ ι)).preimage
        (continuous_eval_const 0).measurable
    rw [ae_map_iff hS.aemeasurable he]
    exact ae_of_all _ (semigroupShiftDriver_zero s)
  · intro u v huv
    have hm : Measurable (fun γ : WienerPath ι => γ v - γ u) :=
      ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
    rw [Measure.map_map hm hS, Function.comp_def, wienerShift_increment_eq,
      map_increment_wienerMeasure ι (add_le_add_right huv s)]
    congr 2
    push_cast
    ring
  · intro u v huv
    let J (w : WienerPath ι) := w v - w u
    have hJ : Measurable J :=
      ((continuous_eval_const v).sub (continuous_eval_const u)).measurable
    have hInd := indep_past_wienerMeasure ι (add_le_add_right huv s)
    have h₁ := wienerShift_comap_le ι s u
    have h₂ : (MeasurableSpace.comap J inferInstance).comap S ≤
        MeasurableSpace.comap (fun w : WienerPath ι => w (s + v) - w (s + u)) inferInstance := by
      rw [MeasurableSpace.comap_comp]
      change MeasurableSpace.comap (fun w => semigroupShiftDriver s w v -
        semigroupShiftDriver s w u) _ ≤ _
      rw [wienerShift_increment_eq]
    have h := indep_of_indep_of_le hInd h₁ h₂
    rw [Indep_iff] at h ⊢
    intro A B hA hB
    have hmA : MeasurableSet A := (wienerFiltration ι).le u A hA
    have hmB : MeasurableSet B := hJ.comap_le B hB
    rw [Measure.map_apply hS (hmA.inter hmB), Measure.map_apply hS hmA, Measure.map_apply hS hmB,
      preimage_inter]
    exact h _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩

/-- The future increment path is independent of the sigma algebra of all past
evaluations. Gaussianity upgrades pairwise zero covariance to independence of
the two coordinate processes. -/
theorem semigroupShiftDriver_indep_past (s : ℝ≥0) :
    Indep (wienerFiltration ι s)
      (MeasurableSpace.comap (semigroupShiftDriver s : WienerPath ι → WienerPath ι) inferInstance)
      (wienerMeasure ι) := by
  classical
  have hGP := isGaussianProcess_wienerMeasure ι
  let X : ι × Iic s → WienerPath ι → ℝ := fun p w => w p.2.1 p.1
  let Y : ι × ℝ≥0 → WienerPath ι → ℝ := fun p w => w (s + p.2) p.1 - w s p.1
  have hXY : IsGaussianProcess (Sum.elim X Y) (wienerMeasure ι) := by
    refine hGP.of_isGaussianProcess ?_
    rintro (p | p)
    · exact ⟨{(p.1, p.2.1)},
        { toFun z := z ⟨(p.1, p.2.1), by simp⟩
          map_add' := by simp
          map_smul' := by simp }, by simp [X]⟩
    · exact ⟨{(p.1, s + p.2), (p.1, s)},
        { toFun z := z ⟨(p.1, s + p.2), by simp⟩ - z ⟨(p.1, s), by simp⟩
          map_add' z y := by simp; abel
          map_smul' a z := by simp [mul_sub] }, by simp [Y]⟩
  have mX (p : ι × Iic s) : AEMeasurable (X p) (wienerMeasure ι) :=
    (measurable_eval_coord _ _).aemeasurable
  have mY (p : ι × ℝ≥0) : AEMeasurable (Y p) (wienerMeasure ι) :=
    ((measurable_eval_coord (s + p.2) p.1).sub (measurable_eval_coord s p.1)).aemeasurable
  have h2 (r : ℝ≥0) (i : ι) : MemLp (fun w : WienerPath ι => w r i) 2 (wienerMeasure ι) :=
    (hGP.hasGaussianLaw_eval (i, r)).memLp_two
  have hcov (p : ι × Iic s) (q : ι × ℝ≥0) : cov[X p, Y q; wienerMeasure ι] = 0 := by
    have hp : p.2.1 ≤ s := p.2.2
    have ht : s ≤ s + q.2 := le_add_of_nonneg_right (zero_le : 0 ≤ q.2)
    change cov[fun w : WienerPath ι => w p.2.1 p.1, fun w : WienerPath ι =>
      w (s + q.2) q.1 - w s q.1; wienerMeasure ι] = 0
    rw [covariance_fun_sub_right (h2 _ _) (h2 _ _) (h2 _ _)]
    simp only [covariance_eval_wienerMeasure]
    split_ifs
    · rw [min_eq_left (NNReal.coe_le_coe.mpr (hp.trans ht)), min_eq_left (NNReal.coe_le_coe.mpr hp)]
      ring
    · simp
  have hind := (IndepFun_iff_Indep _ _ _).mp (hXY.indepFun_of_covariance_eq_zero mX mY hcov)
  have hX : wienerFiltration ι s ≤
      MeasurableSpace.comap (fun w (p : ι × Iic s) => X p w) MeasurableSpace.pi := by
    have he : wienerFiltration ι s =
        MeasurableSpace.comap (fun w : WienerPath ι => fun t : Iic s => w t.1) inferInstance :=
      Filtration.natural_eq_comap _ _ s
    rw [he]
    have hm : Measurable (fun (f : ι × Iic s → ℝ) (j : Iic s) =>
        (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) :=
      measurable_pi_iff.2 fun j => (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
        (measurable_pi_iff.2 fun i => measurable_pi_apply (i, j))
    have hcoord : (fun w : WienerPath ι => fun j : Iic s => w j.1) =
        (fun (f : ι × Iic s → ℝ) (j : Iic s) =>
          (WithLp.toLp 2 (fun i => f (i, j)) : EuclideanSpace ℝ ι)) ∘
          (fun w (p : ι × Iic s) => X p w) := by
      funext w j
      ext i
      simp [X]
    rw [hcoord, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  have hY : MeasurableSpace.comap (semigroupShiftDriver s : WienerPath ι → WienerPath ι)
      inferInstance ≤
      MeasurableSpace.comap (fun w (p : ι × ℝ≥0) => Y p w) MeasurableSpace.pi := by
    rw [Wiener.measurableSpace_eq_comap_coe, MeasurableSpace.comap_comp]
    have hm : Measurable (fun (f : ι × ℝ≥0 → ℝ) (t : ℝ≥0) =>
        (WithLp.toLp 2 (fun i => f (i, t)) : EuclideanSpace ℝ ι)) :=
      measurable_pi_iff.2 fun t => (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable.comp
        (measurable_pi_iff.2 fun i => measurable_pi_apply (i, t))
    have he : (fun w : WienerPath ι => (w : ℝ≥0 → EuclideanSpace ℝ ι)) ∘
        (semigroupShiftDriver s : WienerPath ι → WienerPath ι) =
        (fun (f : ι × ℝ≥0 → ℝ) (t : ℝ≥0) =>
          (WithLp.toLp 2 (fun i => f (i, t)) : EuclideanSpace ℝ ι)) ∘
          (fun w (p : ι × ℝ≥0) => Y p w) := by
      funext w t
      ext i
      simp [semigroupShiftDriver, Y]
    rw [he, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  exact indep_of_indep_of_le hind hX hY

end Phi44.Proofs.TorusRev.Infra
