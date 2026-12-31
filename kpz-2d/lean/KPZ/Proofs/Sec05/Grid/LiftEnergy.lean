module

public import KPZ.Proofs.Sec05.Grid.Close
public import KPZ.Proofs.Sec05.Grid.Heat
import KPZ.Proofs.Sec05.Grid.Centered
import KPZ.Proofs.Sec05.Grid.LiftGeometry
import KPZ.Proofs.Foundations.Maps.Torus
import KPZ.Proofs.Sec08.Resolvent.Mollifier
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Square-sum bound for the lifted cell masses

For each lift, the preimages of distinct output cells are disjoint.
Pairs in a single preimage are close on the original torus by the
inverse distance bound. The Gaussian majorant makes the resulting
square-sum norms summable over lift indices.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace KPZ

private def grid_lift_vector (l : ℝ≥0∞) (m : Fin 2 → ℤ) : Plane :=
  l.toReal • WithLp.toLp 2 (fun i => (m i : ℝ))

private theorem grid_lift_vector_injective {l : ℝ≥0∞} (hl : 0 < l.toReal) :
    Function.Injective (grid_lift_vector l) := by
  intro m n he
  ext i
  have hh := congrArg (fun x : Plane => x i) he
  change l.toReal * (m i : ℝ) = l.toReal * (n i : ℝ) at hh
  exact_mod_cast mul_left_cancel₀ hl.ne' hh

private theorem grid_lift_energy_of_centered {l : ℝ≥0∞} (hl : 1 ≤ l.toReal)
    {B h : ℝ} (hB : 1 ≤ B) (hB₂ : B ≤ 2) {N : ℕ} [NeZero N]
    (hs : 4 * (l.toReal / N) ≤ h) (A : Measure Plane) [IsProbabilityMeasure A]
    (hA : ∀ᵐ y ∂A, ∀ i : Fin 2, |y i| ≤ l.toReal / 2)
    (w : (Fin 2 → ℤ) → ℝ) (hw : Summable w) (hw₀ : ∀ m, 0 ≤ w m)
    (hwbd : ∀ y : Plane, (∀ i, |y i| ≤ l.toReal / 2) → ∀ m : Fin 2 → ℤ,
      heatKernel B (y + grid_lift_vector l m) / periodize l (heatKernel B) y ≤ w m) :
    ∑ i : Fin 2 → ZMod N, ((liftedMeans l B A).real (gridCell l N i)) ^ 2 ≤
      (∑' m, w m) ^ 2 * (A.prod A).real {p | torusNorm l (p.1 - p.2) ≤ h} := by
  have hl₀ : 0 < l.toReal := zero_lt_one.trans_le hl
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  let : IsProbabilityMeasure (liftedMeans l B A) := grid_liftedMeans_probability hl₀ hB₀ A
  let e : (Fin 2 → ℤ) ≃ lattice l :=
    Equiv.ofInjective (grid_lift_vector l) (grid_lift_vector_injective hl₀)
  let F (m : Fin 2 → ℤ) (y : Plane) := B⁻¹ • (y + grid_lift_vector l m)
  let p (m : Fin 2 → ℤ) (y : Plane) :=
    ENNReal.ofReal (heatKernel B (y + grid_lift_vector l m) / periodize l (heatKernel B) y)
  let μ (m : Fin 2 → ℤ) := (A.withDensity (p m)).map (F m)
  let T := Fin 2 → ZMod N
  let S : Set (Plane × Plane) := {p | torusNorm l (p.1 - p.2) ≤ h}
  let C : Set Plane := {y | ∀ i : Fin 2, |y i| ≤ l.toReal / 2}
  let Q (m : Fin 2 → ℤ) (i : T) := (F m ⁻¹' gridCell l N i) ∩ C
  have hC : MeasurableSet C := by
    have he : C = ⋂ i : Fin 2, {y : Plane | |y i| ≤ l.toReal / 2} := by
      ext y
      simp only [C, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le ((PiLp.continuous_apply 2 _ i).abs.measurable) measurable_const
  have hnull : A Cᶜ = 0 := ae_iff.mp hA
  have hF (m : Fin 2 → ℤ) : Measurable (F m) := by dsimp [F]; fun_prop
  have hQ (m : Fin 2 → ℤ) (i : T) : MeasurableSet (Q m i) :=
    ((hF m) (gridCell_measurable l N i)).inter hC
  have hsum (s : Set Plane) (hs : MeasurableSet s) :
      liftedMeans l B A s = ∑' m, μ m s := by
    rw [liftedMeans, Measure.sum_apply _ hs, ← e.tsum_eq]
    rfl
  have hμ (m : Fin 2 → ℤ) (i : T) :
      μ m (gridCell l N i) ≤ ENNReal.ofReal (w m) * A (Q m i) := by
    dsimp only [μ]
    rw [Measure.map_apply (hF m) (gridCell_measurable l N i),
      withDensity_apply _ ((hF m) (gridCell_measurable l N i))]
    dsimp only [Q]
    rw [measure_inter_conull hnull]
    calc
      _ ≤ ∫⁻ _ in F m ⁻¹' gridCell l N i, ENNReal.ofReal (w m) ∂A := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hA] with y hy
        exact ENNReal.ofReal_le_ofReal (hwbd y hy m)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hfinite (m : Fin 2 → ℤ) (i : T) : μ m (gridCell l N i) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (hμ m i)
  have hreal (m : Fin 2 → ℤ) (i : T) :
      (μ m).real (gridCell l N i) ≤ w m * A.real (Q m i) := by
    have hh := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top A (Q m i))) (hμ m i)
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw₀ m)] using hh
  have hdiag (m : Fin 2 → ℤ) : ∑ i : T, (A.real (Q m i)) ^ 2 ≤ (A.prod A).real S := by
    let P (i : T) := Q m i ×ˢ Q m i
    have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset T) : Set T) P := by
      intro i _ j _ hij
      apply Set.disjoint_left.mpr
      intro u hu hv
      have hi : gridCyclic l N (F m u.1) = i := hu.1.1
      have hj : gridCyclic l N (F m u.1) = j := hv.1.1
      exact hij (hi.symm.trans hj)
    have hsub : (⋃ i ∈ (Finset.univ : Finset T), P i) ⊆ S := by
      intro z hz
      obtain ⟨i, _, hx, hy⟩ := Set.mem_iUnion₂.mp hz
      have he : gridCyclic l N (F m z.1) = gridCyclic l N (F m z.2) :=
        (show gridCyclic l N (F m z.1) = i from hx.1).trans
          (show gridCyclic l N (F m z.2) = i from hy.1).symm
      have he' : gridIndex l N (F m z.1) = gridIndex l N (F m z.2) :=
        gridCyclic_eq_index hl₀ he
      have hh := grid_same_index_dist hl₀ hN he'
      change torusNorm l (F m z.1 - F m z.2) < _ at hh
      have he'' : F m z.1 - F m z.2 = B⁻¹ • (z.1 - z.2) := by
        dsimp [F]
        rw [← smul_sub]; congr 1; abel
      rw [he''] at hh
      have hxC : z.1 ∈ C := hx.2
      have hyC : z.2 ∈ C := hy.2
      have hi (j : Fin 2) : |z.1 j - z.2 j| ≤ l.toReal :=
        (abs_sub _ _).trans (by linarith [hxC j, hyC j])
      have hInv := grid_lift_inverse_dist hB hi
      have hpos : 0 ≤ torusNorm l (B⁻¹ • (z.1 - z.2)) := Metric.infDist_nonneg
      exact hInv.trans ((mul_le_mul hB₂ hh.le hpos (by norm_num)).trans (by linarith))
    calc
      _ = (A.prod A).real (⋃ i ∈ (Finset.univ : Finset T), P i) := by
        rw [measureReal_def, measure_biUnion_finset hd (fun i _ => (hQ m i).prod (hQ m i)),
          ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
        simp only [P, Measure.prod_prod, ENNReal.toReal_mul, measureReal_def, pow_two]
      _ ≤ _ := measureReal_mono hsub (measure_ne_top _ _)
  let v (m : Fin 2 → ℤ) : EuclideanSpace ℝ T :=
    WithLp.toLp 2 fun i => (μ m).real (gridCell l N i)
  let s := Real.sqrt ((A.prod A).real S)
  have hv (m : Fin 2 → ℤ) : ‖v m‖ ≤ w m * s := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (hw₀ m) (Real.sqrt_nonneg _))).mp
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt measureReal_nonneg]
    calc
      _ ≤ ∑ i : T, (w m * A.real (Q m i)) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ measureReal_nonneg (hreal m i) 2
      _ = (w m) ^ 2 * ∑ i : T, (A.real (Q m i)) ^ 2 := by
        simp only [mul_pow, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdiag m) (sq_nonneg _)
  have hrs := Summable.of_nonneg_of_le (fun m => norm_nonneg (v m)) hv (hw.mul_right s)
  have hnorm := (norm_tsum_le_tsum_norm hrs).trans (hrs.tsum_le_tsum hv (hw.mul_right s))
  rw [tsum_mul_right] at hnorm
  have hvec : (∑' m, v m) =
      (WithLp.toLp 2 fun i : T => (liftedMeans l B A).real (gridCell l N i)) := by
    ext i
    change (EuclideanSpace.proj i) (∑' m, v m) = _
    rw [ContinuousLinearMap.map_tsum _ hrs.of_norm]
    change (∑' m, (μ m).real (gridCell l N i)) = (liftedMeans l B A).real (gridCell l N i)
    rw [measureReal_def, hsum _ (gridCell_measurable l N i), ENNReal.tsum_toReal_eq
      (fun m => hfinite m i)]
    rfl
  rw [hvec] at hnorm
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt measureReal_nonneg] at hsq
  exact hsq

/-- The sum of squares of lifted cell masses is bounded by the original pair density. -/
public theorem grid_lift_energy (η : Mollifier) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 1 ≤ l → l < ⊤ → ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      ∀ {N : ℕ} [NeZero N], 4 * (l.toReal / N) ≤ h →
      ∀ (A : Measure Plane), IsProbabilityMeasure A → ∀ {B : ℝ}, 1 ≤ B → B ≤ 2 →
        ∑ i : Fin 2 → ZMod N, ((liftedMeans l B A).real (gridCell l N i)) ^ 2 ≤
          C * h ^ 2 * pairDensity η l h A := by
  obtain ⟨w, hw, hw₀, hwbd⟩ := grid_lift_weight_majorant
  obtain ⟨C, hC, hclose⟩ := grid_close_pairs η
  refine ⟨(∑' m, w m) ^ 2 * C, mul_nonneg (sq_nonneg _) hC.le, ?_⟩
  intro l hl hlt h hh hh₁ N hN hs A hA B hB hB₂
  have hL : 1 ≤ l.toReal := by exact_mod_cast ENNReal.toReal_mono hlt.ne hl
  have hL₀ : 0 < l.toReal := zero_lt_one.trans_le hL
  let D := A.map (torusRep l)
  have hmap := Maps.measurable_torusRep l
  let hD : IsProbabilityMeasure D := ⟨by
    dsimp only [D]
    rw [Measure.map_apply hmap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hcenter : ∀ᵐ y ∂D, ∀ i : Fin 2, |y i| ≤ l.toReal / 2 := by
    have hm : MeasurableSet {y : Plane | ∀ i : Fin 2, |y i| ≤ l.toReal / 2} := by
      convert MeasurableSet.iInter (fun i : Fin 2 =>
        measurableSet_le ((PiLp.continuous_apply 2 _ i).abs.measurable)
          (measurable_const (a := l.toReal / 2))) using 1
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact (ae_map_iff hmap.aemeasurable hm).mpr
      (ae_of_all _ fun y => grid_torusRep_abs hL₀ y)
  have hE := grid_lift_energy_of_centered hL hB hB₂ hs D hcenter w hw hw₀
    (fun y hy m => hwbd l B y m hL hB hB₂ hy)
  rw [grid_liftedMeans_centered] at hE
  have hρ : 0 ≤ pairDensity η l h D := by
    unfold pairDensity
    exact integral_nonneg fun _ => integral_nonneg fun _ =>
      tsum_nonneg fun _ => resolvent_rescale_autocorr_nonneg η _
  have hRHS : 0 ≤ C * h ^ 2 * pairDensity η l h D :=
    mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hρ
  have hc := hclose l hl hlt h hh hh₁ D D (inferInstance : IsFiniteMeasure D) inferInstance
  rw [← sq, Real.sqrt_sq hρ] at hc
  have hc' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  rw [ENNReal.toReal_ofReal hRHS] at hc'
  have heq := grid_pairDensity_centered η (zero_lt_one.trans_le hl) hh A
  change pairDensity η l h D = _ at heq
  have hb := hE.trans (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))
  rw [heq] at hb
  simpa only [mul_assoc] using hb

end KPZ
