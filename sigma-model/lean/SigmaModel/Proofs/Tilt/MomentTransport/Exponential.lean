module

public import SigmaModel.Proofs.Tilt.AxialBound.Proof
public import SigmaModel.Proofs.Cal.TestsLocal.Basic
public import SigmaModel.Defs.Tilt.Profile

/-! Reference exponential moments for the transport of profiles, P2:L5276–5279,L5424. -/

public section

open MeasureTheory ProbabilityTheory SigmaModel.Tilt
open scoped RealInnerProductSpace

namespace SigmaModel.TiltMomentTransport

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules} {E : Reference D true}

private theorem micro_coordinate_axial (i : Fin (s.J+1)) (y : s.LevelSite true i)
    (a : Fin s.n) :
    letI := s.levelNeZero hs true (0 : Fin (s.J+1))
    ∃ (e : Sph s.n) (w : s.LevelSite true (0 : Fin (s.J+1)) → ℝ), (∀ z, 0 ≤ w z) ∧
      ∀ q : Level s true 0,
        (s.β ^ spinNu s.n 1 • Cal.average s hs true 0 i (fun x => (q x : Amb s.n)) y) a =
          ∑ z, w z * inner ℝ (e : Amb s.n) (q z : Amb s.n) := by
  classical
  dsimp only
  let S := descendants s hs true 0 i {y}
  let b : ℝ := s.β ^ spinNu s.n 1 * (S.card : ℝ)⁻¹
  let e : Sph s.n := ⟨EuclideanSpace.single a 1, by
    rw [mem_sphere_zero_iff_norm]
    change ‖PiLp.single (β := fun _ : Fin s.n => ℝ) 2 a 1‖ = 1
    rw [PiLp.norm_single, norm_one]⟩
  let w : s.LevelSite true (0 : Fin (s.J+1)) → ℝ := fun z => if z ∈ S then b else 0
  have hβ : 0 ≤ s.β := zero_le_one.trans (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1)
  have hb : 0 ≤ b := mul_nonneg (Real.rpow_nonneg hβ _) (by positivity)
  refine ⟨e, w, fun z => ?_, fun q => ?_⟩
  · exact ite_nonneg hb le_rfl
  have hinner (z : s.LevelSite true (0 : Fin (s.J+1))) :
      inner ℝ (e : Amb s.n) (q z : Amb s.n) = (q z : Amb s.n) a := by
    simp [e, EuclideanSpace.inner_single_left]
  simp only [hinner, w, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  unfold Cal.average
  change (s.β ^ spinNu s.n 1 • ((S.card : ℝ)⁻¹ • ∑ z ∈ S, (q z : Amb s.n))) a = _
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, b,
    ← Finset.mul_sum, mul_assoc]

/-- Uniform second moments bound the absolute exponential moments of each reference
coordinate. The microscopic weights are the scaled indicators of arithmetic descendants. -/
theorem reference_coordinate_exp (hE : E.Valid r) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (x : s.LevelSite true (Fin.last s.J)) (a : A × Fin s.n)
    {B : ℝ} (hB : (∫ z, ‖z.X hs (levelAt s j hj) (placed s.L j x a.1)‖ ^ 2 ∂E.P) ≤ B) :
    Integrable (fun v => Real.exp |v a|) (E.P.map (runProfile hs j hj A x)) ∧
      (∫ v, Real.exp |v a| ∂E.P.map (runProfile hs j hj A x)) ≤ 2 * Real.exp (B / 2) := by
  classical
  let i := levelAt s j hj
  let y : s.LevelSite true i := placed s.L j x a.1
  let _ := s.levelNeZero hs true (0 : Fin (s.J+1))
  let R := s.sideAt true (0 : Fin (s.J+1))
  let P := torusLaw s.β R R s.n
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_torusLaw (by have := hs.1; omega) _ _ _
  have hRun : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hq : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have hlaw : E.P.map Run.q = P := hE.2.2.2.2.2.1.1
  obtain ⟨e, w, hw, hread⟩ := micro_coordinate_axial (hs := hs) i y a.2
  let Y : Level s true 0 → ℝ := fun q => ∑ z, w z * inner ℝ (e : Amb s.n) (q z : Amb s.n)
  have hY : Measurable Y := by
    unfold Y
    fun_prop
  have hβ : 0 ≤ s.β := zero_le_one.trans (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1)
  have hYnorm (q : Level s true 0) : ‖Y q‖ ≤ s.β ^ spinNu s.n 1 := by
    unfold Y
    rw [← hread q]
    exact (PiLp.norm_apply_le _ a.2).trans (CalTestsLocal.norm_scaledAverage_le hs i y q)
  have hLp : MemLp Y 2 P := MemLp.of_bound hY.aestronglyMeasurable _
    (ae_of_all _ hYnorm)
  have hvar : variance Y P ≤ B := by
    rw [variance_eq_sub hLp]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    change (∫ q, Y q ^ 2 ∂P) ≤ B
    rw [← hlaw, integral_map hq.aemeasurable (hY.pow_const 2).aestronglyMeasurable]
    refine (integral_mono ?_ ?_ ?_).trans hB
    · refine Integrable.of_bound ((hY.comp hq).pow_const 2).aestronglyMeasurable
        ((s.β ^ spinNu s.n 1)^2) (ae_of_all _ fun z => ?_)
      change ‖Y z.q ^ 2‖ ≤ _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hYnorm z.q) _
    · exact Integrable.of_bound
        ((CalTestsLocal.measurable_X (hs := hs) i y).norm.pow_const 2).aestronglyMeasurable
        ((s.β ^ spinNu s.n 1)^2) (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (CalTestsLocal.norm_X_le hs i y z) _)
    · intro z
      change Y z.q ^ 2 ≤ ‖z.X hs i y‖ ^ 2
      have hc : (z.X hs i y) a.2 = Y z.q := hread z.q
      rw [← hc, ← sq_abs ((z.X hs i y) a.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (z.X hs i y) a.2) _
  have hint (t : ℝ) : Integrable (fun q => Real.exp (t * Y q)) P := by
    refine Integrable.of_bound ((hY.const_mul t).exp).aestronglyMeasurable
      (Real.exp (|t| * s.β ^ spinNu s.n 1)) (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hYnorm q)
        (abs_nonneg _))
  have hexp (t : ℝ) (ht : t^2 = 1) :
      (∫ q, Real.exp (t * Y q) ∂P) ≤ Real.exp (B / 2) := by
    have hg := TiltAxialBound.proof s.n R hs.1 (hs.2.2.2.2.2.2.2.2.1 true 0 (Nat.zero_le _))
      s.β hβ e w hw t
    apply (Real.log_le_iff_le_exp (integral_exp_pos (hint t))).mp
    exact hg.trans (by rw [ht, one_mul]; exact div_le_div_of_nonneg_right hvar (by norm_num))
  have hpos := hint 1
  have hneg := hint (-1)
  have habs : Integrable (fun q => Real.exp |Y q|) P := (hpos.add hneg).mono'
    (Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp hY)).aestronglyMeasurable
    (ae_of_all _ fun q => by
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using Real.exp_abs_le (Y q))
  have habs_le : (∫ q, Real.exp |Y q| ∂P) ≤ 2 * Real.exp (B / 2) := by
    refine (integral_mono habs (hpos.add hneg) (fun q => ?_)).trans ?_
    · simpa using Real.exp_abs_le (Y q)
    · change (∫ q, Real.exp (1 * Y q) + Real.exp (-1 * Y q) ∂P) ≤ _
      rw [integral_add hpos hneg, two_mul]
      exact add_le_add (hexp 1 (by norm_num)) (hexp (-1) (by norm_num))
  have hm := measurable_runProfile hs j hj A x
  have hφ : Continuous (fun v : EuclideanSpace ℝ (A × Fin s.n) => Real.exp |v a|) :=
    (PiLp.continuous_apply 2 _ a).abs.rexp
  have heq : (fun z : Run s true => Real.exp |runProfile hs j hj A x z a|) =
      (fun q => Real.exp |Y q|) ∘ Run.q := funext fun z => by
    change Real.exp |(s.β ^ spinNu s.n 1 • Cal.average s hs true 0 i
      (fun x => (z.q x : Amb s.n)) y) a.2| = _
    rw [hread z.q]
    rfl
  have hmeas : Measurable (fun q => Real.exp |Y q|) :=
    Real.continuous_exp.measurable.comp (continuous_abs.measurable.comp hY)
  rw [integrable_map_measure hφ.aestronglyMeasurable hm.aemeasurable,
    integral_map hm.aemeasurable hφ.aestronglyMeasurable]
  change Integrable (fun z => Real.exp |runProfile hs j hj A x z a|) E.P ∧
    (∫ z, Real.exp |runProfile hs j hj A x z a| ∂E.P) ≤ _
  rw [heq, ← integrable_map_measure hmeas.aestronglyMeasurable hq.aemeasurable]
  change Integrable (fun q => Real.exp |Y q|) (E.P.map Run.q) ∧
    (∫ z, Real.exp |Y z.q| ∂E.P) ≤ _
  rw [← integral_map hq.aemeasurable hmeas.aestronglyMeasurable, hlaw]
  exact ⟨habs, habs_le⟩

end SigmaModel.TiltMomentTransport
