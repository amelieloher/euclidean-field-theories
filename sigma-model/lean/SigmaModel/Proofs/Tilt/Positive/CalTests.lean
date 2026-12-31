module

public import SigmaModel.Defs.Tilt.Rectangles
public import SigmaModel.Proofs.Cal.TestsLocal.Identity
public import SigmaModel.Proofs.Tilt.RectangleMoments.Laws
public import SigmaModel.Proofs.Bg.Laws.Tower.Rotation
public import SigmaModel.Proofs.Entropy.Cumulant.PartitionAlgebra
public import SigmaModel.Proofs.Entropy.KL.BoundedTests

/-!
# The bounded linear tests of the Cal experiment (P2:L5303, P2:L5355, P2:L5375)
-/

public section

open Finset MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt

namespace SigmaModel.TiltPositive

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Rules}
  {E : Reference D true}

theorem depth_levelAt (j : ℕ) (hj : j ≤ s.J) : depth (levelAt s j hj) = j := by
  unfold depth levelAt
  simp only
  omega

theorem levelAt_le {j k : ℕ} (hjk : j ≤ k) (hj : j ≤ s.J) (hk : k ≤ s.J) :
    levelAt s k hk ≤ levelAt s j hj := by
  change s.J-k ≤ s.J-j
  omega

theorem output_measurable (hE : E.Valid r) (i : Fin (s.J+1)) :
    Measurable (Cal.output (K := s.mesh) E.samplers : VArray s true i → Level s true i) := by
  obtain ⟨cK, -, hS⟩ := hE.2.2.1
  exact CalRestrictedCoupling.measurable_samplerOutput hs.2.2.2.1 hS

theorem abs_test_bound {Ω : Type*} {R R' n j L : ℕ} (A : Finset (Site 0 0))
    (X : Ω → Site R' R' → Amb n) (u : A × Fin n → ℝ)
    {B : ℝ} (hB : ∀ z y, ‖X z y‖ ≤ B) (x : Site R R) (z : Ω) :
    |test L j A X u x z| ≤ (∑ a, |u a|) * B := by
  unfold test
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (PiLp.norm_apply_le (X z (placed L j x a.1)) a.2).trans (hB z _)

theorem abs_runTest_bound (j : ℕ) (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (u : A × Fin s.n → ℝ) (x : s.LevelSite true (Fin.last s.J)) (z : Run s true) :
    |runTest hs j hj A u x z| ≤ (∑ a, |u a|) * s.β ^ spinNu s.n 1 :=
  abs_test_bound A _ u (fun z y => CalTestsLocal.norm_X_le hs (levelAt s j hj) y z) x z

@[expose] noncomputable def outputTest (E : Reference D true) (i : Fin (s.J+1)) (j : ℕ)
    (hj : j ≤ s.J) (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) (V : Level s true i) : ℝ :=
  test s.L j A (E.Y i (levelAt s j hj)) u x V

theorem vertexTest_eq (i : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (u : A × Fin s.n → ℝ) (x : s.LevelSite true (Fin.last s.J)) (w : VArray s true i) :
    vertexTest E i j hj A u x w = outputTest E i j hj A u x (Cal.output E.samplers w) :=
  rfl

theorem measurable_outputTest (hE : E.Valid r) (i : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ) (x : s.LevelSite true (Fin.last s.J)) :
    Measurable (outputTest E i j hj A u x) := by
  unfold outputTest test
  refine measurable_sum _ fun a _ => Measurable.const_mul ?_ _
  exact (PiLp.continuous_apply 2 _ a.2).measurable.comp
    (CalTestsLocal.stronglyMeasurable_Y hE.2.2.2.1 i (levelAt s j hj) _).measurable

theorem abs_outputTest_bound (hE : E.Valid r) (i : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) (V : Level s true i) :
    |outputTest E i j hj A u x V| ≤ (∑ a, |u a|) * s.β ^ spinNu s.n 1 :=
  abs_test_bound A _ u (fun v y =>
    CalTestsLocal.norm_Y_le hE.2.2.2.1 i (levelAt s j hj) y v) x V

theorem runTest_integral_neg (hE : E.Valid r) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (-(runTest hs j hj A u x z)) ∂E.P) =
      ∫ z, f (runTest hs j hj A u x z) ∂E.P := by
  let : NeZero (s.sideAt true 0) := s.levelNeZero hs true (0 : Fin (s.J+1))
  let X := fun q : Level s true 0 => fun y =>
    s.β ^ spinNu s.n 1 • Cal.average s hs true 0 (levelAt s j hj) (fun z => (q z : Amb s.n)) y
  let F := test s.L j A X u x
  have hF : Measurable F := by
    unfold F test
    refine measurable_sum _ fun a _ => Measurable.const_mul ?_ _
    exact (PiLp.continuous_apply 2 _ a.2).measurable.comp
      (CalTestsLocal.measurable_scaledAverage (hs := hs) (ref := true) (levelAt s j hj) _)
  have hq : Measurable (Run.q (s := s) (ref := true)) := measurable_fst.fst
  have hlaw := hE.2.2.2.2.2.1.1
  let g := LinearIsometryEquiv.neg ℝ (E := Amb s.n)
  have hrotC : Continuous (rotConfig g : Level s true 0 → Level s true 0) :=
    continuous_pi fun y => Continuous.subtype_mk
      (g.continuous.comp (continuous_subtype_val.comp (continuous_apply y))) _
  have hrot := hrotC.measurable
  have := hE.2.2.2.1.1
  obtain ⟨z, -⟩ := nonempty_of_measure_ne_zero (μ := E.P) (s := Set.univ) (by simp)
  let e := z.q (0 : s.LevelSite true 0)
  have hmap := (Bg.CondLawRotation.proof s.n (s.sideAt true 0) (s.sideAt true 0) s.β
    ∅ (fun _ => e) g).2.2
  have hneg (q : Level s true 0) : F (rotConfig g q) = -F q := by
    have hX : X (rotConfig g q) = fun y => -X q y := by
      funext y
      simp [X, g, Cal.average, rotConfig, rotSpin, Finset.sum_neg_distrib, smul_neg]
    simp only [F, test, profile, hX]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    change u a * (-((X q (placed s.L j x a.1)) a.2)) = _
    ring
  change (∫ z, f (-F z.q) ∂E.P) = ∫ z, f (F z.q) ∂E.P
  rw [← integral_map (f := fun q => f (-F q)) hq.aemeasurable
      (hf.comp hF.neg).aestronglyMeasurable,
    ← integral_map (f := fun q => f (F q)) hq.aemeasurable
      (hf.comp hF).aestronglyMeasurable, hlaw]
  conv_rhs => rw [← hmap]
  refine (integral_congr_ae (g := fun q : Level s true 0 => f (F (rotConfig g q)))
    (ae_of_all _ (fun q => congrArg f (hneg q).symm))).trans ?_
  exact (integral_map (f := fun q : Level s true 0 => f (F q)) hrot.aemeasurable
    (hf.comp hF).aestronglyMeasurable).symm

theorem jointCumulant_one_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    Bg.jointCumulant μ (fun _ : Fin 1 => f) = ∫ x, f x ∂μ := by
  rw [EntropyCumulant.cumulant_moments, univ_unique, Bg.Cumulants.subsetCumulant_singleton]
  simp

theorem setIntegral_outputTest (hE : E.Valid r) (i : Fin (s.J+1)) (j : ℕ) (hj : j ≤ s.J)
    (hij : i ≤ levelAt s j hj) (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ)
    (x : s.LevelSite true (Fin.last s.J)) (B : Set (Level s true i)) (hB : MeasurableSet B) :
    (∫ z in (Run.M E.samplers i) ⁻¹' B, outputTest E i j hj A u x (z.M E.samplers i) ∂E.P) =
      ∫ z in (Run.M E.samplers i) ⁻¹' B, runTest hs j hj A u x z ∂E.P := by
  classical
  let S := (Run.M E.samplers i) ⁻¹' B
  let Y : (A × Fin s.n) → Run s true → Amb s.n := fun a z =>
    E.Y i (levelAt s j hj) (z.M E.samplers i) (placed s.L j x a.1)
  let X : (A × Fin s.n) → Run s true → Amb s.n := fun a z =>
    z.X hs (levelAt s j hj) (placed s.L j x a.1)
  have h (a : A × Fin s.n) := CalTestsPosteriorIdentity.proof s hs D r E hE i (levelAt s j hj) hij
    (placed s.L j x a.1)
  have hY (a : A × Fin s.n) : Integrable (Y a) E.P := (h a).2.1
  have hX (a : A × Fin s.n) : Integrable (X a) E.P := (h a).2.2.1
  let L (a : A × Fin s.n) : Amb s.n →L[ℝ] ℝ :=
    u a • PiLp.proj 2 (fun _ : Fin s.n => ℝ) a.2
  have he (a : A × Fin s.n) :
      (∫ z in S, L a (Y a z) ∂E.P) = ∫ z in S, L a (X a z) ∂E.P := by
    rw [ContinuousLinearMap.integral_comp_comm _ (hY a).integrableOn,
      ContinuousLinearMap.integral_comp_comm _ (hX a).integrableOn]
    exact congrArg (L a) ((h a).2.2.2 B hB).symm
  change (∫ z in S, ∑ a, L a (Y a z) ∂E.P) = ∫ z in S, ∑ a, L a (X a z) ∂E.P
  rw [integral_finsetSum _ (fun a _ => (L a).integrable_comp (hY a).integrableOn),
    integral_finsetSum _ (fun a _ => (L a).integrable_comp (hX a).integrableOn)]
  exact sum_congr rfl fun a _ => he a

theorem runTest_mean_zero (hE : E.Valid r) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ) (x : s.LevelSite true (Fin.last s.J)) :
    (∫ z, runTest hs j hj A u x z ∂E.P) = 0 := by
  have h := runTest_integral_neg hE j hj A u x (f := id) measurable_id
  change (∫ z, -runTest hs j hj A u x z ∂E.P) = _ at h
  simp only [integral_neg, id_eq] at h
  linarith

theorem abs_runTest_moment_le (hE : E.Valid r) (j : ℕ) (hj : j ≤ s.J)
    (A : Finset (Site 0 0)) (u : A × Fin s.n → ℝ) (x : s.LevelSite true (Fin.last s.J))
    (q : ℕ) {C : ℝ}
    (hC : Real.log (∫ z, Real.exp (runTest hs j hj A u x z) ∂E.P) ≤ C) :
    (∫ z, |runTest hs j hj A u x z| ^ q ∂E.P) ≤ 2 * q.factorial * Real.exp C := by
  have := hE.2.2.2.1.1
  let Z := runTest hs j hj A u x
  have hZ : Measurable Z := measurable_runTest hs j hj A u x
  have hB := abs_runTest_bound (hs := hs) j hj A u x
  let B := (∑ a, |u a|) * s.β ^ spinNu s.n 1
  have hpos : 0 < ∫ z, Real.exp (Z z) ∂E.P := by
    have hi := EntropyKL.integrable_exp_bounded E.P hZ fun z => (le_abs_self _).trans (hB z)
    apply (integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos (Z z)).le) hi).2
    have he : Function.support (fun z => Real.exp (Z z)) = Set.univ := by
      ext z
      simp [Function.mem_support, Real.exp_ne_zero]
    simp [he]
  have hE₀ := (Real.log_le_iff_le_exp hpos).1 hC
  have hpow (z : Run s true) :
      |Z z| ^ q ≤ q.factorial * (Real.exp (Z z) + Real.exp (-Z z)) := by
    have hp := (div_le_iff₀ (by positivity : (0 : ℝ) < q.factorial)).1
      (Real.pow_div_factorial_le_exp (|Z z|) (abs_nonneg (Z z)) q)
    rw [mul_comm] at hp
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hz : 0 ≤ Z z
    · rw [abs_of_nonneg hz]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hz)]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hi := EntropyKL.integrable_exp_bounded E.P hZ fun z => (le_abs_self _).trans (hB z)
  have hn := EntropyKL.integrable_exp_bounded E.P hZ.neg (M := B)
    fun z => (neg_le_abs _).trans (hB z)
  have hm := EntropyKL.integrable_bounded E.P ((continuous_abs.measurable.comp hZ).pow_const q)
    (M := B^q) (fun z => by
      change |(|Z z| ^ q)| ≤ B ^ q
      rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB z) _)
  refine (integral_mono hm ((hi.add hn).const_mul _) hpow).trans ?_
  simp only [integral_const_mul, Pi.add_apply, Pi.neg_apply]
  have hsum := integral_add hi hn
  simp only [Pi.neg_apply] at hsum
  rw [hsum]
  have hneg : (∫ z, Real.exp (-Z z) ∂E.P) = ∫ z, Real.exp (Z z) ∂E.P :=
    runTest_integral_neg hE j hj A u x Real.measurable_exp
  rw [hneg]
  nlinarith [mul_le_mul_of_nonneg_left hE₀ (show 0 ≤ (q.factorial : ℝ) by positivity)]

end SigmaModel.TiltPositive
