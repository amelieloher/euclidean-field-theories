module

public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.ScalarLong.Norms
public import SigmaModel.Statements.Cal.Posterior
public import SigmaModel.Statements.Cal.Auxiliary
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The fluctuation of the long arithmetic error
For `CalScalarLong`, P2:L5048–5062. An averaged spin minus its conditional mean at the level
`m` has small covariance there, so its convex combinations are small in Lp. The coordinates of
an averaged spin are the local tests of the posterior bounds P2:L4657–4666.
-/

public section

namespace SigmaModel.CalScalarLong

open MeasureTheory hiding average
open ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal
open scoped ENNReal NNReal RealInnerProductSpace

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
  {z : Fin s.J → ℝ}

/-- A coordinate of an averaged spin is a test of the descendants of one site. -/
theorem local_coord (k m : Fin (s.J+1)) (x : s.LevelSite true m) (c : Fin s.n) :
    LocalTest hs true m {x} (some k)
      (fun q : Level s true k => average s hs true k m (fun y => (q y : Amb s.n)) x c) := by
  have _ := s.levelNeZero hs true k
  refine ⟨measurable_coord (measurable_average_spin k m x) c, fun q q' h => ?_⟩
  have he : average s hs true k m (fun y => (q y : Amb s.n)) x =
      average s hs true k m (fun y => (q' y : Amb s.n)) x := by
    unfold Cal.average
    dsimp only
    refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
    exact congrArg Subtype.val (h hy)
  exact congrArg (fun v : Amb s.n => v c) he

theorem fourth_coord {E : Reference D true} (hE : E.Valid r) (k m : Fin (s.J+1))
    (x : s.LevelSite true m) (c : Fin s.n) :
    FourthBound r E false m (some k)
      (fun q : Level s true k => average s hs true k m (fun y => (q y : Amb s.n)) x c) := by
  intro V _
  have _ := isMarkov_givenV hE m
  have hmeas : Measurable (fun v : Run s true =>
      average s hs true k m (fun y => (v.v k y : Amb s.n)) x c) :=
    measurable_coord ((measurable_average_spin k m x).comp (measurable_level k)) c
  have hb : ∀ v : Run s true,
      ‖average s hs true k m (fun y => (v.v k y : Amb s.n)) x c‖ ≤ 1 := fun v => by
    rw [Real.norm_eq_abs]
    exact (abs_coord_le _ c).trans (norm_average_spin k m (v.v k) x)
  change MemLp (fun v : Run s true => average s hs true k m (fun y => (v.v k y : Amb s.n)) x c)
      4 (E.givenV m V) ∧ euclidLp (E.givenV m V) 4 (fun v : Run s true =>
        average s hs true k m (fun y => (v.v k y : Amb s.n)) x c) ≤ 1
  exact ⟨MemLp.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ hb),
    euclidLp_le_of_bound 4 hmeas.aestronglyMeasurable zero_le_one hb⟩

/-- The averaged spin of the level `k`, seen at the level `m`. -/
noncomputable abbrev avgV (hs : s.Valid) (k m : Fin (s.J+1)) (x : s.LevelSite true m)
    (v : Run s true) : Amb s.n :=
  average s hs true k m (fun y => (v.v k y : Amb s.n)) x

theorem measurable_avgV (k m : Fin (s.J+1)) (x : s.LevelSite true m) :
    Measurable (avgV hs k m x) :=
  (measurable_average_spin k m x).comp (measurable_level k)

theorem integrable_avgV (k m : Fin (s.J+1)) (x : s.LevelSite true m)
    (μ : Measure (Run s true)) [IsFiniteMeasure μ] : Integrable (avgV hs k m x) μ :=
  Integrable.of_bound (measurable_avgV k m x).aestronglyMeasurable 1
    (ae_of_all _ fun v => norm_average_spin k m (v.v k) x)

/-- The test is the difference of the two conditional means. -/
theorem testF_eq {E : Reference D true} (hE : E.Valid r) (i : Fin s.J) (m : Fin (s.J+1))
    (x : s.LevelSite true m) (V : Level s true m) :
    testF E z i m x V = (∫ v, avgV hs i.castSucc m x v ∂E.givenV m V) -
      z i • ∫ v, avgV hs i.succ m x v ∂E.givenV m V := by
  have _ := isMarkov_givenV hE m
  rw [← integral_smul]
  exact integral_sub (integrable_avgV (hs := hs) i.castSucc m x (E.givenV m V))
    ((integrable_avgV (hs := hs) i.succ m x (E.givenV m V)).smul (z i))

/-- Two starting fields give close tests when the coordinate means are close. -/
theorem testF_agree {E : Reference D true} (hE : E.Valid r) (i : Fin s.J) (hz : |z i| ≤ 3/2)
    (m : Fin (s.J+1)) (x : s.LevelSite true m) (V V' : Level s true m) {ε : ℝ}
    (h : ∀ k : Fin (s.J+1), k = i.castSucc ∨ k = i.succ → ∀ c : Fin s.n,
      |(∫ v, avgV hs k m x v c ∂E.givenV m V) - ∫ v, avgV hs k m x v c ∂E.givenV m V'| ≤ ε) :
    ‖testF E z i m x V - testF E z i m x V'‖ ≤ 5/2 * (s.n * ε) := by
  have _ := isMarkov_givenV hE m
  have hd : ∀ k : Fin (s.J+1), k = i.castSucc ∨ k = i.succ →
      ‖(∫ v, avgV hs k m x v ∂E.givenV m V) - ∫ v, avgV hs k m x v ∂E.givenV m V'‖ ≤
        s.n * ε := fun k hk => by
    refine norm_le_of_coord _ fun c => ?_
    rw [PiLp.sub_apply, ← integral_coord (integrable_avgV k m x _),
      ← integral_coord (integrable_avgV k m x _)]
    exact h k hk c
  rw [testF_eq hE, testF_eq hE, sub_sub_sub_comm, ← smul_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hd _ (Or.inl rfl)
  have h2 := mul_le_mul hz (hd _ (Or.inr rfl)) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)
  linarith

/-- The averaged spin minus its conditional mean at the level `m`. -/
@[expose] noncomputable def fluctZ (E : Reference D true) (k m : Fin (s.J+1)) (v : Run s true)
    (x : s.LevelSite true m) : Amb s.n :=
  avgV hs k m x v - ∫ w, avgV hs k m x w ∂E.givenV m (v.v m)

theorem measurable_fluctZ (E : Reference D true) (k m : Fin (s.J+1))
    (x : s.LevelSite true m) : Measurable (fun v => fluctZ E k m v x) := by
  have h : Measurable (fun V : Level s true m => ∫ w, avgV hs k m x w ∂E.givenV m V) :=
    (StronglyMeasurable.integral_kernel (κ := E.givenV m)
      (measurable_avgV k m x).stronglyMeasurable).measurable
  exact (measurable_avgV k m x).sub (h.comp (measurable_level m))

theorem norm_fluctZ {E : Reference D true} (hE : E.Valid r) (k m : Fin (s.J+1))
    (v : Run s true) (x : s.LevelSite true m) : ‖fluctZ E k m v x‖ ≤ 2 := by
  have _ := isMarkov_givenV hE m
  have h := norm_integral_le_of_norm_le_const (μ := E.givenV m (v.v m)) (C := 1)
    (f := avgV hs k m x) (ae_of_all _ fun w => norm_average_spin k m (w.v k) x)
  rw [probReal_univ, mul_one] at h
  unfold fluctZ
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖avgV hs k m x v‖ ≤ 1 := norm_average_spin k m (v.v k) x
  linarith

/-- A covariance bound at every supported field passes to any supported start. -/
theorem inner_fluct_bound {E : Reference D true} (hE : E.Valid r) (k m : Fin (s.J+1))
    (x y : s.LevelSite true m) {ε : ℝ}
    (h : ∀ V ∈ levelSupport D r.t true m, ∀ c : Fin s.n,
      |(∫ v, avgV hs k m x v c * avgV hs k m y v c ∂E.givenV m V) -
        (∫ v, avgV hs k m x v c ∂E.givenV m V) *
          ∫ v, avgV hs k m y v c ∂E.givenV m V| ≤ ε)
    (ν : Measure (Level s true m)) (hν : Supported ν (levelSupport D r.t true m)) :
    |∫ v, inner ℝ (fluctZ E k m v x) (fluctZ E k m v y) ∂E.restart m ν| ≤ s.n * ε := by
  have _ := isMarkov_givenV hE m
  have _ := hν.1
  have hint : Integrable (fun v => inner ℝ (fluctZ E k m v x) (fluctZ E k m v y))
      (E.givenV m ∘ₘ ν) :=
    Integrable.of_bound (Measurable.inner (𝕜 := ℝ) (measurable_fluctZ E k m x)
      (measurable_fluctZ E k m y)).aestronglyMeasurable (2 * 2)
      (ae_of_all _ fun v => (norm_inner_le_norm _ _).trans
        (mul_le_mul (norm_fluctZ hE k m v x) (norm_fluctZ hE k m v y) (norm_nonneg _)
          zero_le_two))
  unfold Reference.restart
  rw [integral_comp_measure _ _ hint, ← Real.norm_eq_abs]
  have hae : ∀ᵐ V ∂ν, V ∈ levelSupport D r.t true m := hν.2
  refine (norm_integral_le_of_norm_le_const (C := s.n * ε) (hae.mono fun V hV => ?_)).trans
    (by rw [probReal_univ, mul_one])
  have he : ∀ᵐ v ∂E.givenV m V, inner ℝ (fluctZ E k m v x) (fluctZ E k m v y) =
      inner ℝ (avgV hs k m x v - ∫ w, avgV hs k m x w ∂E.givenV m V)
        (avgV hs k m y v - ∫ w, avgV hs k m y w ∂E.givenV m V) :=
    (given_level hE m hV).mono fun v hv => by
      unfold fluctZ
      rw [hv]
  rw [Real.norm_eq_abs, integral_congr_ae he]
  exact abs_integral_inner_centered_le (measurable_avgV k m x) (measurable_avgV k m y)
    (fun v => norm_average_spin k m (v.v k) x) (fun v => norm_average_spin k m (v.v k) y)
    (h V hV)

/-- Weighted averaging of the fluctuations, P2:L5048–5058. -/
theorem fluct_weighted (avg : CalWeightedAverage.Stmt.{0}) {c : ℝ} (hc : 0 < c) :
    ∃ CW : ℝ, 0 < CW ∧ ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs) (r : Cal.Rules)
      (E : Reference D true), E.Valid r → ∀ (k m : Fin (s.J+1)), 3 ≤ s.sideAt true m →
      ∀ B : ℝ, 0 ≤ B →
      (∀ x y : s.LevelSite true m, ∀ V ∈ levelSupport D r.t true m, ∀ c' : Fin s.n,
        |(∫ v, avgV hs k m x v c' * avgV hs k m y v c' ∂E.givenV m V) -
          (∫ v, avgV hs k m x v c' ∂E.givenV m V) *
            ∫ v, avgV hs k m y v c' ∂E.givenV m V| ≤ B * Real.exp (-c * siteDist x y)) →
      ∀ ν : Measure (Level s true m), Supported ν (levelSupport D r.t true m) →
      ∀ p : ℝ≥0, 2 ≤ p →
      letI := s.levelNeZero hs true m
      ∀ π : s.LevelSite true m → ℝ, (∀ x, 0 ≤ π x) → (∑ x, π x) = 1 →
      MemLp (fun v => ∑ x, π x • fluctZ E k m v x) p (E.restart m ν) ∧
      euclidLp (E.restart m ν) p (fun v => ∑ x, π x • fluctZ E k m v x) ≤
        (Real.sqrt (CW * (s.n * B) * ∑ x, π x^2))^((1:ℝ)/((p:ℝ)-1)) *
          2^(1-(1:ℝ)/((p:ℝ)-1)) := by
  obtain ⟨CW, hCW, h⟩ := avg c hc
  refine ⟨CW, hCW, ?_⟩
  intro s hs D r E hE k m hR B hB hcov ν hν p hp
  have _ := s.levelNeZero hs true m
  intro π hπ hsum
  have _ := isMarkov_givenV hE m
  have _ := hν.1
  have _ : IsProbabilityMeasure (E.restart m ν) := by
    unfold Reference.restart
    infer_instance
  refine h (s.sideAt true m) hR s.n (Run s true) (E.restart m ν) p hp (s.n * B) 2
    (mul_nonneg (Nat.cast_nonneg _) hB) zero_le_two (fun v x => fluctZ E k m v x)
    (fun x => ?_) (fun x y => ?_) π hπ hsum
  · refine ⟨MemLp.of_bound (measurable_fluctZ E k m x).aestronglyMeasurable 2
      (ae_of_all _ fun v => norm_fluctZ hE k m v x), ?_⟩
    exact euclidLp_le_of_bound (2*p) (measurable_fluctZ E k m x).aestronglyMeasurable
      zero_le_two fun v => norm_fluctZ hE k m v x
  · refine (inner_fluct_bound hE k m x y (hcov x y) ν hν).trans_eq ?_
    rw [mul_assoc]

end SigmaModel.CalScalarLong
