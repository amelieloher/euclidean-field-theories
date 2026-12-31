module

public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Statements.Tilt.Moments
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# p.tilt.moments, assembly (P2:L5288–5293, L5418–5425)
`TiltMoments` follows from `TiltDegreeDescent` by induction on the degree; degree zero is
trivial, and a polynomial is the sum of its homogeneous components.
-/

@[expose] public section

open MeasureTheory SigmaModel.Tilt SigmaModel.Compact SigmaModel.Stiff InformationTheory
open scoped ENNReal

namespace SigmaModel.Tilt.MomentsAsm

variable {s : Schedule} {hs : s.Valid}

theorem runEval_bounded (j : ℕ) (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (x : s.LevelSite true (Fin.last s.J)) (p : MvPolynomial (A × Fin s.n) ℝ) :
    ∃ C : ℝ, ∀ z : Cal.Run s true, ‖MvPolynomial.eval (runProfile hs j hj A x z) p‖ ≤ C := by
  have hc : Continuous fun z : Cal.Run s true =>
      MvPolynomial.eval (runProfile hs j hj A x z) p := by
    have h1 : ∀ a, Continuous fun z : Cal.Run s true => runProfile hs j hj A x z a := by
      intro a
      unfold runProfile profile Cal.Run.X Cal.average Cal.Run.q
      fun_prop
    have h2 : Continuous fun z : Cal.Run s true => fun a => runProfile hs j hj A x z a :=
      continuous_pi h1
    exact (MvPolynomial.continuous_eval p).comp h2
  obtain ⟨C, hC⟩ := (isCompact_range hc.norm).bddAbove
  exact ⟨C, fun z => hC ⟨z, rfl⟩⟩

theorem runEval_integrable (j : ℕ) (hj : j ≤ s.J) (A : Finset (Site 0 0))
    (x : s.LevelSite true (Fin.last s.J)) (p : MvPolynomial (A × Fin s.n) ℝ)
    (μ : Measure (Cal.Run s true)) [IsFiniteMeasure μ] :
    Integrable (fun z => MvPolynomial.eval (runProfile hs j hj A x z) p) μ := by
  obtain ⟨C, hC⟩ := runEval_bounded (hs := hs) j hj A x p
  refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall hC)
  have this : Measurable fun z : Cal.Run s true => fun a => runProfile hs j hj A x z a := by
    refine Measurable.of_eval fun a => ?_
    unfold runProfile profile Cal.Run.X Cal.average Cal.Run.q
    fun_prop
  exact ((MvPolynomial.continuous_eval p).measurable.comp this).aestronglyMeasurable

/-- Finitely many uniform assertions have common thresholds. -/
theorem uniformTilts_finset {r : Cal.Rules} {H : ℝ} {j : ℕ} {I : Type*} (S : Finset I)
    (P : I → ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      Cal.Reference D true → j ≤ s.J → Measure (Cal.Run s true) →
      s.LevelSite true (Fin.last s.J) → ℕ → Prop)
    (h : ∀ a ∈ S, UniformTilts r H j (P a)) :
    UniformTilts r H j (fun s hs D E hj T o k => ∀ a ∈ S, P a s hs D E hj T o k) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, H, 1, one_pos, le_rfl, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h₁, β₁, ε₁, hh₁, hβ₁, hε₁, H₁⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨h₂, β₂, ε₂, hh₂, hβ₂, hε₂, H₂⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    refine ⟨max h₁ h₂, max β₁ β₂, min ε₁ ε₂, lt_max_of_lt_left hh₁,
      hβ₁.trans (le_max_left _ _), lt_min hε₁ hε₂, ?_⟩
    intro s hs D hsH hβ hj E hE hO o k hk hw T hT hKL b hb
    have k1 : klDiv T E.P ≤ ENNReal.ofReal (ε₁ * (k : ℝ)^2) := hKL.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    have k2 : klDiv T E.P ≤ ENNReal.ofReal (ε₂ * (k : ℝ)^2) := hKL.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)))
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact H₁ s hs D hsH ((le_max_left _ _).trans hβ) hj E hE hO o k
        ((le_max_left _ _).trans hk) hw T k1
    · exact H₂ s hs D hsH ((le_max_right _ _).trans hβ) hj E hE hO o k
        ((le_max_right _ _).trans hk) hw T k2 b hb

theorem uniformTilts_mono {r : Cal.Rules} {H : ℝ} {j : ℕ}
    {P Q : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs),
      Cal.Reference D true → j ≤ s.J → Measure (Cal.Run s true) →
      s.LevelSite true (Fin.last s.J) → ℕ → Prop}
    (h : UniformTilts r H j P)
    (hPQ : ∀ s hs D (E : Cal.Reference D true) hj T o k, E.Valid r → IsProbabilityMeasure T →
      P s hs D E hj T o k → Q s hs D E hj T o k) : UniformTilts r H j Q := by
  obtain ⟨h₁, β₁, ε₁, hh₁, hβ₁, hε₁, H₁⟩ := h
  exact ⟨h₁, β₁, ε₁, hh₁, hβ₁, hε₁, fun s hs D hsH hβ hj E hE hO o k hk hw T hT hKL =>
    hPQ s hs D E hj T o k hE hT (H₁ s hs D hsH hβ hj E hE hO o k hk hw T hKL)⟩

theorem prob_of_valid {D : Chain s hs} {E : Cal.Reference D true} {r : Cal.Rules}
    (hE : E.Valid r) (T : Measure (Cal.Run s true)) [IsProbabilityMeasure T] :
    IsProbabilityMeasure E.P ∧ IsProbabilityMeasure (E.T0 T) := by
  obtain ⟨hP, _, _, _, _, _, hG, _⟩ := hE.2.2.2.1
  refine ⟨hP, ?_⟩
  have := hG (Fin.last s.J)
  have hm : Measurable (Cal.Run.v (ref := true) (Fin.last s.J)) := by
    unfold Cal.Run.v; fun_prop
  have : IsProbabilityMeasure (T.map (Cal.Run.v (ref := true) (Fin.last s.J))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  unfold Cal.Reference.T0 Cal.Reference.fromEnd Cal.Reference.restart
  infer_instance

theorem degreeMoments_zero (r : Cal.Rules) (H : ℝ) : DegreeMoments r H 0 := by
  intro j A _ f hf δ hδ
  refine ⟨1, H, 1, one_pos, le_rfl, one_pos, ?_⟩
  intro s hs D _ _ hj E hE _ o h _ _ T hT _
  obtain ⟨hP, hT0⟩ := prob_of_valid hE T
  obtain ⟨c, hc⟩ : ∃ c, f s.n = MvPolynomial.C c := by
    refine ⟨(f s.n).coeff 0, ?_⟩
    have := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := f s.n)).mp (by
      have := (hf s.n).totalDegree_le
      omega)
    exact this
  have : meanGap E.P (E.T0 T) (square o h)
      (fun x z => MvPolynomial.eval (runProfile hs j hj A x z) (f s.n)) = 0 := by
    unfold meanGap
    simp [hc]
  rw [this]; exact hδ.le

/-- `TiltMoments` is a consequence of `TiltDegreeDescent`. -/
theorem _root_.SigmaModel.tiltMoments_of_descent (h : TiltDegreeDescent.Stmt) :
    TiltMoments.Stmt := by
  refine Tilt.forLargeRules_mono (fun r _ h => ?_) h
  obtain ⟨H₀, hH₀, h⟩ := h
  refine ⟨H₀, hH₀, fun H hH => ?_⟩
  have all : ∀ m, DegreeMoments r H m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact degreeMoments_zero r H
      · exact h H hH m hm ih
  intro j A hA f δ hδ
  let M := (f r.n).totalDegree + 1
  have hM : (0 : ℝ) < M := by positivity
  have key := uniformTilts_finset (r := r) (H := H) (j := j) (Finset.range M)
    (fun m s hs _ E hj T o h =>
      meanGap E.P (E.T0 T) (square o h)
        (fun x z => MvPolynomial.eval (runProfile hs j hj A x z)
          (MvPolynomial.homogeneousComponent m (f s.n))) ≤ δ/M)
    (fun m _ => all m j A hA (fun n => MvPolynomial.homogeneousComponent m (f n))
      (fun n => MvPolynomial.homogeneousComponent_isHomogeneous m (f n)) (δ/M) (by positivity))
  refine uniformTilts_mono key ?_
  intro s hs D E hj T o k hE hT hall
  obtain ⟨hP, hT0⟩ := prob_of_valid hE T
  have hn' : s.n = r.n := hE.1.1
  have hsum : f s.n = ∑ m ∈ Finset.range M, MvPolynomial.homogeneousComponent m (f s.n) := by
    have : M = (f s.n).totalDegree + 1 := by simp only [M]; rw [hn']
    rw [this]; exact (MvPolynomial.sum_homogeneousComponent _).symm
  let F := fun m x (z : Cal.Run s true) => MvPolynomial.eval (runProfile hs j hj A x z)
    (MvPolynomial.homogeneousComponent m (f s.n))
  have hF : ∀ x z, MvPolynomial.eval (runProfile hs j hj A x z) (f s.n) =
      ∑ m ∈ Finset.range M, F m x z := by
    intro x z
    conv_lhs => rw [hsum]
    rw [map_sum]
  have hint : ∀ x (μ : Measure (Cal.Run s true)) [IsProbabilityMeasure μ],
      ∫ z, MvPolynomial.eval (runProfile hs j hj A x z) (f s.n) ∂μ =
        ∑ m ∈ Finset.range M, ∫ z, F m x z ∂μ := by
    intro x μ _
    simp_rw [hF]
    exact integral_finsetSum _ fun m _ => runEval_integrable (hs := hs) j hj A x _ μ
  calc meanGap E.P (E.T0 T) (square o k)
        (fun x z => MvPolynomial.eval (runProfile hs j hj A x z) (f s.n))
      ≤ ∑ m ∈ Finset.range M, meanGap E.P (E.T0 T) (square o k) (F m) := by
        unfold meanGap
        rw [← Finset.sum_div, Finset.sum_comm]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        apply Finset.sum_le_sum
        intro x _
        rw [hint x, hint x, ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range M, δ/M := Finset.sum_le_sum hall
    _ = δ := by simp; field_simp

end SigmaModel.Tilt.MomentsAsm
