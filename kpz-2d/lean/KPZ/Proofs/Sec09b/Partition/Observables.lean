module

public import KPZ.Defs.Sec09a.Setting
public import KPZ.Statements.Sec08.Tails
import KPZ.Proofs.Sec09a.SampledInterval.Moments
import KPZ.Proofs.Foundations.TwoEnded.Convex
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Observables of the sampled partition

Measurability and square integrability needed for Steps 1 and 2 of the proof of Lemma 9.19.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Partition

/-- Height on one segment, evaluated at the sampled ends. -/
@[expose] public noncomputable def segmentHeight {Ω : Type*} [MeasurableSpace Ω] (η : Mollifier) (d v : ℝ)
    (ξ : NoiseSpace ⊤ → Ω → ℝ) (s : ℝ) (j : ℕ) (p : Ω × Path) : ℝ :=
  twoEndedHeight η d v ξ (j * s) ((j + 1) * s) (p.2 (j * s)) (p.2 ((j + 1) * s)) p.1

/-- Length of the increment across one segment. -/
@[expose] public noncomputable def segmentIncr {Ω : Type*} (s : ℝ) (j : ℕ) (p : Ω × Path) : ℝ :=
  ‖p.2 ((j + 1) * s) - p.2 (j * s)‖

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {η : Mollifier} {d v : ℝ} {ξ : NoiseSpace ⊤ → Ω → ℝ}

public theorem measurable_segmentHeight (hd : 0 < d) (hv : 0 ≤ v) (hξ : IsWhiteNoise ⊤ ξ P)
    {s : ℝ} (hs : 2 ≤ s) (j : ℕ) : Measurable (segmentHeight η d v ξ s j) := by
  let a : ℝ := j * s
  let b : ℝ := ((j : ℝ) + 1) * s
  have hab : a + 2 ≤ b := by dsimp [a, b]; nlinarith
  have H := Foundations.twoEndedConvex η d v ⊤ hd hv le_top Ω P ξ hξ a b hab
  have hm : Measurable (fun q : (Plane × Plane) × Ω =>
      twoEndedHeight η d v ξ a b q.1.1 q.1.2 q.2) :=
    measurable_uncurry_of_continuous_of_measurable H.2.2.2 (fun z => H.2.1 z.1 z.2)
  have he (r : ℝ) : Measurable fun p : Ω × Path => p.2 r :=
    (ContinuousMap.measurable_eval r).comp measurable_snd
  exact hm.comp (((he a).prodMk (he b)).prodMk measurable_fst)

public theorem measurable_segmentIncr {Ω : Type*} [MeasurableSpace Ω] (s : ℝ) (j : ℕ) :
    Measurable (segmentIncr (Ω := Ω) s j) :=
  (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
    ((ContinuousMap.measurable_eval _).comp measurable_snd)).norm

public theorem segmentIncr_memLp (h : SampledPathTails.Stmt) (hd : 0 < d) (hv : 0 < v)
    (hξ : IsRegularWhiteNoise ⊤ ξ P) {s : ℝ} (hs : 2 ≤ s) {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    MemLp (segmentIncr (Ω := Ω) s j.val) 2 (heightSampledLaw η d v P ξ (n * s)) := by
  let μ := heightSampledLaw η d v P ξ (n * s)
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hns : 2 ≤ (n : ℝ) * s := by
    have H : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  obtain ⟨_, _, hN⟩ := SampledIntervalProof.sampled_position_moment h
  have hp (u : ℝ) (hu : u ∈ Icc 0 (n * s)) : MemLp (fun p : Ω × Path => p.2 u) 2 μ :=
    (memLp_two_iff_integrable_sq_norm ((ContinuousMap.measurable_eval u).comp
      measurable_snd).aestronglyMeasurable).2 (hN η P ξ hξ d v hd hv (n * s) hns u hu).1
  have ha := hp ((j : ℝ) * s) ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith only [hj]) (by linarith)⟩
  have hb := hp (((j : ℝ) + 1) * s) ⟨by positivity,
    mul_le_mul_of_nonneg_right hj (by linarith)⟩
  exact (hb.sub ha).norm

public theorem sampled_partition_endpoints (hd : 0 < d) (hv : 0 ≤ v)
    (hξ : IsWhiteNoise ⊤ ξ P) {t : ℝ} (ht : 2 ≤ t) :
    ∀ᵐ p ∂heightSampledLaw η d v P ξ t, p.2 0 = 0 ∧ p.2 t = 0 := by
  let r (i : Fin 2) : ℝ := if i = 0 then 0 else t
  have hlast : r (Fin.last 1) = t := by simp [r]
  have hmono : StrictMono r := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r]
    linarith
  filter_upwards [SampledIntervalProof.sampled_cut_positions (η := η)
    hd hv hξ r (by simp [r]) hlast hmono ht] with p hp
  constructor
  · have H := hp 0
    simpa [r, cutPositions] using H.symm
  · have H := hp (Fin.last 1)
    rw [hlast] at H
    rw [show Fin.last 1 = (Fin.last 0).succ from rfl, cutPositions,
      Fin.cons_succ, Fin.snoc_last] at H
    exact H.symm

end KPZ.Partition
