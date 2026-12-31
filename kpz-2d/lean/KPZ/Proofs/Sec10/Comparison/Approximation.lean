module

public import KPZ.Defs.Noise
public import KPZ.Defs.Products
import KPZ.Proofs.Foundations.Law.Approx
import KPZ.Proofs.Foundations.Profile.PathProfile

/-! # Finite approximation by evaluation at common paths

Approximate the pair of torus and planar profiles together. Taking representatives
from the actual image preserves the covariance order and common variance for each
finite family.
-/

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace KPZ.PeriodicComparison

private noncomputable def nearestIndex {E S : Type*} [PseudoMetricSpace E]
    (g : S → E) (q : ℕ → E) : ℕ → S → ℕ
  | 0, _ => 0
  | n + 1, x =>
    if dist (q (n + 1)) (g x) < dist (q (nearestIndex g q n x)) (g x) then n + 1
    else nearestIndex g q n x

private theorem nearestIndex_le {E S : Type*} [PseudoMetricSpace E]
    (g : S → E) (q : ℕ → E) (n : ℕ) (x : S) : nearestIndex g q n x ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [nearestIndex]
      split
      · exact le_rfl
      · exact ih.trans (Nat.le_succ _)

private theorem measurable_nearestIndex {E S : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace S]
    {g : S → E} (hg : Measurable g) (q : ℕ → E) (n : ℕ) :
    Measurable (nearestIndex g q n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      refine Measurable.ite (measurableSet_lt (measurable_const.dist hg)
        ((measurable_from_nat.comp ih : Measurable (q ∘ nearestIndex g q n)).dist hg))
        measurable_const ih

private theorem dist_nearestIndex_le {E S : Type*} [PseudoMetricSpace E]
    (g : S → E) (q : ℕ → E) (n : ℕ) (x : S) {j : ℕ} (hj : j ≤ n) :
    dist (q (nearestIndex g q n x)) (g x) ≤ dist (q j) (g x) := by
  induction n with
  | zero =>
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      simp only [this, nearestIndex, le_refl]
  | succ n ih =>
      rw [nearestIndex]
      by_cases h : j = n + 1
      · subst j
        split
        · exact le_rfl
        · exact le_of_not_gt (by assumption)
      · have hj' : j ≤ n := by omega
        split
        · exact (le_of_lt (by assumption)).trans (ih hj')
        · exact ih hj'

private theorem tendsto_nearestIndex {E S : Type*} [PseudoMetricSpace E]
    (g : S → E) (q : ℕ → Set.range g) (hq : DenseRange q) (Y : S) :
    Tendsto (fun n => (q (nearestIndex g (fun j => (q j).val) n Y)).val) atTop (𝓝 (g Y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let y : Set.range g := ⟨g Y, ⟨Y, rfl⟩⟩
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hq y ε hε
  have hj' : dist (q j).val (g Y) < ε := by
    rw [dist_comm] at hj
    exact hj
  exact ⟨j, fun n hn => (dist_nearestIndex_le g (fun j => (q j).val) n Y hn).trans_lt hj'⟩

/-- Simultaneously approximate both noise tests using finite lists of representatives
from the same path space. -/
public theorem exists_finite_path_profiles (η : Mollifier) {l : ℝ≥0∞}
    {d v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {J : Set ℝ} (hJ : MeasurableSet J) (hJf : volume J < ⊤) :
    ∃ (X : ℕ → Path) (i : ∀ n : ℕ, Path → Fin (n + 1)),
      (∀ n, Measurable (i n)) ∧ ∀ Y : Path,
      Tendsto (fun n => pathProfile η d v ⊤ J (X (i n Y))) atTop
        (𝓝 (pathProfile η d v ⊤ J Y)) ∧
      Tendsto (fun n => pathProfile η d v l J (X (i n Y))) atTop
        (𝓝 (pathProfile η d v l J Y)) := by
  let E := NoiseSpace ⊤ × NoiseSpace l
  let g (Y : Path) : E := (pathProfile η d v ⊤ J Y, pathProfile η d v l J Y)
  let : SeparableSpace (NoiseSpace ⊤) := Foundations.Law.separable _
  let : SeparableSpace (NoiseSpace l) := Foundations.Law.separable _
  have hn : Nonempty (Set.range g) := ⟨⟨g 0, ⟨0, rfl⟩⟩⟩
  obtain ⟨q, hq⟩ := exists_dense_seq (Set.range g)
  choose X hX using fun j => (q j).property
  let Q : ℕ → E := fun j => (q j).val
  let i (n : ℕ) (Y : Path) : Fin (n + 1) :=
    ⟨nearestIndex g Q n Y, Nat.lt_succ_of_le (nearestIndex_le g Q n Y)⟩
  have hg : Measurable g :=
    ((Foundations.pathProfile η d v ⊤ hd hv ENNReal.zero_lt_top J hJ hJf).2.1.measurable).prodMk
      (Foundations.pathProfile η d v l hd hv hl J hJ hJf).2.1.measurable
  refine ⟨X, i, fun n => ?_, fun Y => ?_⟩
  · apply measurable_to_countable'
    intro j
    have he : i n ⁻¹' {j} = nearestIndex g Q n ⁻¹' {(j : ℕ)} := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← Fin.val_inj]
      rfl
    rw [he]
    exact (measurable_nearestIndex hg Q n) (measurableSet_singleton _)
  · have ht : Tendsto (fun n => g (X (i n Y))) atTop (𝓝 (g Y)) := by
      have he (n : ℕ) : g (X (i n Y)) = Q (nearestIndex g Q n Y) := hX _
      simp only [he]
      exact tendsto_nearestIndex g q hq Y
    have hfst : Continuous (Prod.fst : E → NoiseSpace ⊤) := continuous_fst
    have hsnd : Continuous (Prod.snd : E → NoiseSpace l) := continuous_snd
    exact ⟨(hfst.tendsto (g Y)).comp ht, (hsnd.tendsto (g Y)).comp ht⟩

end KPZ.PeriodicComparison
