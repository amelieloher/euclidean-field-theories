module

public import SigmaModel.Defs.FieldLimit.Basic
public import SigmaModel.Statements.Bg.Process.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-! # l.field.coupling (L8186–L8191, L8205–L8236)

Discrete compensators on a shifted finite window, with each profile stopped
at its release time. The centred sum is used by `Bg.GaussCompletion.Stmt`.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff NNReal ENNReal Topology

namespace SigmaModel

noncomputable section

/-- Uniform mesh with `m + 1` intervals. The terminal node is included. -/
def fieldMeshTime (T : ℝ) (m k : ℕ) : ℝ := T * k / (m + 1 : ℝ)

/-- The observation filtration on the deterministic mesh, including its initial spin. -/
def fieldMeshFiltration {n R : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (q : ℝ≥0 → Ω → Config (Site R R) n) (hq : ∀ t, Measurable (q t))
    (θ T : ℝ) (hθ : 0 ≤ θ) (hT : 0 ≤ T) (m : ℕ) : Filtration ℕ mΩ where
  seq k := ⨆ (t : ℝ≥0) (_ : t ≤ (θ * fieldMeshTime T m k).toNNReal),
    MeasurableSpace.comap (q t) inferInstance
  mono' := by
    intro i j hij
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hm : fieldMeshTime T m i ≤ fieldMeshTime T m j := by
      unfold fieldMeshTime
      gcongr
    have hj := ht.trans (Real.toNNReal_mono (mul_le_mul_of_nonneg_left hm hθ))
    exact le_iSup_of_le t (le_iSup_of_le hj le_rfl)
  le' k := iSup_le fun t => iSup_le fun _ => (measurable_iff_comap_le.mp (hq t))

/-- Centre each coordinate of a stopped observation increment on the past mesh node. -/
def fieldMeshCentered {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (T : ℝ) (F : ℕ → Filtration ℕ mΩ) (Z : ℝ → Ω → Amb d)
    (m : ℕ) (k : Fin (m + 1)) (o : Ω) : Amb d :=
  let D := Z (fieldMeshTime T m (k.val + 1)) - Z (fieldMeshTime T m k.val)
  WithLp.toLp 2 fun i => D o i - condExp (F m k.val) P (fun x => D x i) o

/-- Samples of the separate stopped smooth tests on the shifted window. -/
def fieldStoppedTest {R n d : ℕ} {Ω : Type*} (θ : ℝ) (τ : Fin d → ℝ)
    (G : ℝ × (Site R R → Amb n) → Amb d) (q : ℝ≥0 → Ω → Config (Site R R) n)
    (t : ℝ) (o : Ω) : Amb d :=
  WithLp.toLp 2 fun i =>
    let s := min t (τ i)
    G (s, ambient (q ((θ * s).toNNReal) o)) i

/-- Endpoint minus the explicit drift integral, L8188–L8191. -/
def fieldMeshTerminal {R n d : ℕ} [NeZero R] {Ω : Type*} (θ T : ℝ) (τ : Fin d → ℝ)
    (V : (Site R R → Amb n) → ℝ) (G : ℝ × (Site R R → Amb n) → Amb d)
    (q : ℝ≥0 → Ω → Config (Site R R) n) (o : Ω) : Amb d :=
  fieldStoppedTest θ τ G q T o - fieldStoppedTest θ τ G q 0 o - WithLp.toLp 2 fun i =>
    ∫ t in Set.Icc 0 (τ i),
      let v := ambient (q ((θ * t).toNNReal) o)
      fderiv ℝ (fun s : ℝ => G (s, v) i) t 1 +
        θ * Bg.spinDiffusionGen V (fun w => G (t, w) i) v

end

end SigmaModel
