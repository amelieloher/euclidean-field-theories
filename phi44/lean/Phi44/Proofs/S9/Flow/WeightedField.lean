module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Rat

/-!
# The weighted field space of Proposition 9.5

Store a raw field `ψ` by its coordinates `w i * ψ i` in real ℓ¹.
For positive weights the raw coordinates are recovered by division.
The compactness argument uses a summable envelope in these coordinates,
as needed for the tightness step on paper line 2940.
-/

open Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace Phi44.Proofs

/-- Pack a weighted absolutely summable field in ℓ¹. -/
public def criticalFlow_weightedField {ι : Type*} (w ψ : ι → ℝ)
    (h : Summable (fun i => |w i * ψ i|)) : lp (fun _ : ι => ℝ) 1 :=
  ⟨fun i => w i * ψ i, (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).2
    (by simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using h)⟩

/-- Coordinate boxes with a summable envelope are compact in ℓ¹. -/
public theorem criticalFlow_isCompact_summableBox {ι : Type*} {b : ι → ℝ}
    (hb : Summable b) :
    IsCompact {f : lp (fun _ : ι => ℝ) 1 | ∀ i, |f i| ≤ b i} := by
  classical
  let S : Set (ι → ℝ) := univ.pi (fun i => Icc (-b i) (b i))
  have hs : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  let pack (f : S) : lp (fun _ : ι => ℝ) 1 :=
    criticalFlow_weightedField (fun _ => 1) f
      (hb.of_norm_bounded fun i => by
        simpa only [one_mul, Real.norm_eq_abs, abs_abs] using abs_le.mpr (f.2 i (mem_univ i)))
  have hp (f : S) : ∀ i, pack f i = f.val i := fun i => one_mul _
  have hpack : Continuous pack := by
    rw [continuous_iff_continuousAt]
    intro f
    have hts (f' : S) : ∑' i, lp.single 1 i (f'.val i) = pack f' := by
      simpa only [hp] using (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) (pack f')).tsum_eq
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 f) hb
      (f := fun f' i => lp.single 1 i (f'.val i))
      (g := fun i => lp.single 1 i (f.val i))
      (fun i => ((lp.isometry_single (p := 1) (E := fun _ : ι => ℝ) i).continuous.comp
        ((continuous_apply i).comp continuous_subtype_val)).continuousAt)
      (.of_forall fun f' i => by
        simpa only [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1), Real.norm_eq_abs] using
          abs_le.mpr (f'.2 i (mem_univ i)))
    change Tendsto pack (𝓝 f) (𝓝 (pack f))
    simpa only [hts] using ht
  have he : range pack = {f | ∀ i, |f i| ≤ b i} := by
    ext f
    constructor
    · rintro ⟨j, rfl⟩ i
      rw [hp]
      exact abs_le.mpr (j.2 i (mem_univ i))
    · intro hf
      let g : S := ⟨f, fun i _ => abs_le.mp (hf i)⟩
      exact ⟨g, Subtype.ext (funext fun i => hp g i)⟩
  rw [← he]
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  exact isCompact_range hpack

/-- Real ℓ¹ over a countable site set is separable, using finite rational fields. -/
public theorem criticalFlow_separableField {ι : Type*} [Countable ι] :
    SeparableSpace (lp (fun _ : ι => ℝ) 1) := by
  classical
  let A (p : Σ s : Finset ι, s → ℚ) : lp (fun _ : ι => ℝ) 1 :=
    ∑ i : p.1, lp.single 1 i.val (p.2 i : ℝ)
  refine ⟨range A, countable_range A, fun f => ?_⟩
  refine isClosed_closure.mem_of_tendsto (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) f) (.of_forall fun (s : Finset ι) => ?_)
  rw [← Finset.sum_coe_sort s]
  let B (r : s → ℝ) : lp (fun _ : ι => ℝ) 1 := ∑ i : s, lp.single 1 i.val (r i)
  have hc : Continuous B := continuous_finsetSum _ fun i _ =>
    (lp.isometry_single (p := 1) (E := fun _ : ι => ℝ) i.val).continuous.comp (continuous_apply i)
  have hd : DenseRange (fun r : s → ℚ => fun i => (r i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  show B (fun i => f i.val) ∈ closure (range A)
  have hsub : B '' range (fun r : s → ℚ => fun i => (r i : ℝ)) ⊆ range A := by
    rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨⟨s, r⟩, rfl⟩
  exact closure_mono hsub (mem_closure_image hc.continuousAt (hd (fun i => f i.val)))

end Phi44.Proofs
