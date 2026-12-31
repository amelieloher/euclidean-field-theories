module

public import YMFlow.M1.Defs.Fourier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Algebra.Order.ToIntervalMod
import YMFlow.Lib.Haar.Haar03
import YMFlow.Lib.Misc.Misc04
import YMFlow.Lib.Misc.Misc10

/-!
# Periodisation (Step 2 of l.maxwell, 06:527)

For `g` integrable on `ℝ⁴`, `∫_{[-π,π]⁴} Σ_n g(k + 2πn) dk = ∫_{ℝ⁴} g`: the translates
`(-π,π]⁴ + 2πn` tile `ℝ⁴` (`toIocDiv`), `hasSum_integral_iUnion`, and the translation invariance of
the Lebesgue measure; the sum and the integral commute (`integral_tsum_of_summable_integral_norm`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace YMFlow.M2.Proofs.MaxwellCone

open YMFlow

private lemma kbox_ae_eq : kbox =ᵐ[volume] Lib.Misc.box0 := by
  unfold kbox Lib.Misc.box0
  rw [volume_pi]
  exact Measure.univ_pi_Ioc_ae_eq_Icc.symm

/-- The tile `(-π,π]⁴ + 2πn`. -/
private def tile (n : Pt ℤ) : Set (Dir → ℝ) := (fun k => k - Lib.Misc.shv n) ⁻¹' Lib.Misc.box0

private lemma measurableSet_tile (n : Pt ℤ) : MeasurableSet (tile n) :=
  Lib.Haar.measurableSet_box0.preimage (measurable_id.sub_const _)

private lemma two_pi_pos : 0 < 2 * Real.pi := by positivity

private lemma mem_tile_iff (n : Pt ℤ) (k : Dir → ℝ) :
    k ∈ tile n ↔ ∀ i, toIocDiv two_pi_pos (-Real.pi) (k i) = n i := by
  unfold tile Lib.Misc.box0
  simp only [mem_preimage, mem_univ_pi, Pi.sub_apply, Lib.Misc.shv]
  refine forall_congr' fun i => ?_
  rw [toIocDiv_eq_iff]
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zsmul_eq_mul]
  rw [show (n i : ℝ) * (2 * Real.pi) = 2 * Real.pi * n i by ring]

private lemma tiles_disjoint : Pairwise (Function.onFun Disjoint tile) := by
  intro n n' hne
  refine Set.disjoint_left.2 fun k h1 h2 => hne ?_
  funext i
  rw [← (mem_tile_iff n k).1 h1 i, ← (mem_tile_iff n' k).1 h2 i]

private lemma tiles_cover : (⋃ n, tile n) = univ := by
  refine Set.eq_univ_of_forall fun k => Set.mem_iUnion.2 ⟨fun i =>
    toIocDiv two_pi_pos (-Real.pi) (k i), (mem_tile_iff _ k).2 fun _ => rfl⟩

private lemma integral_tile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Dir → ℝ) → E)
    (n : Pt ℤ) : ∫ k in Lib.Misc.box0, g (k + Lib.Misc.shv n) = ∫ k in tile n, g k := by
  have hp := measurePreserving_add_right (volume : Measure (Dir → ℝ)) (Lib.Misc.shv n)
  have he := measurableEmbedding_addRight (Lib.Misc.shv n)
  have h := hp.setIntegral_preimage_emb he g (tile n)
  have hpre : (fun k => k + Lib.Misc.shv n) ⁻¹' tile n = Lib.Misc.box0 := by
    ext k
    simp [tile]
  rw [hpre] at h
  exact h

private lemma hasSum_tiles {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Dir → ℝ) → E)
    (hg : Integrable g) : HasSum (fun n => ∫ k in Lib.Misc.box0, g (k + Lib.Misc.shv n)) (∫ k, g k) := by
  simp_rw [integral_tile]
  have h := hasSum_integral_iUnion measurableSet_tile tiles_disjoint (f := g)
    (by rw [tiles_cover]; exact hg.integrableOn)
  rwa [tiles_cover, Measure.restrict_univ] at h

/-- **Periodisation**: `∫_{[-π,π]⁴} Σ_n g(k + 2πn) dk = ∫_{ℝ⁴} g`. -/
theorem integral_periodize (g : (Dir → ℝ) → ℂ) (hg : Integrable g) :
    ∫ k in kbox, ∑' n : Pt ℤ, g (fun i => k i + 2 * Real.pi * n i) = ∫ k, g k := by
  have he : ∀ (k : Dir → ℝ) (n : Pt ℤ), (fun i => k i + 2 * Real.pi * n i) = k + Lib.Misc.shv n :=
    fun k n => rfl
  simp_rw [he]
  rw [setIntegral_congr_set kbox_ae_eq]
  have hint : ∀ n, Integrable (fun k => g (k + Lib.Misc.shv n)) (volume.restrict Lib.Misc.box0) :=
    fun n => (hg.comp_add_right (Lib.Misc.shv n)).integrableOn
  have hsum : Summable fun n : Pt ℤ => ∫ k in Lib.Misc.box0, ‖g (k + Lib.Misc.shv n)‖ :=
    (hasSum_tiles (fun k => ‖g k‖) hg.norm).summable
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact (hasSum_tiles g hg).tsum_eq

end YMFlow.M2.Proofs.MaxwellCone
