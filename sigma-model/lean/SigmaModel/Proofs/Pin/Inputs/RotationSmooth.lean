module

public import SigmaModel.Defs.Pin.Primitive
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smoothness of the actual cutoff rotation of L4610–L4617.
The compact extension argument adapts Bg/Sphere/Shortest/Cutoff.lean in this repository. -/

public section

namespace SigmaModel.PinInputs

open Bg Filter Set Topology
noncomputable section

private def weight {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) : ℝ :=
  descendingCutoff (δ ^ 2) ((2 * δ) ^ 2) (‖p.2 - p.1‖ ^ 2)

private def blend {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) : Amb n :=
  p.1 + weight δ p • (p.2 - p.1)

private theorem blend_smooth {n : ℕ} (δ : ℝ) :
    ContDiff ℝ (⊤ : ENat) (blend (n := n) δ) := by
  have hsq : ContDiff ℝ (⊤ : ENat) (fun p : Amb n × Amb n => ‖p.2 - p.1‖ ^ 2) :=
    (contDiff_snd.sub contDiff_fst).norm_sq ℝ
  have hw : ContDiff ℝ (⊤ : ENat) (weight (n := n) δ) := by
    unfold weight descendingCutoff
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const _))
  exact contDiff_fst.add (hw.smul (contDiff_snd.sub contDiff_fst))

private theorem blend_inner_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (a b : Sph n) : 0 < inner ℝ (a : Amb n) (blend δ (a, b)) := by
  have ha : ‖(a : Amb n)‖ = 1 := by simp
  have hb : ‖(b : Amb n)‖ = 1 := by simp
  have hai : inner ℝ (a : Amb n) (a : Amb n) = 1 := by
    rw [real_inner_self_eq_norm_sq, ha]; norm_num
  have hw : 0 ≤ weight δ ((a : Amb n),(b : Amb n)) ∧ weight δ ((a : Amb n),(b : Amb n)) ≤ 1 := by
    unfold weight descendingCutoff
    constructor <;> linarith [Real.smoothTransition.nonneg
      ((‖(b : Amb n) - a‖ ^ 2 - δ ^ 2) / ((2 * δ)^2 - δ^2)),
      Real.smoothTransition.le_one
      ((‖(b : Amb n) - a‖ ^ 2 - δ ^ 2) / ((2 * δ)^2 - δ^2))]
  by_cases h : 2 * δ ≤ ‖(b : Amb n) - a‖
  · have hz : weight δ ((a : Amb n),(b : Amb n)) = 0 := by
      unfold weight descendingCutoff
      rw [Real.smoothTransition.one_of_one_le]
      · norm_num
      · apply (le_div_iff₀ (by nlinarith : 0 < (2 * δ)^2 - δ^2)).mpr
        nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ 2*δ) (norm_nonneg _)).mpr h]
    simp [blend, hz]
  · have hc : ‖(b : Amb n) - a‖ ≤ 1/2 := by linarith
    have hi : 0 < inner ℝ (a : Amb n) (b : Amb n) := by
      have he := norm_sub_sq_real (b : Amb n) (a : Amb n)
      rw [ha, hb, real_inner_comm] at he
      nlinarith [(sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mpr hc]
    have hupper : inner ℝ (a : Amb n) (b : Amb n) ≤ 1 := by
      simpa [ha,hb] using real_inner_le_norm (a : Amb n) (b : Amb n)
    simp only [blend, inner_add_right, real_inner_smul_right, inner_sub_right, hai]
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hupper)]

/-- Smooth ambient extension from a compact subset of an open domain. -/
theorem extend_smooth_compact {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K U : Set E} {F : E → V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ (⊤ : ENat) F U) :
    ∃ G : E → V, ContDiff ℝ (⊤ : ENat) G ∧ Set.EqOn G F K := by
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf, -, hs, hf₁⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ENat)) isOpen_interior hK.isClosed hKT
  refine ⟨fun p => f p • F p, ?_, fun p hp => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hf.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hp))
    · have he : (fun p => f p • F p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [hT.isClosed.isOpen_compl.mem_nhds fun h => hp (hTU h)] with q hq
        have hz : q ∉ Function.support f := by
          rw [hs]
          exact fun h => hq (interior_subset h)
        rw [Function.notMem_support.mp hz, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · change f p • F p = F p
    rw [(hf₁ p).mp hp, one_smul]

theorem pinRotation_smooth {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4) :
    ∃ R : Amb n × Amb n → Amb n →L[ℝ] Amb n, ContDiff ℝ (⊤ : ENat) R ∧
      ∀ a b : Sph n, R (a, b) = pinRotation δ a b := by
  let K : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  let U : Set (Amb n × Amb n) := {p | 0 < inner ℝ p.1 (blend δ p)}
  let v (p : Amb n × Amb n) := ‖blend δ p‖⁻¹ • blend δ p
  have hU : IsOpen U := isOpen_lt continuous_const
    (Continuous.inner (𝕜 := ℝ) continuous_fst (blend_smooth δ).continuous)
  have hKU : K ⊆ U := fun p hp => blend_inner_pos hδ hδ' ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩
  have hb : ∀ p ∈ U, blend δ p ≠ 0 := by
    intro p hp he
    change 0 < inner ℝ p.1 (blend δ p) at hp
    simp [he] at hp
  have hv : ContDiffOn ℝ (⊤ : ENat) v U := by
    have hs := (blend_smooth (n := n) δ).contDiffOn (s := U)
    exact ((hs.norm ℝ hb).inv fun p hp => norm_ne_zero_iff.mpr (hb p hp)).smul hs
  have hr := Bg.Shortest.rotation_contDiffOn contDiff_fst.contDiffOn hv (fun p hp => by
    change 0 < inner ℝ p.1 (blend δ p) at hp
    dsimp only [v]
    rw [real_inner_smul_right]
    have := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hb p hp))) hp
    linarith)
  obtain ⟨R, hR, he⟩ := extend_smooth_compact
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _) : IsCompact K) hU hKU hr
  exact ⟨R, hR, fun a b => he (show ((a : Amb n), (b : Amb n)) ∈ K from ⟨a.2, b.2⟩)⟩

theorem pinRotation_isometry {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/4)
    (a b : Sph n) (v : Amb n) : ‖pinRotation δ a b v‖ = ‖v‖ := by
  have hp := blend_inner_pos hδ hδ' a b
  let w := blend δ ((a : Amb n),(b : Amb n))
  have hw : w ≠ 0 := by
    intro h
    change 0 < inner ℝ (a : Amb n) w at hp
    simp [h] at hp
  let u : Sph n := ⟨‖w‖⁻¹ • w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)⟩
  have hinner : -1 < inner ℝ (a : Amb n) (u : Amb n) := by
    change -1 < inner ℝ (a : Amb n) (‖w‖⁻¹ • w)
    rw [real_inner_smul_right]
    have h := mul_pos (inv_pos.mpr (norm_pos_iff.mpr hw)) hp
    linarith
  exact (Bg.ShortestRotation.proof n a u hinner).1 v

end
end SigmaModel.PinInputs

