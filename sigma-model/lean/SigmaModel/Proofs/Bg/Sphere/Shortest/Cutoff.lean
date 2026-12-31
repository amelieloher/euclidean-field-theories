module

public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# ShortestRotationCutoff (L4610–L4617)

Interpolate along the chord and normalize, then extend from a neighborhood of the spin pairs.

-/

public section

open Filter Set Topology

namespace SigmaModel.Bg

noncomputable section

open Shortest

private abbrev smoothOrder : WithTop ℕ∞ := (⊤ : ℕ∞)

private def weight {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) : ℝ :=
  Real.smoothTransition ((4 * δ ^ 2 - ‖p.1 - p.2‖ ^ 2) / (3 * δ ^ 2))

private theorem weight_mem {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) :
    weight δ p ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem weight_one {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : Sph n)
    (h : dist a b ≤ δ) : weight δ ((a : Amb n), (b : Amb n)) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hd := (sq_le_sq₀ dist_nonneg hδ.le).mpr h
  change 1 ≤ (4 * δ ^ 2 - ‖(a : Amb n) - (b : Amb n)‖ ^ 2) / (3 * δ ^ 2)
  rw [Subtype.dist_eq, dist_eq_norm] at hd
  apply (le_div_iff₀ (by positivity)).mpr
  linarith

private theorem weight_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (a b : Sph n)
    (h : 2 * δ ≤ dist a b) : weight δ ((a : Amb n), (b : Amb n)) = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hd := (sq_le_sq₀ (show 0 ≤ 2 * δ by positivity) dist_nonneg).mpr h
  rw [Subtype.dist_eq, dist_eq_norm] at hd
  change (4 * δ ^ 2 - ‖(a : Amb n) - (b : Amb n)‖ ^ 2) / (3 * δ ^ 2) ≤ 0
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hd]) (by positivity)

private def blend {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) : Amb n :=
  (1 - weight δ p) • p.1 + weight δ p • p.2

private theorem blend_smooth {n : ℕ} (δ : ℝ) : ContDiff ℝ smoothOrder (blend (n := n) δ) := by
  have hsq : ContDiff ℝ smoothOrder (fun p : Amb n × Amb n => ‖p.1 - p.2‖ ^ 2) :=
    (contDiff_fst.sub contDiff_snd).norm_sq ℝ
  have hw : ContDiff ℝ smoothOrder (weight (n := n) δ) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const _)
  exact ((contDiff_const.sub hw).smul contDiff_fst).add (hw.smul contDiff_snd)

private theorem blend_inner {n : ℕ} (δ : ℝ) (a b : Sph n) :
    inner ℝ (a : Amb n) (b : Amb n) ≤ inner ℝ (a : Amb n) (blend δ (a, b)) := by
  have h := real_inner_le_one_of_norm_eq_one (norm_spin a) (norm_spin b)
  have ht := (weight_mem δ ((a : Amb n), (b : Amb n))).2
  simp only [blend, inner_add_right, real_inner_smul_right, inner_self_spin, mul_one]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

private theorem inner_pos_of_short_chord {n : ℕ} (a b : Sph n) (h : dist a b ≤ 1 / 2) :
    0 < inner ℝ (a : Amb n) (b : Amb n) := by
  have hh := (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr h
  rw [chord_sq] at hh
  linarith

private theorem blend_inner_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (a b : Sph n) : 0 < inner ℝ (a : Amb n) (blend δ (a, b)) := by
  by_cases h : 2 * δ ≤ dist a b
  · simp [blend, weight_zero hδ a b h]
  · exact (inner_pos_of_short_chord a b (by linarith)).trans_le (blend_inner δ a b)

private theorem norm_blend_le {n : ℕ} (δ : ℝ) (a b : Sph n) :
    ‖blend δ ((a : Amb n), (b : Amb n))‖ ≤ 1 := by
  have ht := weight_mem δ ((a : Amb n), (b : Amb n))
  simp only [blend]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_spin, norm_spin, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
  linarith

private def normalizeChord {n : ℕ} (δ : ℝ) (p : Amb n × Amb n) : Amb n :=
  ‖blend δ p‖⁻¹ • blend δ p

private theorem blend_ne_zero {n : ℕ} {δ : ℝ} {p : Amb n × Amb n}
    (h : 0 < inner ℝ p.1 (blend δ p)) : blend δ p ≠ 0 := by
  intro hz
  simp [hz] at h

private theorem norm_normalizeChord {n : ℕ} {δ : ℝ} {p : Amb n × Amb n}
    (h : 0 < inner ℝ p.1 (blend δ p)) : ‖normalizeChord δ p‖ = 1 := by
  rw [normalizeChord, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (blend_ne_zero h))

private theorem normalizeChord_inner_pos {n : ℕ} {δ : ℝ} {p : Amb n × Amb n}
    (h : 0 < inner ℝ p.1 (blend δ p)) : 0 < inner ℝ p.1 (normalizeChord δ p) := by
  rw [normalizeChord, real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (blend_ne_zero h))) h

private theorem normalizeChord_near {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a b : Sph n) (h : dist a b ≤ δ) : normalizeChord δ (a, b) = (b : Amb n) := by
  simp [normalizeChord, blend, weight_one hδ a b h]

private theorem normalizeChord_far {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (a b : Sph n) (h : 2 * δ ≤ dist a b) : normalizeChord δ (a, b) = (a : Amb n) := by
  simp [normalizeChord, blend, weight_zero hδ a b h]

private theorem normalized_distance_le {n : ℕ} {δ : ℝ} (a b u : Sph n)
    (hu : (u : Amb n) = normalizeChord δ (a, b))
    (h : 0 < inner ℝ (a : Amb n) (b : Amb n)) :
    dist a u ≤ dist a b := by
  let w := blend δ ((a : Amb n), (b : Amb n))
  have hi : 0 < inner ℝ (a : Amb n) w := h.trans_le (blend_inner δ a b)
  have hn : ‖w‖ ≤ 1 := norm_blend_le δ a b
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (blend_ne_zero (p := ((a : Amb n), (b : Amb n))) hi)
  have hinner : inner ℝ (a : Amb n) (u : Amb n) = inner ℝ (a : Amb n) w / ‖w‖ := by
    simp only [hu, normalizeChord, real_inner_smul_right, div_eq_inv_mul, w]
  have hh : inner ℝ (a : Amb n) (b : Amb n) ≤ inner ℝ (a : Amb n) w / ‖w‖ :=
    (le_div_iff₀ hw).mpr ((mul_le_of_le_one_right h.le hn).trans (blend_inner δ a b))
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [chord_sq a u, chord_sq a b, hinner]
  linarith only [hh]

private theorem rotation_equivariant {n : ℕ} (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a b v : Amb n) :
    shortestRotation (g a) (g b) (g v) = g (shortestRotation a b v) := by
  simp only [rotation_apply, inner_add_left, LinearIsometryEquiv.inner_map_map,
    map_add, map_sub, map_smul]

private theorem normalizeChord_equivariant {n : ℕ} (δ : ℝ)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (a b : Amb n) :
    normalizeChord δ (g a, g b) = g (normalizeChord δ (a, b)) := by
  have hw : weight δ (g a, g b) = weight δ ((a : Amb n), (b : Amb n)) := by
    simp [weight, ← map_sub]
  have hb : blend δ (g a, g b) = g (blend δ (a, b)) := by
    simp only [blend, hw, map_add, map_smul]
  simp only [normalizeChord, hb, LinearIsometryEquiv.norm_map, map_smul]

private theorem extend_smooth {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K U : Set E} {F : E → V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ smoothOrder F U) :
    ∃ G : E → V, ContDiff ℝ smoothOrder G ∧ Set.EqOn G F K := by
  obtain ⟨T, hT, hKT, hTU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf, -, hs, hf₁⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior hK.isClosed hKT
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

private def cutoffDomain {n : ℕ} (δ : ℝ) : Set (Amb n × Amb n) :=
  {p | 0 < inner ℝ p.1 (blend δ p)}

private theorem cutoffDomain_open {n : ℕ} (δ : ℝ) : IsOpen (cutoffDomain (n := n) δ) :=
  isOpen_lt continuous_const
    (Continuous.inner (𝕜 := ℝ) continuous_fst (blend_smooth δ).continuous)

private theorem normalizeChord_smooth {n : ℕ} (δ : ℝ) :
    ContDiffOn ℝ smoothOrder (normalizeChord (n := n) δ) (cutoffDomain δ) := by
  have hB : ContDiffOn ℝ smoothOrder (blend (n := n) δ) (cutoffDomain δ) :=
    (blend_smooth δ).contDiffOn
  have hne (p : Amb n × Amb n) (hp : p ∈ cutoffDomain δ) : blend δ p ≠ 0 :=
    blend_ne_zero hp
  exact ((hB.norm ℝ hne).inv fun p hp => norm_ne_zero_iff.mpr (hne p hp)).smul hB

private theorem cutoff_formula_smooth {n : ℕ} (δ : ℝ) :
    ContDiffOn ℝ smoothOrder (fun p : Amb n × Amb n =>
      shortestRotation p.1 (normalizeChord δ p)) (cutoffDomain δ) := by
  have hfst : ContDiffOn ℝ smoothOrder (Prod.fst : Amb n × Amb n → Amb n)
      (cutoffDomain δ) := contDiff_fst.contDiffOn
  have hpos (p : Amb n × Amb n) (hp : p ∈ cutoffDomain δ) :
      -1 < inner ℝ p.1 (normalizeChord δ p) := by
    have hi := normalizeChord_inner_pos (δ := δ) (p := p) hp
    linarith only [hi]
  exact rotation_contDiffOn hfst (normalizeChord_smooth δ) hpos

private theorem extend_rotation {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ R : Amb n × Amb n → Amb n →L[ℝ] Amb n, ContDiff ℝ smoothOrder R ∧
      ∀ a b : Sph n, R (a, b) = shortestRotation (a : Amb n) (normalizeChord δ (a, b)) := by
  let K : Set (Amb n × Amb n) := Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
  have hS : IsCompact (Metric.sphere (0 : Amb n) 1) := isCompact_sphere _ _
  have hK : IsCompact K := hS.prod hS
  have hKU : K ⊆ cutoffDomain δ := by
    intro p hp
    exact blend_inner_pos hδ hδ' (⟨p.1, hp.1⟩ : Sph n) (⟨p.2, hp.2⟩ : Sph n)
  obtain ⟨R, hR, he⟩ := extend_smooth hK (cutoffDomain_open δ) hKU (cutoff_formula_smooth δ)
  refine ⟨R, hR, fun a b => ?_⟩
  have hp : ((a : Amb n), (b : Amb n)) ∈ K := ⟨a.2, b.2⟩
  exact he hp

theorem ShortestRotationCutoff.proof : ShortestRotationCutoff.Stmt := by
  intro n δ hδ hδ'
  obtain ⟨R, hRs, hR⟩ := extend_rotation (n := n) hδ hδ'
  refine ⟨R, hRs, fun a b => ?_⟩
  dsimp only
  have hb := blend_inner_pos hδ hδ' a b
  let u : Sph n := ⟨normalizeChord δ (a, b),
    by simpa [Metric.mem_sphere, dist_zero_right] using norm_normalizeChord hb⟩
  have hu : (u : Amb n) = normalizeChord δ (a, b) := rfl
  have hpos := normalizeChord_inner_pos hb
  obtain ⟨hiso, -, hdet, hop, -⟩ :=
    ShortestRotation.proof n a u ((by norm_num : (-1 : ℝ) < 0).trans hpos)
  rw [hR a b, ← hu]
  refine ⟨hiso, hdet, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hu, normalizeChord_near hδ a b h]
  · intro h
    rw [hu, normalizeChord_far hδ a b h, rotation_self]
  · rw [hop]
    by_cases h : 2 * δ ≤ dist a b
    · have he : u = a := Subtype.ext (hu.trans (normalizeChord_far hδ a b h))
      rw [he, dist_self]
      exact mul_nonneg (by norm_num) (le_min hδ.le dist_nonneg)
    · have hd : dist a u ≤ dist a b :=
        normalized_distance_le a b u hu (inner_pos_of_short_chord a b (by linarith))
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      exact le_min (by linarith) (hd.trans (by linarith [dist_nonneg (x := a) (y := b)]))
  · intro g v
    rw [hR, hu]
    change shortestRotation (g a) (normalizeChord δ (g a, g b)) (g v) =
      g (shortestRotation (a : Amb n) (normalizeChord δ (a, b)) v)
    rw [normalizeChord_equivariant, rotation_equivariant]

end

end SigmaModel.Bg
