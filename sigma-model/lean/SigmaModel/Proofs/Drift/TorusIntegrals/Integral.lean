module

public import SigmaModel.Proofs.Drift.TorusIntegrals.Phase
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Localized partition integral for `DriftTorusIntegrals`

Change of variables and removal of the cutoff tail at L2458–L2463.
-/

public section

open MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace SigmaModel.DriftTorus

noncomputable section

variable {s : ℕ} [NeZero s] {n : ℕ} (o : Site s s) (e : Sph n)

@[expose] def scaledCutoff (f : (Site s s → Amb n) → ℝ) (δ t : ℝ) (u : PinnedField o e) : ℝ :=
  let v := pinnedGraph o e (√t • u)
  f v * localCutoff o δ v

theorem scaledCutoff_continuous (f : (Site s s → Amb n) → ℝ) (hf : Continuous f) (δ t : ℝ) :
    Continuous (scaledCutoff o e f δ t) := by
  have hs : Continuous (fun u : PinnedField o e => √t • u) :=
    (show Continuous (id : PinnedField o e → PinnedField o e) from continuous_id).const_smul (√t)
  exact (hf.mul (localCutoff_smooth o δ).continuous).comp
    ((continuous_pinnedGraph o e).comp hs)

theorem scaledCutoff_small (f : (Site s s → Amb n) → ℝ) {δ t : ℝ} (u : PinnedField o e)
    (hδ : 0 < δ) (ht : 0 < t) (h : scaledCutoff o e f δ t u ≠ 0) :
    t * ‖u‖^2 < δ := by
  have hD := pinned_lt_of_localCutoff_ne_zero o hδ (pinnedGraph o e (√t • u))
    (fun hz => h (by simp only [scaledCutoff, hz, mul_zero]))
  have hl := graph_pinnedSq_lower o e (√t • u)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le] at hl
  exact hl.trans_lt hD

theorem scaledCutoff_range {U : Config (Site s s) n → ℝ → ℝ} {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff U χ) {f : (Site s s → Amb n) → ℝ}
    (hf : ∀ q, χ q = f (fun x => (q x : Amb n))) {δ t : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (ht : 0 < t) (u : PinnedField o e) :
    0 ≤ scaledCutoff o e f δ t u ∧ scaledCutoff o e f δ t u ≤ 1 := by
  by_cases h : scaledCutoff o e f δ t u = 0
  · simp [h]
  have hu := scaledCutoff_small o e f u hδ ht h
  let z := √t • u
  have hzsq : ‖z‖^2 = t * ‖u‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [hzsq, hu, hδ', norm_nonneg z]
  let q := pinnedGraphSpin o e z hz
  have hm := hχ.2.1 q
  have hb := localCutoff_mem o δ (pinnedGraph o e z)
  change 0 ≤ f (fun x => (q x : Amb n)) * _ ∧ f (fun x => (q x : Amb n)) * _ ≤ 1
  rw [← hf]
  exact ⟨mul_nonneg hm.1 hb.1, (mul_le_of_le_one_left hb.1 hm.2).trans hb.2⟩

theorem scaledCutoff_inner {U : Config (Site s s) n → ℝ → ℝ} {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff U χ) {f : (Site s s → Amb n) → ℝ}
    (hf : ∀ q, χ q = f (fun x => (q x : Amb n))) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/16) :
    ∃ r : ℝ, 0 < r ∧ ∀ t u, 0 < t → t * ‖u‖^2 ≤ r^2 → scaledCutoff o e f δ t u = 1 := by
  obtain ⟨r₀, hr₀, h₀⟩ := hχ.2.2.2.1
  let N := Fintype.card (Site s s)
  let R := min δ r₀ / (8 * (1 + N : ℝ))
  have hden' : 0 < 8 * (1 + (N : ℝ)) := by positivity
  have hR : 0 < R := div_pos (lt_min hδ hr₀) hden'
  refine ⟨√R, Real.sqrt_pos_of_pos hR, fun t u ht hu => ?_⟩
  rw [Real.sq_sqrt hR.le] at hu
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hden : 1 ≤ 8 * (1 + (N : ℝ)) := by linarith only [hN]
  have hR' : R ≤ δ := (div_le_self (lt_min hδ hr₀).le hden).trans (min_le_left _ _)
  let z := √t • u
  have hzsq : ‖z‖^2 = t * ‖u‖^2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ht.le]
  have hz : ‖z‖ ≤ 1 := by nlinarith only [hzsq, hu, hR', hδ', norm_nonneg z]
  let q := pinnedGraphSpin o e z hz
  have hb : 2 * (N : ℝ) * R ≤ min δ r₀ / 4 := by
    dsimp only [R]
    rw [← mul_div_assoc, div_le_div_iff₀ hden' (by norm_num : (0 : ℝ) < 4)]
    nlinarith only [(lt_min hδ hr₀).le]
  have hD := (graph_pinnedSq_upper o e z hz).trans
    ((mul_le_mul_of_nonneg_left (hzsq.trans_le hu) (by positivity)).trans hb)
  have hreal : driftAlignmentSq q ≤ pinnedSq o (pinnedGraph o e z) := alignment_le_pinned o q
  have hχq : f (pinnedGraph o e z) = 1 :=
    (hf q).symm.trans (h₀ q (hreal.trans_lt (hD.trans_lt (by
      have hmin := min_le_right δ r₀
      linarith))))
  have hloc := localCutoff_one o hδ (pinnedGraph o e z)
    (hD.trans (by linarith [min_le_left δ r₀]))
  change f (pinnedGraph o e z) * localCutoff o δ (pinnedGraph o e z) = 1
  rw [hχq, hloc, mul_one]

private def insertAmbient (v : FreeSites o → Amb n) : Site s s → Amb n :=
  fun x => if h : x ≠ o then v ⟨x,h⟩ else (e : Amb n)

omit [NeZero s] in
private theorem continuous_insertAmbient : Continuous (insertAmbient o e) := by
  refine continuous_pi fun x => ?_
  by_cases h : x ≠ o
  · simp only [insertAmbient, dite_eq_left h]
    exact continuous_apply (⟨x,h⟩ : FreeSites o)
  · simp only [insertAmbient, dite_eq_right h]
    exact continuous_const

omit [NeZero s] in
private theorem insertAmbient_eq (q : Config (FreeSites o) n) :
    insertAmbient o e (fun x => (q x : Amb n)) = (fun x => (insertPin o e q x : Amb n)) := by
  funext x
  by_cases h : x ≠ o <;> simp [insertAmbient, insertPin, h]

omit [NeZero s] in
private theorem insertAmbient_graph (z : PinnedField o e) :
    insertAmbient o e (fun x => Bg.spinGraphChart e (z x)) = pinnedGraph o e z := by
  funext x
  by_cases h : x ≠ o
  · simp [insertAmbient, pinnedGraph, extendTangent, h]
  · obtain rfl : x = o := by simpa using h
    simp [insertAmbient]

theorem localized_partition {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (a : PolyCoef) {σ : ℕ → ℕ → ℝ} {C : ℝ} (ha : CoefBound a σ C)
    (hn : 0 < n) {χ : Config (Site s s) n → ℝ}
    (hχ : IsDriftCutoff (driftFormalEnergy (Periods.square s s) Finset.univ κ a) χ)
    (f : (Site s s → Amb n) → ℝ) (hf : Continuous f)
    (hfχ : ∀ q, χ q = f (fun x => (q x : Amb n))) {δ t : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/16) (ht : 0 < t) (ht' : t ≤ 1/16) :
    let U := driftFormalEnergy (n := n) (Periods.square s s) Finset.univ κ a
    driftPartition U (fun q => χ q * localCutoff o δ (fun x => (q x : Amb n))) t =
      t ^ ((Module.finrank ℝ (PinnedField o e) : ℝ) / 2) *
        (chartMass (FreeSites o) n * ∫ u : PinnedField o e,
          scaledCutoff o e f δ t u * Real.exp (scaledExponent (phase o e κ a) t u)) := by
  intro U
  let T := Periods.square s s
  let G (q : Site s s → Amb n) :=
    (f q * localCutoff o δ q) * Real.exp (-ambientEnergy T Finset.univ κ a t q / t)
  let W := driftPartitionWeight U (fun q => χ q * localCutoff o δ (fun x => (q x : Amb n))) t
  have hG : Continuous G := (hf.mul (localCutoff_smooth o δ).continuous).mul
    (((continuous_ambientEnergy T Finset.univ κ a t).neg.div_const t).rexp)
  have hGW (q : Config (Site s s) n) : G (fun x => (q x : Amb n)) = W q := by
    have he : ambientEnergy T Finset.univ κ a t (fun x => (q x : Amb n)) = U q t :=
      ambientEnergy_eq T Finset.univ κ a ha q t
    simp only [G, W, driftPartitionWeight, ← hfχ, he]
  have hW : Continuous W := continuous_localizedWeight hχ o δ t
    (continuous_energy T Finset.univ κ a ha t)
  have hrot (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site s s) n) :
      W (rotConfig g q) = W q := by
    have he : U (rotConfig g q) t = U q t := energy_rotate T Finset.univ κ a ha g q t
    simp only [W, driftPartitionWeight, he, hχ.2.2.1]
    simp only [localCutoff, pinnedSq, rotConfig, rotSpin, ← map_sub, g.norm_map]
  have hS (q : Config (FreeSites o) n)
      (h : ∃ i, inner ℝ (e : Amb n) (q i : Amb n) ≤ 0) :
      (G ∘ insertAmbient o e) (fun i => (q i : Amb n)) = 0 := by
    obtain ⟨i, hi⟩ := h
    rw [Function.comp_apply, insertAmbient_eq]
    have hp : (insertPin o e q o : Amb n) = e := by simp [insertPin]
    have hq : (insertPin o e q i.val : Amb n) = q i := by
      simp [insertPin, i.property]
    let z := fun x => (insertPin o e q x : Amb n)
    have hD : localCutoff o δ z = 0 := by
      by_contra hnz
      have hlt := pinned_lt_of_localCutoff_ne_zero o hδ z hnz
      have hd := (chord_sq_le_pinned o z i.val).trans_lt (hlt.trans_le hδ')
      change ‖(insertPin o e q i.val : Amb n) - insertPin o e q o‖^2 < 1/16 at hd
      rw [hp, hq] at hd
      exact hi.not_gt (graph_hemisphere_of_close (hd.trans (by norm_num)))
    change G z = 0
    simp only [G, hD, mul_zero, zero_mul]
  change (∫ q, W q ∂productUnif (Site s s) n) = _
  rw [integral_pin hn o e hW hrot]
  simp_rw [← hGW, ← insertAmbient_eq]
  change (∫ q, (G ∘ insertAmbient o e) (fun i => (q i : Amb n))
    ∂productUnif (FreeSites o) n) = _
  rw [integral_graph_chart hn e (hG.comp (continuous_insertAmbient o e)) hS]
  simp_rw [Function.comp_apply, insertAmbient_graph]
  let J (z : PinnedField o e) := (∏ x : FreeSites o, chartDensity e (z x)) * G (pinnedGraph o e z)
  have hsc := Measure.integral_comp_smul_of_nonneg (volume : Measure (PinnedField o e)) J
    (√t) (hR := Real.sqrt_nonneg _)
  have hsc' : (∫ z, J z) = t ^ ((Module.finrank ℝ (PinnedField o e) : ℝ) / 2) *
      ∫ u : PinnedField o e, J (√t • u) := by
    let d := Module.finrank ℝ (PinnedField o e)
    have hpow : √t ^ d = t ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]
      congr 1
      ring
    change _ = t ^ ((d : ℝ)/2) * _
    change (∫ u, J (√t • u)) = (√t ^ d)⁻¹ * ∫ z, J z at hsc
    rw [hsc, ← hpow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Real.sqrt_pos_of_pos ht).ne'),
      one_mul]
  change chartMass (FreeSites o) n * (∫ z, J z) = _
  rw [hsc', mul_left_comm]
  congr 2
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  by_cases h : scaledCutoff o e f δ t u = 0
  · have h' : f (pinnedGraph o e (√t • u)) *
        localCutoff o δ (pinnedGraph o e (√t • u)) = 0 := h
    simp only [h, J, G, h', zero_mul, mul_zero]
  · have hsmall := scaledCutoff_small o e f u hδ ht h
    have htiny : t * laplaceScale u ^ 2 ≤ 1/4 := by
      unfold laplaceScale
      nlinarith only [hsmall, ht', hδ', mul_nonneg ht.le (sq_nonneg (‖u‖ - 1))]
    obtain ⟨hz, hval, hjac, _⟩ := scaled_phase_value o e κ hκ a ha u ht htiny
    let q := pinnedGraphSpin o e (√t • u) hz
    change J (√t • u) = scaledCutoff o e f δ t u * Real.exp (scaledExponent _ t u)
    rw [hval, Real.exp_add, hjac]
    have he := ambientEnergy_eq T Finset.univ κ a ha q t
    change ambientEnergy T Finset.univ κ a t (pinnedGraph o e (√t • u)) = U q t at he
    simp only [J, G, scaledCutoff, he]
    ac_rfl

end

end SigmaModel.DriftTorus
