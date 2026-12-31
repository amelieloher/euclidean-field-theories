module

public import SigmaModel.Proofs.Compact.Quartic.Normalized
public import SigmaModel.Proofs.Compact.Quartic.Calculus
import SigmaModel.Proofs.Drift.Ward.Jets
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FunProp

/-! Cancellation at aligned fields for CompactQuarticJets (P2:L1021). -/

@[expose] public section

namespace SigmaModel.CompactQuartic

open Compact Filter Set
open scoped Topology

noncomputable section

variable {R n : ℕ} [NeZero R]

abbrev Field (R n : ℕ) := Site R R → Amb n

def aligned (e : Sph n) : Field R n := fun _ => e

omit [NeZero R] in
theorem aligned_mem_chart (e : Sph n) {τ : ℝ} (hτ : 0 < τ) :
    (fun _ : Site R R => e) ∈ chart τ := by
  intro b
  simpa [chord] using hτ

def tangentProjection (e : Sph n) : Amb n →L[ℝ] Amb n :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ (e : Amb n)).smulRight (e : Amb n)

theorem tangentProjection_apply (e : Sph n) (v : Amb n) :
    tangentProjection e v = v - inner ℝ (e : Amb n) v • (e : Amb n) := by
  simp [tangentProjection]

theorem tangentProjection_mem (e : Sph n) (v : Amb n) :
    tangentProjection e v ∈ Bg.SpinTangent e := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simp [tangentProjection_apply, inner_sub_right, inner_smul_right]

theorem tangentProjection_self (e : Sph n) : tangentProjection e e = 0 := by
  simp [tangentProjection_apply]

theorem tangentProjection_tangent (e : Sph n) (v : Bg.SpinTangent e) :
    tangentProjection e v = (v : Amb n) := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  simp [tangentProjection_apply, h]

def fieldProjection (e : Sph n) : Field R n →L[ℝ] Field R n :=
  ContinuousLinearMap.pi fun x => (tangentProjection e).comp (ContinuousLinearMap.proj x)

def poleFunction (U : Config (Site R R) n → ℝ) (e : Sph n) : Field R n → ℝ :=
  fun z => normalizedExtension U (aligned e + fieldProjection e z)

theorem poleFunction_smooth {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hτ : 0 < τ) (e : Sph n) : ContDiffAt ℝ (⊤ : ℕ∞) (poleFunction U e) 0 := by
  unfold poleFunction
  apply ContDiffAt.comp (f := fun z : Field R n => aligned e + fieldProjection e z) 0
    (g := normalizedExtension U)
  · rw [map_zero, add_zero]
    exact smooth_at_config hU (aligned_mem_chart e hτ)
  · exact contDiffAt_const.add (fieldProjection (R := R) e).contDiff.contDiffAt

theorem poleFunction_jet (U : Config (Site R R) n → ℝ) (e : Sph n)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) (normalizedExtension U) (aligned e)) (m : ℕ) :
    iteratedFDeriv ℝ m (poleFunction U e) 0 =
      (iteratedFDeriv ℝ m (normalizedExtension U) (aligned e)).compContinuousLinearMap
        (fun _ => fieldProjection e) := by
  let f := fun z : Field R n => normalizedExtension U (aligned e + z)
  have hf : ContDiffAt ℝ m f (fieldProjection e 0) := by
    simp only [map_zero]
    change ContDiffAt ℝ m (normalizedExtension U ∘ fun z : Field R n => aligned e + z) 0
    apply ContDiffAt.comp (f := fun z : Field R n => aligned e + z) 0
    · simpa only [add_zero] using h.of_le (show (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
    · exact contDiffAt_const.add contDiffAt_id
  change iteratedFDeriv ℝ m (f ∘ fieldProjection e) 0 = _
  rw [DriftWard.iterated_linear_precomp _ hf, map_zero]
  simp [f, iteratedFDeriv_comp_add_left]

theorem poleFunction_even {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hτ : 0 < τ) (e : Sph n)
    (hU : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q) :
    (fun z => poleFunction U e (-z)) =ᶠ[𝓝 0] poleFunction U e := by
  let g := (ℝ ∙ (e : Amb n)).reflection
  let w : Field R n → Field R n := fun z => aligned e + fieldProjection e z
  have hw : Continuous w := continuous_const.add (fieldProjection e).continuous
  have hw0 : w 0 = aligned e := by simp [w]
  have hmem : ∀ᶠ z in 𝓝 0, w z ∈ ambientChart (chart τ) :=
    hw.continuousAt.preimage_mem_nhds ((chart_open τ).mem_nhds
      (hw0 ▸ coe_mem_ambient (aligned_mem_chart e hτ)))
  filter_upwards [hmem] with z hz
  obtain ⟨hz0, hq⟩ := hz
  have he : g e = (e : Amb n) :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  have hwneg (x : Site R R) : w (-z) x = g (w z x) := by
    have hp : g (tangentProjection e (z x)) = -tangentProjection e (z x) :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
        (tangentProjection_mem e (z x))
    change (e : Amb n) + tangentProjection e ((-z) x) =
      g ((e : Amb n) + tangentProjection e (z x))
    rw [Pi.neg_apply, map_neg, map_add, he, hp]
  have hzneg (x : Site R R) : w (-z) x ≠ 0 := by
    rw [hwneg]
    exact fun h => hz0 x (g.injective (h.trans g.map_zero.symm))
  change normalizedExtension U (w (-z)) = normalizedExtension U (w z)
  unfold normalizedExtension
  rw [dite_eq_left hzneg, dite_eq_left hz0]
  have hrot : (fun x => unitSpin (w (-z) x) (hzneg x)) =
      rotConfig g (fun x => unitSpin (w z x) (hz0 x)) := by
    funext x
    apply Subtype.ext
    change hat (w (-z) x) = g (hat (w z x))
    rw [hwneg]
    simp [hat]
  rw [hrot, hU g _ hq]

def poleCoordinates (e : Sph n) (p : Field R n) : Field R n :=
  fun x => (inner ℝ (e : Amb n) (p x))⁻¹ • p x - (e : Amb n)

omit [NeZero R] in
theorem poleCoordinates_zero (e : Sph n) : poleCoordinates e (aligned e : Field R n) = 0 := by
  funext x
  simp [poleCoordinates, aligned]

theorem poleCoordinates_smooth (e : Sph n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (poleCoordinates e) (aligned e : Field R n) := by
  apply contDiffAt_pi.mpr
  intro x
  apply ContDiffAt.sub _ contDiffAt_const
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Field R n => inner ℝ (e : Amb n) (p x))
      (aligned e) := by
    let L : Field R n →L[ℝ] ℝ := (innerSL ℝ (e : Amb n)).comp
      (ContinuousLinearMap.proj x)
    exact L.contDiff.contDiffAt
  let L : Field R n →L[ℝ] Amb n := ContinuousLinearMap.proj x
  exact (h.inv (by simp [aligned])).smul L.contDiff.contDiffAt

theorem pole_comp (U : Config (Site R R) n → ℝ) (e : Sph n) :
    poleFunction U e ∘ poleCoordinates e =ᶠ[𝓝 (aligned e : Field R n)]
      normalizedExtension U := by
  have hpos (x : Site R R) : ∀ᶠ p : Field R n in 𝓝 (aligned e),
      0 < inner ℝ (e : Amb n) (p x) := by
    have hc : Continuous fun p : Field R n => inner ℝ (e : Amb n) (p x) :=
      (innerSL ℝ (e : Amb n)).continuous.comp (continuous_apply x)
    apply hc.continuousAt.eventually (p := fun t : ℝ => 0 < t)
    change ∀ᶠ y : ℝ in 𝓝 (inner ℝ (e : Amb n) (aligned e x)), y ∈ Ioi 0
    simp only [aligned, real_inner_self_eq_norm_sq, spin_norm, one_pow]
    exact isOpen_Ioi.mem_nhds zero_lt_one
  filter_upwards [Filter.eventually_all.mpr hpos] with p hp
  have hw : aligned e + fieldProjection e (poleCoordinates e p) =
      fun x => (inner ℝ (e : Amb n) (p x))⁻¹ • p x := by
    funext x
    change (e : Amb n) + tangentProjection e (poleCoordinates e p x) = _
    rw [poleCoordinates, map_sub, tangentProjection_self, sub_zero, map_smul,
      tangentProjection_apply, smul_sub, smul_smul, inv_mul_cancel₀ (hp x).ne', one_smul]
    abel
  change normalizedExtension U (aligned e + fieldProjection e (poleCoordinates e p)) =
    normalizedExtension U p
  rw [hw, normalizedExtension_pos_scale U p _ (fun x => inv_pos.mpr (hp x))]

theorem aligned_flat_of_pole (U : Config (Site R R) n → ℝ) (e : Sph n)
    (h : ContDiffAt ℝ (⊤ : ℕ∞) (poleFunction U e) 0) {m : ℕ} (hm : 0 < m)
    (hz : ∀ j, 1 ≤ j → j ≤ m → iteratedFDeriv ℝ j (poleFunction U e) 0 = 0) :
    iteratedFDeriv ℝ m (normalizedExtension U) (aligned e) = 0 := by
  rw [← ((pole_comp U e).iteratedFDeriv ℝ m).eq_of_nhds]
  apply flat_comp hm
  · rw [poleCoordinates_zero]
    exact h.of_le (by simp)
  · exact (poleCoordinates_smooth e).of_le (by simp)
  · simpa only [poleCoordinates_zero] using hz

theorem aligned_gradient_zero {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    (hτ : 0 < τ) (e : Sph n) :
    fderiv ℝ (normalizedExtension U) (aligned e) = 0 := by
  have hs := poleFunction_smooth hU hτ e
  have ho := DriftWard.iterated_even_eq_zero (j := 1) (hs.of_le (by simp))
    (poleFunction_even hτ e hInv) (by decide)
  have he := aligned_flat_of_pole U e hs (m := 1) (by decide) (by
    intro j h1 h2
    interval_cases j
    exact ho)
  ext v
  have h := DFunLike.congr_fun he (fun _ => v)
  simpa [iteratedFDeriv_one_apply] using h

theorem gradient_constant_field {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    (hτ : 0 < τ) (v : Amb n) (hv : v ≠ 0) :
    fderiv ℝ (normalizedExtension U) (fun _ : Site R R => v) = 0 := by
  let e := unitSpin v hv
  let L : Field R n →L[ℝ] Field R n := ‖v‖⁻¹ • ContinuousLinearMap.id ℝ _
  let p : Field R n := fun _ => v
  have he : L p = aligned e := rfl
  have heq : normalizedExtension U ∘ L = normalizedExtension U := by
    funext q
    exact normalizedExtension_pos_scale U q (fun _ => ‖v‖⁻¹)
      (fun _ => inv_pos.mpr (norm_pos_iff.mpr hv))
  have hs : DifferentiableAt ℝ (normalizedExtension U) (L p) := by
    rw [he]
    exact (smooth_at_config hU (aligned_mem_chart e hτ)).differentiableAt (by simp)
  change fderiv ℝ (normalizedExtension U) p = 0
  rw [← heq, fderiv_comp p hs L.differentiableAt, he,
    aligned_gradient_zero hU hInv hτ e, ContinuousLinearMap.zero_comp]

theorem hessian_constant_slot {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    (hτ : 0 < τ) (e : Sph n) (v : Amb n) (w : Field R n) :
    iteratedFDeriv ℝ 2 (normalizedExtension U) (aligned e) ![fun _ => v, w] = 0 := by
  let L : Amb n →L[ℝ] Field R n :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hnear : (fderiv ℝ (normalizedExtension U) ∘ L) =ᶠ[𝓝 (e : Amb n)]
      (fun _ => 0) := by
    filter_upwards [isOpen_ne.mem_nhds (spin_ne_zero e)] with a ha
    exact gradient_constant_field hU hInv hτ a ha
  have hs : DifferentiableAt ℝ (fderiv ℝ (normalizedExtension U)) (L e) :=
    ((smooth_at_config hU (aligned_mem_chart e hτ)).fderiv_right
      (m := 1) (by simp)).differentiableAt (by norm_num)
  have h := hnear.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hs L.differentiableAt, L.fderiv] at h
  simp only [fderiv_fun_const] at h
  have hv := DFunLike.congr_fun (DFunLike.congr_fun h v) w
  rw [iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (normalizedExtension U)) (aligned e) (fun _ => v) w = 0
  exact hv

theorem aligned_flat_of_tangent {τ : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension U) (ambientChart (chart τ)))
    (hInv : ∀ g : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, U (rotConfig g q) = U q)
    (hτ : 0 < τ)
    (h₂ : ∀ (e : Sph n) (x y : Site R R) (v w : Bg.SpinTangent e),
      jet U (fun _ => e) ![x,y] ![(v : Amb n), (w : Amb n)] = 0)
    (e : Sph n) (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 3) :
    iteratedFDeriv ℝ m (normalizedExtension U) (aligned e) = 0 := by
  have hs := poleFunction_smooth hU hτ e
  have hodd (k : ℕ) (hk : Odd k) :=
    DriftWard.iterated_even_eq_zero (j := k) (hs.of_le (by simp))
      (poleFunction_even hτ e hInv) hk
  have he₂ : iteratedFDeriv ℝ 2 (poleFunction U e) 0 = 0 := by
    rw [poleFunction_jet U e (smooth_at_config hU (aligned_mem_chart e hτ))]
    ext v
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    let w (i : Fin 2) (x : Site R R) : Bg.SpinTangent e :=
      ⟨tangentProjection e (v i x), tangentProjection_mem e _⟩
    have hsplit (i : Fin 2) : fieldProjection e (v i) =
        ∑ x, Pi.single x (w i x : Amb n) := by
      funext x
      rw [Finset.sum_apply, Finset.sum_pi_single]
      simp [fieldProjection, w]
    simp only [hsplit, ContinuousMultilinearMap.map_sum]
    apply Finset.sum_eq_zero
    intro I _
    have hI := h₂ e (I 0) (I 1) (w 0 (I 0)) (w 1 (I 1))
    unfold jet at hI
    have hargs : (fun j => Pi.single (![I 0, I 1] j)
        (![↑(w 0 (I 0)), ↑(w 1 (I 1))] j : Amb n)) =
        fun i => (Pi.single (I i) (w i (I i) : Amb n) : Field R n) := by
      funext i
      fin_cases i <;> rfl
    rw [hargs] at hI
    exact hI
  apply aligned_flat_of_pole U e hs hm
  intro j hj hj'
  have hj3 : j ≤ 3 := hj'.trans hm'
  interval_cases j
  · exact hodd 1 (by decide)
  · exact he₂
  · exact hodd 3 (by decide)

end

end SigmaModel.CompactQuartic




