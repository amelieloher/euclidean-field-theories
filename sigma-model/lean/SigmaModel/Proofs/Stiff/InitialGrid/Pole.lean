module

public import SigmaModel.Proofs.Compact.Quartic.Alignment
import SigmaModel.Proofs.Step.Orbit.HessianCovariance
import SigmaModel.Proofs.Drift.Ward.Jets
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Invariant functions of spins at aligned configurations

For CompactInitialGrid (P2:L2817, L2895, L2993). A smooth rotation-invariant function of the
spins on the chart has a scalar Hessian at the aligned configurations, the Hessian inherits the
site symmetries of the function, and the ambient derivatives at unnormalized fields are bounded by
the jets on the sphere.
-/

public section

open SigmaModel.Compact SigmaModel.CompactQuartic Filter
open scoped Topology

namespace SigmaModel.CompactInitialGrid

variable {R n : ℕ} [NeZero R]

/-- Smoothness on the chart and invariance under common rotations. -/
structure Invariant (τ : ℝ) (F : Config (Site R R) n → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ))
  rot : ∀ a : Amb n ≃ₗᵢ[ℝ] Amb n, ∀ q ∈ chart τ, F (rotConfig a q) = F q

variable {τ : ℝ} {F : Config (Site R R) n → ℝ}

theorem aligned_nhds (hτ : 0 < τ) (e : Sph n) :
    ambientChart (chart τ) ∈ 𝓝 (aligned e : Field R n) :=
  (chart_open τ).mem_nhds (coe_mem_ambient (aligned_mem_chart e hτ))

theorem ext_rot (h : Invariant τ F) (g : Amb n ≃ₗᵢ[ℝ] Amb n) {p : Field R n}
    (hp : p ∈ ambientChart (chart τ)) :
    normalizedExtension F (fun x => g (p x)) = normalizedExtension F p := by
  obtain ⟨h0, hq⟩ := hp
  have h1 : ∀ x, g (p x) ≠ 0 := fun x hx => h0 x (g.injective (hx.trans g.map_zero.symm))
  unfold normalizedExtension
  rw [dite_eq_left h1, dite_eq_left h0]
  have he : (fun x => unitSpin (g (p x)) (h1 x)) =
      rotConfig g (fun x => unitSpin (p x) (h0 x)) := by
    funext x
    apply Subtype.ext
    change hat (g (p x)) = g (hat (p x))
    simp [hat]
  rw [he, h.rot g _ hq]

/-- A linear change of the field which keeps the extension near a point keeps its second
derivative there. -/
private theorem second_linear (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F)
      (ambientChart (chart τ))) (hτ : 0 < τ) (L : Field R n →L[ℝ] Field R n) (e e' : Sph n)
    (hL : L (aligned e) = aligned e')
    (heq : ∀ p ∈ ambientChart (chart (R := R) τ),
      normalizedExtension F (L p) = normalizedExtension F p)
    (a b : Field R n) :
    iteratedFDeriv ℝ 2 (normalizedExtension F) (aligned e') ![L a, L b] =
      iteratedFDeriv ℝ 2 (normalizedExtension F) (aligned e) ![a, b] := by
  have hev : (normalizedExtension F ∘ L) =ᶠ[𝓝 (aligned e : Field R n)]
      normalizedExtension F := by
    filter_upwards [aligned_nhds hτ e] with p hp
    exact heq p hp
  have hs : ContDiffAt ℝ 2 (normalizedExtension F) (L (aligned e)) := by
    rw [hL]
    exact (smooth_at_config hF (aligned_mem_chart e' hτ)).of_le (by simp)
  have h := DriftWard.iterated_linear_precomp L hs
  rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds, hL] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem jet_two (q : Config (Site R R) n) (x y : Site R R) (v w : Amb n) :
    jet F q ![x, y] ![v, w] = iteratedFDeriv ℝ 2 (normalizedExtension F)
      (fun z => (q z : Amb n)) ![Pi.single x v, Pi.single y w] := by
  unfold jet
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem rot_bilinear (h : Invariant τ F) (hτ : 0 < τ) (g : Amb n ≃ₗᵢ[ℝ] Amb n)
    (e : Sph n) (x y : Site R R) (v w : Amb n) :
    jet F (fun _ => rotSpin g e) ![x, y] ![g v, g w] = jet F (fun _ => e) ![x, y] ![v, w] := by
  let L : Field R n →L[ℝ] Field R n := ContinuousLinearMap.pi fun z =>
    (g.toContinuousLinearEquiv : Amb n →L[ℝ] Amb n).comp (ContinuousLinearMap.proj z)
  have hs (z : Site R R) (u : Amb n) : (Pi.single z (g u) : Field R n) = L (Pi.single z u) := by
    funext t
    change _ = g ((Pi.single z u : Field R n) t)
    by_cases ht : t = z
    · subst ht
      simp
    · simp [ht]
  rw [jet_two, jet_two, hs, hs]
  exact second_linear h.smooth hτ L e (rotSpin g e) rfl (fun p hp => ext_rot h g hp) _ _

/-- The first coordinate pole and a unit tangent at it. -/
private theorem exists_pole_tangent (hn : 2 ≤ n) :
    ∃ (e : Sph n) (u : Amb n), ‖u‖ = 1 ∧ inner ℝ (e : Amb n) u = 0 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine ⟨⟨EuclideanSpace.single a (1 : ℝ), by simp⟩, EuclideanSpace.single b (1 : ℝ),
    by simp, ?_⟩
  simp [EuclideanSpace.inner_single_left, hab]

theorem exists_scalarHessian (hn : 2 ≤ n) (hτ : 0 < τ) (h : Invariant τ F) :
    ∃ K : Matrix (Site R R) (Site R R) ℝ, IsScalarHessian F K := by
  obtain ⟨e₀, u₀, hu₀, he₀⟩ := exists_pole_tangent hn
  refine ⟨fun x y => jet F (fun _ => e₀) ![x, y] ![u₀, u₀], fun e x y v w => ?_⟩
  set c := jet F (fun _ => e₀) ![x, y] ![u₀, u₀]
  let H := fderiv ℝ (fderiv ℝ (normalizedExtension F)) (aligned e : Field R n)
  let B : Amb n →ₗ[ℝ] Amb n →ₗ[ℝ] ℝ :=
    (ContinuousLinearMap.toLinearMap₁₂ H).compl₁₂
      (LinearMap.single ℝ (fun _ : Site R R => Amb n) x)
      (LinearMap.single ℝ (fun _ : Site R R => Amb n) y)
  have hB (a b : Amb n) : B a b = jet F (fun _ => e) ![x, y] ![a, b] := by
    rw [jet_two, iteratedFDeriv_two_apply]
    rfl
  have hinv (g : Amb n ≃ₗᵢ[ℝ] Amb n) (hg : g (e : Amb n) = e) (a b : Amb n) :
      B (g a) (g b) = B a b := by
    have he : rotSpin g e = e := Subtype.ext hg
    rw [hB, hB]
    have := rot_bilinear h hτ g e x y a b
    rwa [he] at this
  have hunit (a : Amb n) (ha : ‖a‖ = 1) (hea : inner ℝ (e : Amb n) a = 0) : B a a = c := by
    let g : Amb n ≃ₗᵢ[ℝ] Amb n := (ℝ ∙ ((e : Amb n) - e₀))ᗮ.reflection
    have hge : g e = (e₀ : Amb n) := Submodule.reflection_sub (by simp)
    have hga : ‖g a‖ = 1 := by rw [g.norm_map, ha]
    have hge0 : inner ℝ (e₀ : Amb n) (g a) = 0 := by rw [← hge, g.inner_map_map, hea]
    let k : Amb n ≃ₗᵢ[ℝ] Amb n := (ℝ ∙ (g a - u₀))ᗮ.reflection
    have hka : k (g a) = u₀ := Submodule.reflection_sub (hga.trans hu₀.symm)
    have hke : k (e₀ : Amb n) = e₀ := by
      apply Submodule.reflection_mem_subspace_eq_self
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_left, real_inner_comm (e₀ : Amb n) (g a), real_inner_comm (e₀ : Amb n) u₀,
        hge0, he₀, sub_zero]
    have h1 := rot_bilinear h hτ (g.trans k) e x y a a
    have he : rotSpin (g.trans k) e = e₀ := by
      apply Subtype.ext
      change k (g e) = e₀
      rw [hge, hke]
    rw [he] at h1
    change jet F (fun _ => e₀) ![x, y] ![k (g a), k (g a)] = _ at h1
    rw [hka] at h1
    rw [hB, ← h1]
  have hdiag (a : Amb n) (hea : inner ℝ (e : Amb n) a = 0) : B a a = c * inner ℝ a a := by
    by_cases ha : a = 0
    · simp [ha]
    have hn0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have h1 : ‖‖a‖⁻¹ • a‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
    have h2 := hunit _ h1 (by rw [inner_smul_right, hea, mul_zero])
    have h3 : a = ‖a‖ • (‖a‖⁻¹ • a) := by rw [smul_smul, mul_inv_cancel₀ hn0, one_smul]
    calc B a a = B (‖a‖ • (‖a‖⁻¹ • a)) (‖a‖ • (‖a‖⁻¹ • a)) := by rw [← h3]
      _ = ‖a‖ * (‖a‖ * B (‖a‖⁻¹ • a) (‖a‖⁻¹ • a)) := by
        rw [LinearMap.map_smul₂, map_smul, smul_eq_mul, smul_eq_mul]
      _ = c * inner ℝ a a := by
        rw [h2, real_inner_self_eq_norm_sq]
        ring
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hsym := Orbit.pole_invariant_bilinear_symmetric e B hinv v w hv hw
  have hsum := hdiag ((v : Amb n) + w) (by rw [inner_add_right, hv, hw, add_zero])
  simp only [map_add, LinearMap.add_apply] at hsum
  rw [hdiag v hv, hdiag w hw, real_inner_add_add_self] at hsum
  rw [← hB]
  change B v w = c * inner ℝ (v : Amb n) (w : Amb n)
  linear_combination (1 / 2 : ℝ) * hsum + (1 / 2 : ℝ) * hsym

/-- The scalar Hessian has the site symmetries of the function. -/
theorem scalarHessian_equivariant (hn : 2 ≤ n) (hτ : 0 < τ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsScalarHessian F K)
    (σ : Site R R ≃ Site R R) (hσ : ∀ q ∈ chart τ, F (fun z => q (σ z)) = F q)
    (x y : Site R R) : K (σ x) (σ y) = K x y := by
  obtain ⟨e, u, hu, he⟩ := exists_pole_tangent hn
  let t : Bg.SpinTangent e := ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he⟩
  have hone : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hentry (a b : Site R R) : jet F (fun _ => e) ![a, b] ![u, u] = K a b := by
    have := hK e a b t t
    change _ = K a b * inner ℝ u u at this
    rwa [hone, mul_one] at this
  let L : Field R n →L[ℝ] Field R n :=
    ContinuousLinearMap.pi fun z => ContinuousLinearMap.proj (σ z)
  have hL (a : Site R R) : L (Pi.single (σ a) u) = Pi.single a u := by
    funext z
    change (Pi.single (σ a) u : Field R n) (σ z) = _
    by_cases hz : z = a
    · subst hz
      simp
    · simp [hz]
  have heq (p : Field R n) (hp : p ∈ ambientChart (chart (R := R) τ)) :
      normalizedExtension F (L p) = normalizedExtension F p := by
    obtain ⟨h0, hq⟩ := hp
    unfold normalizedExtension
    rw [dite_eq_left (show ∀ z, L p z ≠ 0 from fun z => h0 (σ z)), dite_eq_left h0]
    exact hσ _ hq
  have h := second_linear hF hτ L e e rfl heq (Pi.single (σ x) u) (Pi.single (σ y) u)
  rw [hL, hL] at h
  rw [← hentry, ← hentry, jet_two, jet_two]
  exact h.symm

/-- Ambient derivatives at a field with sites of length at least one are bounded by the jets at
the normalized configuration. -/
theorem abs_deriv_le_of_jets
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart τ)))
    {p : Field R n} (hp : p ∈ ambientChart (chart τ)) (h1 : ∀ x, 1 ≤ ‖p x‖)
    {m : ℕ} {β : ℝ} (I : Fin m → Site R R)
    (hb : ∀ q ∈ chart (R := R) τ, ∀ w : Fin m → Amb n, (∀ j, ‖w j‖ ≤ 1) → |jet F q I w| ≤ β)
    (w : Fin m → Amb n) (hw : ∀ j, ‖w j‖ ≤ 1) :
    |iteratedFDeriv ℝ m (normalizedExtension F) p (fun j => Pi.single (I j) (w j))| ≤ β := by
  obtain ⟨h0, hq⟩ := hp
  let q : Config (Site R R) n := fun x => unitSpin (p x) (h0 x)
  let c : Site R R → ℝ := fun x => ‖p x‖⁻¹
  have hc (x : Site R R) : 0 < c x := inv_pos.mpr (zero_lt_one.trans_le (h1 x))
  let S : Field R n →L[ℝ] Field R n :=
    ContinuousLinearMap.pi fun x => c x • ContinuousLinearMap.proj x
  have hSp : S p = fun x => (q x : Amb n) := rfl
  have hinv : normalizedExtension F ∘ S = normalizedExtension F := by
    funext v
    exact normalizedExtension_pos_scale F v c hc
  have hs : ContDiffAt ℝ m (normalizedExtension F) (S p) := by
    rw [hSp]
    exact (smooth_at_config hF hq).of_le (by simp)
  have h := DriftWard.iterated_linear_precomp S hs
  rw [hinv, hSp] at h
  have hS : (fun j => S (Pi.single (I j) (w j))) =
      fun j => Pi.single (I j) (c (I j) • w j) := by
    funext j x
    change c x • (Pi.single (I j) (w j) : Field R n) x = _
    by_cases hx : x = I j
    · subst hx
      simp
    · simp [hx]
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, hS]
  refine hb q hq _ fun j => ?_
  rw [norm_smul, Real.norm_of_nonneg (hc _).le]
  exact (mul_le_mul (inv_le_one_of_one_le₀ (h1 _)) (hw j) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

end SigmaModel.CompactInitialGrid
