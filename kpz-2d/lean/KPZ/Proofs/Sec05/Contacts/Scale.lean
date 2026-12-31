module

public import KPZ.Proofs.Sec05.Contacts.Oscillation
import KPZ.Proofs.Sec05.Contacts.Laplacian

/-!
# Parabolic dilation of the contact cylinder

The spatial positions are centered at the prescribed ordinary centers, and
the normalized time variable starts at the initial slice.
-/

open Filter InnerProductSpace Laplacian Metric Set
open scoped ContDiff RealInnerProductSpace Topology

namespace KPZ.Contacts

/-- The spatial domain is open, including when there are no ordinary coordinates. -/
public theorem contact_balls_open {k : ℕ} (r : ℝ) (y₀ : Fin k → Plane) :
    IsOpen (contactBalls r y₀) :=
  (isOpen_set_pi finite_univ (fun _ _ => isOpen_ball)).prod (isOpen_ball.prod isOpen_ball)

@[expose] public def contactScaleSpace {k : ℕ} (ρ : ℝ) (y₀ : Fin k → Plane)
    (x : ContactIndex k → Plane) : Position k :=
  ((fun j => y₀ j + ρ • x (some (some j))), ρ • x none, ρ • x (some none))

@[expose] public noncomputable def contactScaleTime (ρ t : ℝ) : ℝ := ρ ^ 2 * (t - 3 / 4)

@[expose] public noncomputable def contactScale {k : ℕ} (ρ : ℝ) (y₀ : Fin k → Plane)
    (p : ℝ × (ContactIndex k → Plane)) : ℝ × Position k :=
  (contactScaleTime ρ p.1, contactScaleSpace ρ y₀ p.2)

private theorem norm_scale_space {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin k → Plane)
    (x : ContactIndex k → Plane) (r : ℝ) :
    contactScaleSpace ρ y₀ x ∈ contactBalls (ρ * r) y₀ ↔ x ∈ contactPiOpen r := by
  rw [contactPiOpen_mem]
  simp only [contactBalls, contactScaleSpace, mem_prod, mem_univ_pi, mem_ball, dist_eq_norm,
    add_sub_cancel_left, sub_zero, norm_smul, Real.norm_of_nonneg hρ.le, mul_lt_mul_iff_right₀ hρ]
  constructor
  · intro h j
    rcases j with _ | (_ | j)
    · exact h.2.1
    · exact h.2.2
    · exact h.1 j
  · intro h
    exact ⟨fun j => h (some (some j)), h none, h (some none)⟩

private theorem scale_mapsTo {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin k → Plane)
    (r : ℝ) :
    MapsTo (contactScale ρ y₀) (contactUnitCylinder k r) (contactCylinder (ρ * r) y₀) := by
  intro p hp
  have ht := hp.1
  have hρ₂ : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  refine ⟨⟨?_, ?_⟩, (norm_scale_space hρ y₀ _ r).mpr hp.2⟩
  · change -(ρ * r) ^ 2 < ρ ^ 2 * (p.1 - 3 / 4)
    rw [mul_pow, neg_mul_eq_mul_neg, mul_lt_mul_iff_right₀ hρ₂]
    linarith only [ht.1]
  · exact mul_nonpos_of_nonneg_of_nonpos hρ₂.le (sub_nonpos.mpr ht.2)

/-- The normalized and unscaled contact cylinders are in bijection. -/
public theorem contactScale_image {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin k → Plane)
    (r : ℝ) :
    contactScale ρ y₀ '' contactUnitCylinder k r = contactCylinder (ρ * r) y₀ := by
  apply Subset.antisymm
  · exact (scale_mapsTo hρ y₀ r).image_subset
  · rintro ⟨t, x⟩ hp
    let q := toContactPi (ρ⁻¹ • (x - (y₀, 0, 0)))
    let s := t / ρ ^ 2 + 3 / 4
    have hq : contactScaleSpace ρ y₀ q = x := by
      have hh : contactScaleSpace ρ y₀ q = (y₀, 0, 0) + ρ • (ρ⁻¹ • (x - (y₀, 0, 0))) := by
        ext j <;> simp [contactScaleSpace, q, toContactPi]
      rw [hh, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      abel
    have hs : contactScaleTime ρ s = t := by
      unfold contactScaleTime s
      field_simp [hρ.ne']
      ring
    refine ⟨(s, q), ⟨⟨?_, ?_⟩, (norm_scale_space hρ y₀ q r).mp (hq ▸ hp.2)⟩,
      Prod.ext hs hq⟩
    · have h := hp.1.1
      change -(ρ * r) ^ 2 < t at h
      rw [mul_pow, neg_mul_eq_mul_neg, ← lt_div_iff₀' (sq_pos_of_pos hρ)] at h
      change 3 / 4 - r ^ 2 < s
      dsimp [s]
      linarith only [h]
    · have h := hp.1.2
      change t ≤ 0 at h
      change s ≤ 3 / 4
      dsimp [s]
      linarith only [div_nonpos_of_nonpos_of_nonneg h (sq_nonneg ρ)]

public theorem contactScaleSpace_smooth {k : ℕ} (ρ : ℝ) (y₀ : Fin k → Plane) :
    ContDiff ℝ 2 (contactScaleSpace ρ y₀) := by
  unfold contactScaleSpace
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro j
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ContactIndex k => Plane)
      (some (some j))).contDiff (n := 2)
    exact contDiff_const.add (h.const_smul ρ)
  · fun_prop

public theorem contactScale_continuous {k : ℕ} (ρ : ℝ) (y₀ : Fin k → Plane) :
    Continuous (contactScale ρ y₀) := by
  unfold contactScale contactScaleTime
  exact (by fun_prop : Continuous (fun p : ℝ × (ContactIndex k → Plane) => ρ ^ 2 * (p.1 - 3 / 4))).prodMk
    ((contactScaleSpace_smooth ρ y₀).continuous.comp continuous_snd)

public theorem contactScale_maps_closed {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin k → Plane) :
    MapsTo (contactScale ρ y₀) (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4))
      (contactCylinder ρ y₀) := by
  rw [← mul_one ρ]
  have hmap := scale_mapsTo hρ y₀ 1
  intro p hp
  have hsub : p ∈ contactUnitCylinder k 1 := by
    refine ⟨⟨?_, hp.1.2⟩, contactPiOpen_mem.mpr fun j =>
      (contactPiClosed_mem.mp hp.2 j).trans_lt (by norm_num)⟩
    have hh := hp.1.1
    change 3 / 4 - (1 : ℝ) ^ 2 < p.1
    linarith only [hh]
  simpa only [mul_one] using hmap hsub

public theorem contactScale_interior_time {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : t ∈ Ioo (0 : ℝ) (3 / 4)) : contactScaleTime ρ t ∈ Ioo (-ρ ^ 2) 0 := by
  refine ⟨?_, mul_neg_of_pos_of_neg (sq_pos_of_pos hρ) (sub_neg.mpr ht.2)⟩
  change -ρ ^ 2 < ρ ^ 2 * (t - 3 / 4)
  rw [show -ρ ^ 2 = ρ ^ 2 * -1 by ring, mul_lt_mul_iff_right₀ (sq_pos_of_pos hρ)]
  linarith only [ht.1]

public theorem contactScale_interior_space {k : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y₀ : Fin k → Plane)
    {x : ContactIndex k → Plane} (hx : x ∈ contactPiOpen (3 / 4)) :
    contactScaleSpace ρ y₀ x ∈ contactBalls ρ y₀ := by
  have hx' : x ∈ contactPiOpen 1 := contactPiOpen_mem.mpr fun j =>
    (contactPiOpen_mem.mp hx j).trans_le (by norm_num)
  simpa only [mul_one] using (norm_scale_space hρ y₀ x 1).mpr hx'

private theorem scale_slice_laplacian {k : ℕ} (ρ : ℝ) (y₀ : Fin k → Plane)
    {f : Position k → ℝ} {x : ContactIndex k → Plane}
    (hf : ContDiffAt ℝ 2 f (contactScaleSpace ρ y₀ x)) (j : ContactIndex k) :
    let p := contactScaleSpace ρ y₀ x
    let y := toContactPi p
    Δ (fun z => f (contactScaleSpace ρ y₀ (Function.update x j z))) (x j) =
      ρ ^ 2 * Δ (fun z => f (fromContactPi (Function.update y j z))) (y j) := by
  let p := contactScaleSpace ρ y₀ x
  let y := toContactPi p
  let c : ContactIndex k → Plane := toContactPi (y₀, 0, 0)
  have he (z : Plane) :
      contactScaleSpace ρ y₀ (Function.update x j z) =
        fromContactPi (Function.update y j (c j + ρ • z)) := by
    apply_fun toContactPi
    · rw [to_fromContactPi]
      funext i
      have hscale (q : ContactIndex k → Plane) (l : ContactIndex k) :
          toContactPi (contactScaleSpace ρ y₀ q) l = c l + ρ • q l := by
        rcases l with _ | (_ | l) <;> simp [contactScaleSpace, c, toContactPi]
      rw [hscale]
      by_cases hi : i = j
      · subst i
        simp only [Function.update_self]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]
        exact (hscale x i).symm
    · exact fun a b hab => by simpa only [from_toContactPi] using congrArg fromContactPi hab
  have hcy : c j + ρ • x j = y j := by
    rcases j with _ | (_ | j) <;> simp [c, y, p, contactScaleSpace, toContactPi]
  have hs : ContDiffAt ℝ 2 (fun z => f (fromContactPi (Function.update y j z))) (y j) := by
    have hF : ContDiffAt ℝ 2 (f ∘ fromContactPi) y := by
      have h := hf
      exact (show ContDiffAt ℝ 2 f (fromContactPi y) by simpa only [y, from_toContactPi] using h).comp
        y (fromContactPi_smooth k).contDiffAt
    have h : ContDiffAt ℝ 2 (f ∘ fromContactPi) (Function.update y j (y j)) := by
      simpa only [Function.update_eq_self] using hF
    exact h.comp (y j) (contact_update_smooth y j).contDiffAt
  have hh := contact_laplacian_affine (a := c j) (x := x j) ρ (hcy.symm ▸ hs)
  change _ = ρ ^ 2 * Δ (fun z => f (fromContactPi (Function.update y j z))) (y j)
  simp_rw [he]
  simpa only [hcy] using hh

/-- Each spatial Laplacian contributes the common factor `ρ²`. -/
public theorem contactScale_diffusion {k : ℕ} (i : ℕ) (ρ : ℝ) (y₀ : Fin k → Plane)
    {f : Position k → ℝ} {x : ContactIndex k → Plane}
    (hf : ContDiffAt ℝ 2 f (contactScaleSpace ρ y₀ x)) :
    contactPiDiffusion (contactRates i) (fun y => f (contactScaleSpace ρ y₀ y)) x =
      ρ ^ 2 * contactDiffusion i f (contactScaleSpace ρ y₀ x) := by
  let p := contactScaleSpace ρ y₀ x
  let y := toContactPi p
  change _ = ρ ^ 2 * contactDiffusion i f p
  have he : contactDiffusion i f p =
      contactPiDiffusion (contactRates i) (f ∘ fromContactPi) y := by
    rw [contactPi_diffusion_eq]
    exact congrArg (contactDiffusion i f) (from_toContactPi p).symm
  rw [he]
  unfold contactPiDiffusion
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [scale_slice_laplacian ρ y₀ hf j]
  exact mul_left_comm _ _ _

/-- The rescaled ground state and potential. -/
@[expose] public def contactScaledProfile (ρ : ℝ) (χ : Plane → ℝ) (z : Plane) := χ (ρ • z)

@[expose] public noncomputable def contactScaledPotential (η : Mollifier) (d v ρ : ℝ) (z : Plane) :=
  ρ ^ 2 * pairPotential η d v (ρ • z)

public theorem contactScaledProfile_smooth (ρ : ℝ) {χ : Plane → ℝ} (hχ : ContDiff ℝ 2 χ) :
    ContDiff ℝ 2 (contactScaledProfile ρ χ) :=
  hχ.comp (by fun_prop : ContDiff ℝ 2 (fun z : Plane => ρ • z))

private theorem contactScaledProfile_gradient (ρ : ℝ) {χ : Plane → ℝ}
    (hχ : ContDiff ℝ 2 χ) (z : Plane) :
    gradient (contactScaledProfile ρ χ) z = ρ • gradient χ (ρ • z) := by
  apply (toDual ℝ Plane).injective
  simp only [toDual_gradient, map_smul]
  have hL : HasFDerivAt (fun z : Plane => ρ • z) (ρ • ContinuousLinearMap.id ℝ Plane) z :=
    (hasFDerivAt_id z).const_smul ρ
  have hh := ((hχ.differentiable (by norm_num) (ρ • z)).hasFDerivAt.comp z hL).fderiv
  change fderiv ℝ (contactScaledProfile ρ χ) z = _ at hh
  rw [hh]
  ext u
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

public theorem contactScaledProfile_eq {η : Mollifier} {d v ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1)
    {χ : Plane → ℝ} (hχ : IsDiskProfile η d v χ) (z : Plane) (hz : ‖z‖ < 1) :
    Δ (contactScaledProfile ρ χ) z +
      contactScaledPotential η d v ρ z * contactScaledProfile ρ χ z = 0 := by
  have hz' : ‖ρ • z‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr).trans_lt hz
  have h₂ := (contDiff_infty.mp hχ.contDiff) 2
  have hh := contact_laplacian_affine (a := (0 : Plane)) (x := z) ρ h₂.contDiffAt
  simp only [zero_add] at hh
  change Δ (fun z => χ (ρ • z)) z + (ρ ^ 2 * pairPotential η d v (ρ • z)) * χ (ρ • z) = 0
  rw [hh, mul_assoc, ← mul_add, hχ.laplacian_add _ hz', mul_zero]

public theorem contactScaledProfile_bounds {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1)
    {χ : Plane → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hg : ∀ z, ‖z‖ < 1 → 1 ≤ χ z ∧ ‖z‖ * ‖gradient χ z‖ ≤ χ z / 4) :
    ∀ z, ‖z‖ < 1 → 1 ≤ contactScaledProfile ρ χ z ∧
      ‖z‖ * ‖gradient (contactScaledProfile ρ χ) z‖ ≤ contactScaledProfile ρ χ z / 4 := by
  intro z hz
  have hz' : ‖ρ • z‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) hr).trans_lt hz
  refine ⟨(hg _ hz').1, ?_⟩
  have hh := (hg _ hz').2
  rw [contactScaledProfile_gradient ρ hχ, norm_smul, Real.norm_of_nonneg hρ.le]
  rw [norm_smul, Real.norm_of_nonneg hρ.le] at hh
  change ‖z‖ * (ρ * ‖gradient χ (ρ • z)‖) ≤ χ (ρ • z) / 4
  linarith only [hh]

end KPZ.Contacts
