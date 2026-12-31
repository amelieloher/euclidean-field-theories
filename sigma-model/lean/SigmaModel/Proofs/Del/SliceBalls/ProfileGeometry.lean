module

public import SigmaModel.Proofs.Del.SliceBalls.Frames
import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
import SigmaModel.Proofs.Geom.Profile.Regular

/-! Localized rotation geometry of insertion jumps in `DelSliceBalls`, P2:L3898–3906 and L3939. -/

@[expose] public section

namespace SigmaModel.DelSliceBalls

open Compact Del Set Metric Bg

noncomputable section

/-- The ambient profile in a frame given by a base and a unit tangent vector. -/
def profileInFrame (b a w : Amb 3) : Amb 3 := w 0 • a + w 1 • cross b a + w 2 • b

theorem profileInFrame_continuous :
    Continuous (fun p : Amb 3 × Amb 3 × Amb 3 => profileInFrame p.1 p.2.1 p.2.2) := by
  unfold profileInFrame
  have ha : Continuous (fun p : Amb 3 × Amb 3 × Amb 3 => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hc := continuous_cross.comp (continuous_fst.prodMk ha)
  have hw (j : Fin 3) : Continuous (fun p : Amb 3 × Amb 3 × Amb 3 => p.2.2 j) :=
    (PiLp.continuous_apply 2 _ j).comp (continuous_snd.comp continuous_snd)
  exact ((hw 0).smul ha).add ((hw 1).smul hc) |>.add
    ((hw 2).smul continuous_fst)

theorem profileInFrame_norm (b a : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0)
    (w : Amb 3) : ‖profileInFrame b a w‖ = ‖w‖ := by
  let B := frameBasis b a h
  have hb : (B : Fin 3 → Amb 3) = ![(a : Amb 3), cross b a, (b : Amb 3)] :=
    frameBasis_eq _ _ _
  have he : B.repr.symm w = profileInFrame b a w := by
    rw [← B.sum_repr_symm, Fin.sum_univ_three]
    simp [hb, profileInFrame]
  rw [← he, LinearIsometryEquiv.norm_map]

theorem profileInFrame_inner (b a : Sph 3) (h : inner ℝ (a : Amb 3) (b : Amb 3) = 0)
    (w : Amb 3) : inner ℝ (b : Amb 3) (profileInFrame b a w) = w 2 := by
  have hb : inner ℝ (b : Amb 3) (a : Amb 3) = 0 := by rwa [real_inner_comm]
  simp [profileInFrame, inner_add_right, real_inner_smul_right, hb, inner_cross_left]

private def signedPlane (ψ : ℝ → ℝ) (D s : ℝ) (z : E2) (sign : Fin 2) : Amb 3 :=
  let w := insertionProfile ψ (D*s) s (ContinuousLinearEquiv.refl ℝ E2) z
  WithLp.toLp 2 ![w 0, (if sign = 0 then 1 else -1) * w 1, w 2]

private theorem signed_norm (ψ : ℝ → ℝ) (D s : ℝ) (z : E2) (sign : Fin 2) :
    ‖signedPlane ψ D s z sign‖ =
      ‖insertionProfile ψ (D*s) s (ContinuousLinearEquiv.refl ℝ E2) z‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  by_cases h : sign = 0 <;> simp [signedPlane, h]

private theorem signed_unit {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s : ℝ} (hD : 1 ≤ D) (hs : 0 < s) (z : E2) (sign : Fin 2) :
    ‖signedPlane ψ D s z sign‖ = 1 := by
  obtain ⟨_, _, H⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hi : ‖(ContinuousLinearEquiv.refl ℝ E2).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  rw [signed_norm]
  exact ((H (ContinuousLinearEquiv.refl ℝ E2) hi hi).2 s hs).1 z

private theorem coord_half (a : ℤ) : (1 / 2 : ℝ) ≤ |(a : ℝ) + 1 / 2| := by
  by_cases ha : 0 ≤ a
  · have h : (0 : ℝ) ≤ a := by exact_mod_cast ha
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem faceOffset_norm_lower {R : ℕ} (p x : Site R R) : 1 / 2 ≤ ‖faceOffset p x‖ :=
  (coord_half (x.1 - p.1).valMinAbs).trans (by
    simpa [faceOffset, faceSite, Real.norm_eq_abs] using PiLp.norm_apply_le (faceOffset p x) 0)

private theorem signed_height {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ)
    {D s : ℝ} (hs : 0 < s) {z : E2} (hz : 1 / 2 ≤ ‖z‖) (sign : Fin 2) :
    2 / (1 + 4 * s ^ 2) ≤ 1 + signedPlane ψ D s z sign 2 := by
  let a := s * ψ (‖z‖ / (D * s))
  have ha : 0 ≤ a ∧ a ≤ s := ⟨mul_nonneg hs.le (hψ.2.1 _).1,
    mul_le_of_le_one_right hs.le (hψ.2.1 _).2⟩
  have hd : 0 < ‖z‖ ^ 2 + a ^ 2 := by nlinarith [sq_nonneg a]
  change _ ≤ 1 + (‖z‖ ^ 2 - a ^ 2) / (‖z‖ ^ 2 + a ^ 2)
  rw [show 1 + (‖z‖ ^ 2 - a ^ 2) / (‖z‖ ^ 2 + a ^ 2) =
      2 * ‖z‖ ^ 2 / (‖z‖ ^ 2 + a ^ 2) by field_simp; ring]
  apply (div_le_div_iff₀ (by positivity) hd).2
  have hz2 : (1 / 4 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  have hsa : a ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ha.1 ha.2 2
  nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (sq_nonneg s)]

private theorem profileAt_frame (ψ : ℝ → ℝ) (D s : ℝ) (frame : Sph 3 → Sph 3)
    (b : Sph 3) (v : Sph 2) (sign : Fin 2) (z : E2) :
    profileAt ψ (D*s) s frame b v sign z =
      profileInFrame b (frameVector frame b v) (signedPlane ψ D s z sign) := rfl

/-- Each insertion coordinate uses an orthogonal map of the corresponding input spin. -/
theorem insertion_rotation {R : ℕ} {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 0 < s) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p x : Site R R) (b : Sph 3) (v : Sph 2) (sign : Fin 2) :
    ∃ g : Amb 3 ≃ₗᵢ[ℝ] Amb 3, ∀ z : Sph 3,
      g (z : Amb 3) = shortestRotation (b : Amb 3)
        (profileAt ψ (D*s) s frame b v sign (faceOffset p x)) z := by
  let w := signedPlane ψ D s (faceOffset p x) sign
  let a : Sph 3 := ⟨frameVector frame b v,
    mem_sphere_zero_iff_norm.mpr (frameVector_mem hf b v).1⟩
  have ha : inner ℝ (a : Amb 3) (b : Amb 3) = 0 := (frameVector_mem hf b v).2
  let z : Sph 3 := ⟨profileInFrame b a w, mem_sphere_zero_iff_norm.mpr
    ((profileInFrame_norm b a ha w).trans (signed_unit hψ hD hs _ _))⟩
  have h := signed_height (D := D) hψ hs (faceOffset_norm_lower p x) sign
  have hinner : -1 < inner ℝ (b : Amb 3) (z : Amb 3) := by
    change -1 < inner ℝ (b : Amb 3) (profileInFrame b a w)
    rw [profileInFrame_inner b a ha]
    have hh : 0 < 2 / (1 + 4 * s ^ 2) := by positivity
    change 2 / (1 + 4 * s ^ 2) ≤ 1 + w 2 at h
    linarith
  let L := shortestRotation (b : Amb 3) (z : Amb 3)
  have hL := (ShortestRotation.proof 3 b z hinner).1
  let g : Amb 3 →ₗᵢ[ℝ] Amb 3 := ⟨L.toLinearMap, hL⟩
  exact ⟨g.toLinearIsometryEquiv rfl, fun _ => by rw [profileAt_frame]; rfl⟩

theorem insertionMap_value {R : ℕ} {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 0 < s) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p base x : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3) :
    (insertionMap ψ (D*s) s frame p base v sign q x : Amb 3) =
      shortestRotation (q base : Amb 3)
        (profileAt ψ (D*s) s frame (q base) v sign (faceOffset p x)) (q x : Amb 3) := by
  obtain ⟨g, hg⟩ := insertion_rotation hψ hD hs hf p x (q base) v sign
  unfold insertionMap
  dsimp only
  rw [← hg]
  have hn : ‖g (q x : Amb 3)‖ = 1 := by simp
  have hne : g (q x : Amb 3) ≠ 0 := by
    intro he
    rw [he, norm_zero] at hn
    norm_num at hn
  rw [dite_eq_left hne]
  change hat _ = _
  simp [hat, hn]

theorem insertion_far {R : ℕ} {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 1 ≤ s) {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame)
    (p base x : Site R R) (v : Sph 2) (sign : Fin 2) (q : Spins R 3)
    (hx : 2 * (D*s) ≤ ‖faceOffset p x‖) :
    insertionMap ψ (D*s) s frame p base v sign q x = q x := by
  have hs₀ : 0 < s := by linarith
  have hD₀ : 0 < D := by linarith
  obtain ⟨_, _, H⟩ := InsertionProfileRegular.proof ψ hψ 1 le_rfl D hD
  have hi : ‖(ContinuousLinearEquiv.refl ℝ E2).toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have h := ((H (ContinuousLinearEquiv.refl ℝ E2) hi hi).2 s hs₀).2.1 _
    (by linarith only [hx])
  have hw : signedPlane ψ D s (faceOffset p x) sign = EuclideanSpace.single 2 1 := by
    ext i
    fin_cases i <;> simp [signedPlane, h, EuclideanSpace.single]
  apply Subtype.ext
  rw [insertionMap_value hψ hD hs₀ hf, profileAt_frame, hw]
  have he : profileInFrame (q base) (frameVector frame (q base) v)
      (EuclideanSpace.single 2 1) = (q base : Amb 3) := by
    simp [profileInFrame]
  rw [he, Bg.Shortest.rotation_self]
  rfl

theorem far_of_not_mem_testSquare {R : ℕ} [NeZero R] {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    {p x : Site R R} (hx : x ∉ testSquare D s p) :
    2 * (D*s) ≤ ‖faceOffset p x‖ := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (Nat.ceil (20 * D * s) : ℝ) < |faceOffset p x i| := by
    simp only [testSquare, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_le] at hx
    exact hx
  have hDs : 1 ≤ D*s := one_le_mul_of_one_le_of_one_le hD hs
  have h₁ : 20 * D * s ≤ (Nat.ceil (20 * D * s) : ℝ) := Nat.le_ceil _
  have h₂ := PiLp.norm_apply_le (faceOffset p x) i
  rw [Real.norm_eq_abs] at h₂
  linarith

theorem baseSite_far {R : ℕ} [NeZero R] {D s : ℝ} (hD : 1 ≤ D) (hs : 1 ≤ s)
    (hR : 100000 * (D*s+1) < R) (p : Site R R) :
    2 * (D*s) ≤ ‖faceOffset p (baseSite D s p)‖ := by
  have hDs : 1 ≤ D*s := one_le_mul_of_one_le_of_one_le hD hs
  set m : ℕ := Nat.ceil (7 * D * s / 2) with hm
  have hml : 7 * D * s / 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hmu : (m : ℝ) ≤ 7 * D * s / 2 + 1 := (Nat.ceil_lt_add_one (by nlinarith)).le
  have h2m : m ≤ R / 2 := by
    rw [Nat.le_div_iff_mul_le two_pos]
    have h : ((m * 2 : ℕ) : ℝ) ≤ R := by push_cast; nlinarith
    exact_mod_cast h
  have he : (baseSite D s p).1 - p.1 = (m : ZMod R) := by simp [baseSite, hm]
  have hx : faceOffset p (baseSite D s p) 0 = (m : ℝ) + 1/2 := by
    simp [faceOffset, he, faceSite, ZMod.valMinAbs_natCast_of_le_half h2m]
  have h := PiLp.norm_apply_le (faceOffset p (baseSite D s p)) 0
  rw [Real.norm_eq_abs, hx, abs_of_nonneg (by positivity)] at h
  linarith

private abbrev RotationData := Sph 3 × Sph 3 × Sph 3 × Sph 3

private def rotationRead (p : RotationData) : Amb 3 :=
  shortestRotation (p.1 : Amb 3) (profileInFrame p.1 p.2.1 p.2.2.1) (p.2.2.2 : Amb 3)

private theorem rotationRead_uniform {k : ℝ} (hk : 0 < k) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ a b : RotationData,
      inner ℝ (a.2.1 : Amb 3) (a.1 : Amb 3) = 0 →
      inner ℝ (b.2.1 : Amb 3) (b.1 : Amb 3) = 0 →
      k ≤ 1 + a.2.2.1.val 2 → k ≤ 1 + b.2.2.1.val 2 →
      dist a b < η → dist (rotationRead a) (rotationRead b) < r := by
  let S : Set RotationData := {p |
    inner ℝ (p.2.1 : Amb 3) (p.1 : Amb 3) = 0 ∧ k ≤ 1 + p.2.2.1.val 2}
  have h₁ : Continuous (fun p : RotationData => (p.1 : Amb 3)) :=
    continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous (fun p : RotationData => (p.2.1 : Amb 3)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have h₃ : Continuous (fun p : RotationData => (p.2.2.1 : Amb 3)) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h₄ : Continuous (fun p : RotationData => (p.2.2.2 : Amb 3)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hs : IsClosed S := (isClosed_eq (h₂.inner h₁) continuous_const).inter
    (isClosed_le continuous_const (continuous_const.add ((PiLp.continuous_apply _ _ _).comp h₃)))
  have hp : Continuous (fun p : RotationData => profileInFrame p.1 p.2.1 p.2.2.1) :=
    profileInFrame_continuous.comp (h₁.prodMk (h₂.prodMk h₃))
  have hpos : MapsTo (fun p : RotationData => ((p.1 : Amb 3),
      profileInFrame p.1 p.2.1 p.2.2.1)) S {p | -1 < inner ℝ p.1 p.2} := by
    intro p hp
    change -1 < inner ℝ (p.1 : Amb 3) (profileInFrame p.1 p.2.1 p.2.2.1)
    rw [profileInFrame_inner _ _ hp.1]
    linarith [hp.2]
  have hRD : ContinuousOn rotationRead S :=
    ((ShortestRotationSmooth.proof 3).continuousOn.comp
      (h₁.prodMk hp).continuousOn hpos).clm_apply h₄.continuousOn
  obtain ⟨η, hη, h⟩ :=
    Metric.uniformContinuousOn_iff.mp (hs.isCompact.uniformContinuousOn_of_continuous hRD) r hr
  exact ⟨η, hη, fun a b ha hb hwa hwb => h a ⟨ha, hwa⟩ b ⟨hb, hwb⟩⟩

/-- The perturbation radius for a profile jump is uniform in the side and in the reference frame. -/
theorem insertion_close {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {D s : ℝ}
    (hD : 1 ≤ D) (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ (R : ℕ) [NeZero R] (frame : Sph 3 → Sph 3), Del.IsFrame frame →
      ∀ (p base : Site R R) (u v : Sph 2) (sign : Fin 2) (q a : Spins R 3),
      dist a q < η →
      ‖frameVector frame (a base) v - frameVector frame (q base) u‖ < η →
      dist (insertionMap ψ (D*s) s frame p base v sign a)
        (insertionMap ψ (D*s) s frame p base u sign q) < r := by
  let k := 2 / (1 + 4 * s ^ 2)
  obtain ⟨η, hη, h⟩ := rotationRead_uniform (k := k) (by dsimp [k]; positivity) hr
  refine ⟨η, hη, fun R _ frame hf p base u v sign q a ha hv =>
    (dist_pi_lt_iff hr).2 fun x => ?_⟩
  let a₁ : Sph 3 := ⟨frameVector frame (a base) v,
    mem_sphere_zero_iff_norm.mpr (frameVector_mem hf _ _).1⟩
  let q₁ : Sph 3 := ⟨frameVector frame (q base) u,
    mem_sphere_zero_iff_norm.mpr (frameVector_mem hf _ _).1⟩
  let w : Sph 3 := ⟨signedPlane ψ D s (faceOffset p x) sign,
    mem_sphere_zero_iff_norm.mpr (signed_unit hψ hD hs _ _)⟩
  have hw : k ≤ 1 + w.val 2 := signed_height hψ hs (faceOffset_norm_lower p x) sign
  have hb : dist ((a base, a₁, w, a x) : RotationData) (q base, q₁, w, q x) < η := by
    simp only [Prod.dist_eq, max_lt_iff, dist_self]
    exact ⟨(dist_le_pi_dist a q base).trans_lt ha, hv, hη, (dist_le_pi_dist a q x).trans_lt ha⟩
  have hh := h (a base, a₁, w, a x) (q base, q₁, w, q x)
    (frameVector_mem hf _ _).2 (frameVector_mem hf _ _).2 hw hw hb
  change dist (↑(insertionMap _ _ _ _ _ _ _ _ a x) : Amb 3)
    (↑(insertionMap _ _ _ _ _ _ _ _ q x) : Amb 3) < r
  rw [insertionMap_value hψ hD hs hf, insertionMap_value hψ hD hs hf,
    profileAt_frame, profileAt_frame]
  exact hh

end

end SigmaModel.DelSliceBalls
