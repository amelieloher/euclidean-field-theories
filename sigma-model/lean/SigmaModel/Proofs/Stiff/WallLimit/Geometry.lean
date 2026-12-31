module

public import SigmaModel.Proofs.Stiff.WallLimit.Radial

/-!
# ConditionalWallLimit: spins near a base point and the radial chord (P2:L2465–2497)

The radial chord is half the squared distance of the spin to the centre for small coordinates,
is nonnegative, and lies beyond the wall for coordinates of norm at least `t`.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.ConditionalWallLimit

noncomputable section

variable {d : ℕ}

/-- The coordinates of an ambient vector in a tangent frame. -/
@[expose] def frameCoord (e : Amb d → Amb (d+1)) (c : Amb (d+1)) : Amb d :=
  WithLp.toLp 2 (fun k => inner ℝ (e (WithLp.toLp 2 (Pi.single k 1))) c)

theorem linear_eq_sum (e : Amb d →ₗ[ℝ] Amb (d+1)) (z : Amb d) :
    e z = ∑ k, z k • e (WithLp.toLp 2 (Pi.single k 1)) := by
  have hz : z = ∑ k, z k • (WithLp.toLp 2 (Pi.single k 1) : Amb d) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z]
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rfl
  conv_lhs => rw [hz]
  rw [map_sum]
  simp only [map_smul]

section Frame

variable {T : Amb (d+1)} (e : Amb d →ₗᵢ[ℝ] Amb (d+1)) (hT : ‖T‖ = 1)
  (he : ∀ a, inner ℝ T (e a) = 0)

theorem inner_frame (z : Amb d) (c : Amb (d+1)) :
    inner ℝ (e z) c = inner ℝ z (frameCoord e c) := by
  have h := linear_eq_sum e.toLinearMap z
  rw [e.coe_toLinearMap] at h
  rw [h, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left]
  simp [frameCoord, mul_comm]

theorem inner_spinAt (z : Amb d) (c : Amb (d+1)) :
    inner ℝ (spinAt T e z) c =
      Real.sqrt (1 - ‖z‖^2) * inner ℝ T c + inner ℝ z (frameCoord e c) := by
  rw [spinAt, inner_add_left, real_inner_smul_left, inner_frame]

include hT he in
theorem norm_spinAt {z : Amb d} (hz : ‖z‖ ≤ 1) : ‖spinAt T e z‖ = 1 := by
  have h1 : 0 ≤ 1 - ‖z‖^2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz
    linarith
  have h : ‖spinAt T e z‖^2 = 1 := by
    rw [spinAt, norm_add_sq_real, real_inner_smul_left, he, mul_zero, mul_zero, add_zero,
      norm_smul, hT, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1, e.norm_map]
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

include he in
theorem norm_le_spinAt_sub (z : Amb d) : ‖z‖ ≤ ‖spinAt T e z - T‖ := by
  have h : inner ℝ (spinAt T e z - T) (e z) = ‖z‖^2 := by
    rw [spinAt, inner_sub_left, inner_add_left, real_inner_smul_left, he, mul_zero, zero_add,
      sub_zero, real_inner_self_eq_norm_sq, e.norm_map]
  have h2 := real_inner_le_norm (spinAt T e z - T) (e z)
  rw [h, e.norm_map, sq] at h2
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right h2 h0

include hT in
theorem norm_spinAt_sub_le {z : Amb d} (hz : ‖z‖ ≤ 1) : ‖spinAt T e z - T‖ ≤ 2 * ‖z‖ := by
  have h1 : 0 ≤ 1 - ‖z‖^2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg z) hz
    linarith
  have h2 : 1 - ‖z‖ ≤ Real.sqrt (1 - ‖z‖^2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [norm_nonneg z]
  have h3 : Real.sqrt (1 - ‖z‖^2) ≤ 1 :=
    Real.sqrt_le_one.2 (by linarith [sq_nonneg ‖z‖])
  have h4 : spinAt T e z - T = (Real.sqrt (1 - ‖z‖^2) - 1) • T + e z := by
    rw [spinAt, sub_smul, one_smul]
    abel
  rw [h4]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, hT, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith), e.norm_map]
  linarith

include hT he in
/-- The base point and the frame span the ambient space. -/
theorem frame_decomposition (c : Amb (d+1)) :
    c = inner ℝ T c • T + e (frameCoord e c) := by
  let L : (ℝ × Amb d) →ₗ[ℝ] Amb (d+1) :=
    (LinearMap.toSpanSingleton ℝ (Amb (d+1)) T).coprod e.toLinearMap
  have hL : ∀ p, L p = p.1 • T + e p.2 := fun p => rfl
  have hinj : Function.Injective L := by
    refine LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot').2 fun p hp => ?_)
    rw [hL] at hp
    have h1 : p.1 = 0 := by
      have := congrArg (inner ℝ T) hp
      rwa [inner_add_right, real_inner_smul_right, he, add_zero, inner_zero_right,
        real_inner_self_eq_norm_sq, hT, one_pow, mul_one] at this
    have h2 : p.2 = 0 := by
      rw [h1, zero_smul, zero_add] at hp
      exact e.injective (hp.trans e.map_zero.symm)
    exact Prod.ext h1 h2
  have hdim : Module.finrank ℝ (ℝ × Amb d) = Module.finrank ℝ (Amb (d+1)) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, add_comm]
  obtain ⟨⟨α, z⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj c
  rw [hL] at h
  have h1 : inner ℝ T c = α := by
    rw [← h, inner_add_right, real_inner_smul_right, he, add_zero,
      real_inner_self_eq_norm_sq, hT, one_pow, mul_one]
  have h2 : frameCoord e c = z := by
    refine ext_inner_left ℝ fun a => ?_
    rw [← inner_frame, ← h, inner_add_right, real_inner_smul_right, real_inner_comm T, he,
      mul_zero, zero_add, e.inner_map_map]
  rw [h1, h2, h]

include hT he in
theorem norm_sq_frameCoord {c : Amb (d+1)} (hc : ‖c‖ = 1) :
    inner ℝ T c ^ 2 + ‖frameCoord e c‖^2 = 1 := by
  have h := congrArg (fun v => ‖v‖^2) (frame_decomposition e hT he c)
  rw [norm_add_sq_real, real_inner_smul_left, he, mul_zero, mul_zero, add_zero, norm_smul, hT,
    mul_one, Real.norm_eq_abs, sq_abs, e.norm_map, hc, one_pow] at h
  exact h.symm

end Frame

theorem norm_sub_sq_unit {a b : Amb (d+1)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - b‖^2 = 2 - 2 * inner ℝ a b := by
  rw [norm_sub_sq_real, ha, hb]
  ring

/-! ## The radial chord -/

/-- A base point, a tangent frame and a unit centre close to the base point. -/
structure CapData (d : ℕ) where
  T : Amb (d+1)
  e : Amb d →ₗᵢ[ℝ] Amb (d+1)
  c : Amb (d+1)
  t : ℝ
  σ : ℝ
  unitT : ‖T‖ = 1
  unitc : ‖c‖ = 1
  tangent : ∀ a, inner ℝ T (e a) = 0
  σ_pos : 0 < σ
  close : ‖c - T‖ + 2*σ < t
  t_le : t ≤ 1/32

namespace CapData

variable (K : CapData d)

theorem t_pos : 0 < K.t := by
  have := K.close
  have := K.σ_pos
  linarith [norm_nonneg (K.c - K.T)]

theorem dist_lt : ‖K.c - K.T‖ < K.t := by
  have := K.close
  have := K.σ_pos
  linarith

theorem norm_coord_le : ‖frameCoord K.e K.c‖ ≤ ‖K.c - K.T‖ := by
  have h1 := norm_sq_frameCoord K.e K.unitT K.tangent K.unitc
  have h2 := norm_sub_sq_unit K.unitc K.unitT
  rw [real_inner_comm] at h2
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  nlinarith [sq_nonneg (inner ℝ K.T K.c - 1)]

theorem norm_coord_lt : ‖frameCoord K.e K.c‖ < K.t := K.norm_coord_le.trans_lt K.dist_lt

theorem sqrt_coord : Real.sqrt (1 - ‖frameCoord K.e K.c‖^2) = inner ℝ K.T K.c := by
  have h1 := norm_sq_frameCoord K.e K.unitT K.tangent K.unitc
  have h2 := norm_sub_sq_unit K.unitc K.unitT
  rw [real_inner_comm] at h2
  have h3 : ‖K.c - K.T‖ ≤ 1 := by linarith [K.dist_lt, K.t_le]
  have h4 := pow_le_one₀ (n := 2) (norm_nonneg _) h3
  have h5 : 0 ≤ inner ℝ K.T K.c := by linarith
  rw [show 1 - ‖frameCoord K.e K.c‖^2 = inner ℝ K.T K.c ^ 2 by linarith,
    Real.sqrt_sq h5]

variable (χ : PassProfile (1/4) (1/2))

theorem radialChord_eq {z : Amb d} (hz : ‖z‖ ≤ 1/4) :
    radialChord χ z (frameCoord K.e K.c) = ‖spinAt K.T K.e z - K.c‖^2 / 2 := by
  have h1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  rw [norm_sub_sq_unit (norm_spinAt K.e K.unitT K.tangent h1) K.unitc,
    inner_spinAt K.e]
  unfold radialChord
  rw [radialG_small χ (norm_nonneg z) hz]
  simp only [K.sqrt_coord]
  rw [real_inner_comm z]
  ring

theorem radialChord_far (hd : 0 < d) {z : Amb d} (hz : K.t ≤ ‖z‖) :
    2*K.σ^2 < radialChord χ z (frameCoord K.e K.c) := by
  set v := frameCoord K.e K.c with hv
  have ht := K.t_pos
  have ht4 : K.t ≤ 1/4 := K.t_le.trans (by norm_num)
  have hvt : ‖v‖ < K.t := K.norm_coord_lt
  have hu : ∃ u : Amb d, ‖u‖ = 1 ∧ inner ℝ v u = ‖v‖ := by
    by_cases h0 : v = 0
    · refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp, by simp [h0]⟩
    · refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm h0, ?_⟩
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.2 h0]
  obtain ⟨u, hu1, huv⟩ := hu
  have hzs : ‖K.t • u‖ = K.t := by
    rw [norm_smul, hu1, mul_one, Real.norm_of_nonneg ht.le]
  have h1 : 2*K.σ^2 < radialChord χ (K.t • u) v := by
    rw [K.radialChord_eq χ (hzs.trans_le ht4)]
    have h2 : K.t ≤ ‖spinAt K.T K.e (K.t • u) - K.T‖ :=
      hzs.symm.trans_le (norm_le_spinAt_sub K.e K.tangent _)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (spinAt K.T K.e (K.t • u)) K.c K.T
    have h4 : 2*K.σ < ‖spinAt K.T K.e (K.t • u) - K.c‖ := by linarith [K.close]
    have h5 := pow_lt_pow_left₀ h4 (by linarith [K.σ_pos]) two_ne_zero
    nlinarith
  refine h1.trans_le ?_
  unfold radialChord
  simp only [hv ▸ K.sqrt_coord, hzs]
  have ha0 : 0 ≤ inner ℝ K.T K.c := by
    rw [← K.sqrt_coord]
    exact Real.sqrt_nonneg _
  have h6 := radialG_tangent χ ht.le ht4 hz
  have h7 : inner ℝ v z - inner ℝ v (K.t • u) ≤ ‖v‖ * (‖z‖ - K.t) := by
    rw [real_inner_smul_right, huv]
    linarith [real_inner_le_norm v z]
  have hp : 0 < 1 - K.t^2 := by nlinarith
  have h8 : ‖v‖ ≤ inner ℝ K.T K.c * (K.t / Real.sqrt (1 - K.t^2)) := by
    rw [mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.2 hp)]
    refine (sq_le_sq₀ (by positivity) (mul_nonneg ha0 ht.le)).1 ?_
    have h9 := norm_sq_frameCoord K.e K.unitT K.tangent K.unitc
    rw [← hv] at h9
    have h10 := pow_le_pow_left₀ (norm_nonneg v) hvt.le 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
    nlinarith
  have h11 := mul_le_mul_of_nonneg_left h6 ha0
  have h12 := mul_le_mul_of_nonneg_right h8 (sub_nonneg.2 hz)
  nlinarith

theorem radialChord_nonneg (hd : 0 < d) (z : Amb d) :
    0 ≤ radialChord χ z (frameCoord K.e K.c) := by
  by_cases h : ‖z‖ ≤ K.t
  · rw [K.radialChord_eq χ (h.trans (K.t_le.trans (by norm_num)))]
    positivity
  · have := K.radialChord_far χ hd (not_le.1 h).le
    have := sq_nonneg K.σ
    linarith

end CapData

/-- Two spins in small caps about close centres are close. -/
theorem chord_of_caps {a b Ta Tb ca cb : Amb (d+1)} {τ : ℝ} (hτ : 0 < τ)
    (h1 : ‖a - Ta‖ ≤ τ/8) (h2 : ‖ca - Ta‖ < τ/32) (h3 : ‖ca - cb‖ < τ/2)
    (h4 : ‖cb - Tb‖ < τ/32) (h5 : ‖b - Tb‖ ≤ τ/8) : ‖a - b‖ < τ := by
  have e1 := norm_sub_le_norm_sub_add_norm_sub a Ta b
  have e2 := norm_sub_le_norm_sub_add_norm_sub Ta ca b
  have e3 := norm_sub_le_norm_sub_add_norm_sub ca cb b
  have e4 := norm_sub_le_norm_sub_add_norm_sub cb Tb b
  rw [norm_sub_rev Ta ca] at e2
  rw [norm_sub_rev Tb b] at e4
  linarith

end

end SigmaModel.ConditionalWallLimit
