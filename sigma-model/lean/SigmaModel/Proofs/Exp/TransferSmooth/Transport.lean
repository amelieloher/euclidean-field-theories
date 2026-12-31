module

public import SigmaModel.Proofs.Exp.TransferSmooth.Graph
public import SigmaModel.Proofs.Spin.Output.Graph

/-! Fixed physical coordinates for `DensityTransferSmooth` (L1507–L1514). -/

public section

namespace SigmaModel.TransferSmooth

open GaussianCoordinates

noncomputable section

variable {n : ℕ}

/-- A tangent projection leaves the radial coordinate as the complementary variable. -/
@[expose] def radial (T : Sph n) (v : Amb n) : Amb n := inner ℝ (T : Amb n) v • (T : Amb n)

theorem tang_add_radial (T : Sph n) (v : Amb n) :
    tang (T : Amb n) v + radial T v = v := by
  simp [tang, radial]

theorem tang_radial (T : Sph n) (v : Amb n) : tang (T : Amb n) (radial T v) = 0 := by
  simp [tang, radial, inner_smul_right, norm_eq_of_mem_sphere]

theorem radial_tang (T : Sph n) (v : Amb n) : radial T (tang (T : Amb n) v) = 0 := by
  have h := spin_inner_tangent T ⟨tang (T : Amb n) v, tang_mem T v⟩
  simp [radial, h]

theorem radial_radial (T : Sph n) (v : Amb n) : radial T (radial T v) = radial T v := by
  simp [radial, inner_smul_right, norm_eq_of_mem_sphere]

theorem tang_add (T : Sph n) (v w : Amb n) :
    tang (T : Amb n) (v + w) = tang (T : Amb n) v + tang (T : Amb n) w :=
  (tangL (T : Amb n)).map_add v w

theorem radial_add (T : Sph n) (v w : Amb n) :
    radial T (v + w) = radial T v + radial T w := by
  simp [radial, inner_add_right, add_smul]

/-- Coordinates after changing the parent frame while keeping the physical spin fixed. -/
@[expose] def holdCoord (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) : Amb n :=
  tang (T : Amb n) (R.symm (chartSpin T v : Amb n)) + radial T v

theorem radial_holdCoord (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n) :
    radial T (holdCoord T R v) = radial T v := by
  rw [holdCoord, radial_add, radial_tang, zero_add, radial_radial]

theorem chartSpin_holdCoord (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (v : Amb n)
    (h : 0 < inner ℝ (T : Amb n) (R.symm (chartSpin T v : Amb n))) :
    (chartSpin T (holdCoord T R v) : Amb n) = R.symm (chartSpin T v : Amb n) := by
  let q : Sph n := ⟨R.symm (chartSpin T v : Amb n), by
    rw [mem_sphere_zero_iff_norm, R.symm.norm_map, norm_eq_of_mem_sphere]⟩
  have he : chartSpin T (holdCoord T R v) = chartSpin T (q : Amb n) := by
    apply chartSpin_congr_tang
    rw [holdCoord, tang_add, tang_radial, add_zero]
    exact tang_eq_self T ⟨tang (T : Amb n) (q : Amb n), tang_mem T _⟩
  rw [he, chartSpin_of_positive T q h]

theorem tang_chartSpin (T : Sph n) (v : Amb n) (hv : ‖tang (T : Amb n) v‖ ≤ 1) :
    tang (T : Amb n) (chartSpin T v : Amb n) = tang (T : Amb n) v := by
  rw [chartSpin, dite_eq_left hv]
  change tang (T : Amb n) (Real.sqrt (1 - ‖tang (T : Amb n) v‖ ^ 2) • (T : Amb n) +
    tang (T : Amb n) v) = _
  rw [tang_add]
  have h : tang (T : Amb n) (Real.sqrt (1 - ‖tang (T : Amb n) v‖ ^ 2) • (T : Amb n)) = 0 := by
    simp [tang, inner_smul_right, norm_eq_of_mem_sphere]
  rw [h, zero_add]
  exact tang_eq_self T ⟨tang (T : Amb n) v, tang_mem T v⟩

theorem holdCoord_injOn (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (S : Set (Amb n))
    (hs : ∀ v ∈ S, ‖tang (T : Amb n) v‖ ≤ 1 ∧
      0 < inner ℝ (T : Amb n) (R.symm (chartSpin T v : Amb n))) :
    Set.InjOn (holdCoord T R) S := by
  intro v hv w hw he
  have hr := congrArg (radial T) he
  rw [radial_holdCoord, radial_holdCoord] at hr
  have hq := congrArg (fun z => (chartSpin T z : Amb n)) he
  rw [chartSpin_holdCoord T R v (hs v hv).2, chartSpin_holdCoord T R w (hs w hw).2] at hq
  have ht := congrArg (tang (T : Amb n)) (R.symm.injective hq)
  rw [tang_chartSpin T v (hs v hv).1, tang_chartSpin T w (hs w hw).1] at ht
  rw [← tang_add_radial T v, ← tang_add_radial T w, ht, hr]

/-- The ambient value of the chart is smooth on the open tangent cylinder. -/
theorem chartSpin_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Sph n) {f : E → Amb n} {x : E} {r : WithTop ℕ∞}
    (hf : ContDiffAt ℝ r f x) (hx : ‖tang (T : Amb n) (f x)‖ < 1) :
    ContDiffAt ℝ r (fun y => (chartSpin T (f y) : Amb n)) x := by
  have ht : ContDiffAt ℝ r (fun y => tang (T : Amb n) (f y)) x :=
    (tangL (T : Amb n)).contDiff.contDiffAt.comp x hf
  have hs : ContDiffAt ℝ r (fun y => (1 : ℝ) - ‖tang (T : Amb n) (f y)‖ ^ 2) x :=
    contDiffAt_const.sub (ContDiffAt.norm_sq (𝕜 := ℝ) ht)
  have hpos : 0 < 1 - ‖tang (T : Amb n) (f x)‖ ^ 2 := by
    nlinarith [norm_nonneg (tang (T : Amb n) (f x))]
  refine ContDiffAt.congr_of_eventuallyEq
    ((hs.sqrt hpos.ne').smul (contDiffAt_const (c := (T : Amb n))) |>.add ht) ?_
  filter_upwards [ht.continuousAt.norm.eventually_lt continuousAt_const hx] with y hy
  rw [chartSpin, dite_eq_left hy.le]
  rfl

/-- On the principal cylinder the coordinate transfer is smooth jointly in the vector
and the inverse rotation. -/
theorem holdCoord_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Sph n) {R : E → Amb n ≃ₗᵢ[ℝ] Amb n} {f : E → Amb n}
    {x : E} {r : WithTop ℕ∞}
    (hR : ContDiffAt ℝ r (fun y => (R y).symm.toContinuousLinearEquiv.toContinuousLinearMap) x)
    (hf : ContDiffAt ℝ r f x) (hx : ‖tang (T : Amb n) (f x)‖ < 1) :
    ContDiffAt ℝ r (fun y => holdCoord T (R y) (f y)) x := by
  unfold holdCoord
  have hq : ContDiffAt ℝ r
      (fun y => (R y).symm (chartSpin T (f y) : Amb n)) x :=
    hR.clm_apply (chartSpin_smooth T hf hx)
  have hr : ContDiffAt ℝ r (fun y => radial T (f y)) x :=
    (contDiffAt_const.inner ℝ hf).smul contDiffAt_const
  exact ((tangL (T : Amb n)).contDiff.contDiffAt.comp x hq).add hr

/-- The principal graph point lies within its tangent norm times two of its parent. -/
theorem chord_chartSpin_le {T : Sph n} {v : Amb n} (hv : ‖tang (T : Amb n) v‖ ≤ 1) :
    ‖(chartSpin T v : Amb n) - T‖ ≤ 2 * ‖tang (T : Amb n) v‖ := by
  rw [chartSpin, dite_eq_left hv]
  let a := ‖tang (T : Amb n) v‖
  have h₀ : 0 ≤ a := norm_nonneg _
  have h₁ : a ≤ 1 := hv
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hs₁ : Real.sqrt (1 - a ^ 2) ≤ 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) zero_le_one).mp
    rw [Real.sq_sqrt hs]; nlinarith
  have hs₂ : 1 - a ≤ Real.sqrt (1 - a ^ 2) := by
    apply (sq_le_sq₀ (sub_nonneg.mpr h₁) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hs]
    nlinarith
  change ‖Real.sqrt (1 - a ^ 2) • (T : Amb n) + tang (T : Amb n) v - T‖ ≤ 2 * a
  rw [show Real.sqrt (1 - a ^ 2) • (T : Amb n) + tang (T : Amb n) v - T =
    (Real.sqrt (1 - a ^ 2) - 1) • (T : Amb n) + tang (T : Amb n) v by
      rw [sub_smul, one_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  change _ + a ≤ _
  linarith

/-- A point near the parent is covered by the mixed-coordinate change, using the old radial
coordinate. -/
theorem holdCoord_preimage (T : Sph n) (R : Amb n ≃ₗᵢ[ℝ] Amb n) (w : Amb n)
    (hprincipal : ‖tang (T : Amb n) w‖ ≤ 1)
    (h : 0 < inner ℝ (T : Amb n) (R (chartSpin T w : Amb n))) :
    ∃ v : Amb n, holdCoord T R v = w ∧
      tang (T : Amb n) v = tang (T : Amb n) (R (chartSpin T w : Amb n)) := by
  let q : Sph n := ⟨R (chartSpin T w : Amb n), by
    rw [mem_sphere_zero_iff_norm, R.norm_map, norm_eq_of_mem_sphere]⟩
  let v := tang (T : Amb n) (q : Amb n) + radial T w
  have ht : tang (T : Amb n) v = tang (T : Amb n) (q : Amb n) := by
    dsimp only [v]
    rw [tang_add, tang_radial, add_zero]
    exact tang_eq_self T ⟨tang (T : Amb n) (q : Amb n), tang_mem T _⟩
  have hq : chartSpin T v = q :=
    (chartSpin_congr_tang T ht).trans (chartSpin_of_positive T q h)
  refine ⟨v, ?_, ht⟩
  rw [holdCoord, hq]
  change tang (T : Amb n) (R.symm (R (chartSpin T w : Amb n))) + radial T v = w
  dsimp only [v]
  rw [R.symm_apply_apply, tang_chartSpin T w hprincipal, radial_add, radial_tang,
    zero_add, radial_radial, tang_add_radial]

end

end SigmaModel.TransferSmooth



