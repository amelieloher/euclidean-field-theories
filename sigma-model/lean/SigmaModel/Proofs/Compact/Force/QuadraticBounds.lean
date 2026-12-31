module

public import SigmaModel.Proofs.Compact.Force.Quadratic
public import SigmaModel.Proofs.Compact.Force.Remainder

/-!
# Quantitative mixed cancellation and Hessian of the shifted quadratic
(P2:L1035–1047).
-/

public section

open ContinuousLinearMap
open scoped Matrix

namespace SigmaModel.CompactForce

open Compact

noncomputable section

structure QuadraticData {n : ℕ} (g : Grid) (A : Matrix g.X g.X ℝ)
    (T : Config g.X n) (p : g.X → Amb n) (τ B η : ℝ) : Prop where
  τ_pos : 0 < τ
  τ_le : τ ≤ 1
  B_ge : 1 ≤ B
  symmetric : A.transpose = A
  radial : ∀ x, p x = ‖p x‖ • (T x : Amb n)
  radial_bound : ∀ x, |‖p x‖ - 1| ≤ B * τ ^ 2
  pole_dist : ∀ x y, ‖(T x : Amb n) - (T y : Amb n)‖ ≤
    B * τ * (1 + siteDist (g.index x) (g.index y) : ℝ)
  row : ∀ x, ∑ y, |A x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤ B
  entry : ∀ x y, |A x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤
    B * Real.exp (-η * siteDist (g.index x) (g.index y))

variable {g : Grid} {n : ℕ} {A : Matrix g.X g.X ℝ}
  {T : Config g.X n} {p : g.X → Amb n} {τ B η : ℝ}

@[expose] def shiftedGraph (T : Config g.X n) (p : g.X → Amb n) :
    TangentCoords T → g.X → Amb n := movingChart - fun _ => p

theorem shiftedGraph_smooth (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) :
    ContDiffAt ℝ 2 (shiftedGraph T p) z :=
  (graph_smooth hz).sub contDiffAt_const

theorem shiftedGraph_first (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) :
    fderiv ℝ (shiftedGraph T p) z = fderiv ℝ movingChart z := by
  unfold shiftedGraph
  rw [fderiv_sub ((graph_smooth hz).differentiableAt (by decide)) (differentiableAt_const p),
    fderiv_fun_const, Pi.zero_apply, sub_zero]

theorem shiftedGraph_second (z : TangentCoords T) (hz : ∀ x, ‖z x‖ < 1) :
    iteratedFDeriv ℝ 2 (shiftedGraph T p) z = iteratedFDeriv ℝ 2 movingChart z := by
  unfold shiftedGraph
  rw [iteratedFDeriv_sub_apply (graph_smooth hz) contDiffAt_const]
  ext m
  simp [iteratedFDeriv_two_apply, fderiv_fun_const]

theorem tangent_inner_pole {x : g.X} (v : Bg.SpinTangent (T x)) :
    inner ℝ (v : Amb n) (T x : Amb n) = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property

theorem tangent_inner_other (x y : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |inner ℝ (v : Amb n) (T y : Amb n)| ≤ ‖(T x : Amb n) - (T y : Amb n)‖ := by
  rw [← show inner ℝ (v : Amb n) ((T y : Amb n) - (T x : Amb n)) =
      inner ℝ (v : Amb n) (T y : Amb n) by
    rw [inner_sub_right, tangent_inner_pole, sub_zero]]
  have h := abs_real_inner_le_norm (v : Amb n) ((T y : Amb n) - (T x : Amb n))
  rw [norm_sub_rev] at h
  exact h.trans (by calc
    _ ≤ 1 * ‖(T x : Amb n) - (T y : Amb n)‖ :=
      mul_le_mul_of_nonneg_right hv (norm_nonneg _)
    _ = _ := one_mul _)

theorem graph_radial_defect (z : TangentCoords T) (x : g.X) (hz : ‖z x‖ ≤ 1 / 2) :
    |Real.sqrt (1 - ‖z x‖ ^ 2) - 1| ≤ ‖z x‖ ^ 2 := by
  have ha : 0 ≤ 1 - ‖z x‖ ^ 2 := by nlinarith [norm_nonneg (z x)]
  have hs := Real.sq_sqrt ha
  have hb : Real.sqrt (1 - ‖z x‖ ^ 2) ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (1 - ‖z x‖ ^ 2)]
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  have h := mul_nonneg (Real.sqrt_nonneg (1 - ‖z x‖ ^ 2)) (sub_nonneg.mpr hb)
  nlinarith

theorem shiftedGraph_radial (H : QuadraticData g A T p τ B η)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32) (x y : g.X) :
    |inner ℝ (T x : Amb n) (shiftedGraph T p z y)| ≤
      (2 * B + 1) * τ ^ 2 * (1 + siteDist (g.index x) (g.index y) : ℝ) := by
  let d := (siteDist (g.index x) (g.index y) : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ht := H.τ_pos
  have hz' : ‖z y‖ ≤ 1 / 2 := (hz y).trans (by linarith [H.τ_le])
  have he : shiftedGraph T p z y =
      (Real.sqrt (1 - ‖z y‖ ^ 2) - ‖p y‖) • (T y : Amb n) + (z y : Amb n) := by
    change (Real.sqrt (1 - ‖z y‖ ^ 2) • (T y : Amb n) + (z y : Amb n)) - p y = _
    nth_rw 1 [H.radial y]
    rw [add_sub_right_comm, ← sub_smul]
  rw [he, inner_add_right, real_inner_smul_right]
  have hr : |Real.sqrt (1 - ‖z y‖ ^ 2) - ‖p y‖| ≤ (B + 1) * τ ^ 2 := by
    have h := abs_sub_le (Real.sqrt (1 - ‖z y‖ ^ 2)) 1 ‖p y‖
    rw [abs_sub_comm 1] at h
    exact h.trans (by
      have h₁ := graph_radial_defect z y hz'
      have h₂ := H.radial_bound y
      have h₃ := pow_le_pow_left₀ (norm_nonneg (z y))
        (show ‖z y‖ ≤ τ by linarith [hz y]) 2
      nlinarith)
  have hi : |inner ℝ (T x : Amb n) (T y : Amb n)| ≤ 1 := by
    simpa using abs_real_inner_le_norm (T x : Amb n) (T y : Amb n)
  have hzinner : |inner ℝ (T x : Amb n) (z y : Amb n)| ≤ B * τ ^ 2 * (1 + d) := by
    rw [← show inner ℝ ((T x : Amb n) - (T y : Amb n)) (z y : Amb n) =
        inner ℝ (T x : Amb n) (z y : Amb n) by
      have hh : inner ℝ (T y : Amb n) (z y : Amb n) = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (z y).property
      rw [inner_sub_left, hh, sub_zero]]
    have h := abs_real_inner_le_norm ((T x : Amb n) - (T y : Amb n)) (z y : Amb n)
    have h' := mul_le_mul (H.pole_dist x y) (show ‖z y‖ ≤ τ by linarith [hz y])
      (norm_nonneg _) (by have := H.B_ge; positivity)
    exact h.trans (h'.trans_eq (by dsimp [d]; ring))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hmul := mul_le_mul hr hi (abs_nonneg _) (by have := H.B_ge; positivity)
  change _ ≤ (2 * B + 1) * τ ^ 2 * (1 + d)
  nlinarith [mul_nonneg (show 0 ≤ (B + 1) * τ ^ 2 by have := H.B_ge; positivity) hd]

theorem quadratic_force (H : QuadraticData g A T p τ B η)
    (x : g.X) (v : Bg.SpinTangent (T x)) (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (ambientQuadratic A ∘ shiftedGraph T p) 0 (Pi.single x v)| ≤
      B ^ 3 * τ ^ 3 := by
  have hz (x : g.X) : ‖(0 : TangentCoords T) x‖ < 1 := by simp
  rw [fderiv_comp 0 ((ambientQuadratic_smooth A).differentiable (by decide) _)
    ((shiftedGraph_smooth (p := p) 0 hz).differentiableAt (by decide)), comp_apply,
    shiftedGraph_first 0 hz, graph_single_velocity 0 hz]
  simp only [Pi.zero_apply, inner_zero_left, zero_div, zero_smul, sub_zero]
  rw [quadratic_first A H.symmetric, Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ y, (B ^ 2 * τ ^ 3) * (|A x y| *
          (1 + siteDist (g.index x) (g.index y) : ℝ)) := by
        apply Finset.sum_le_sum
        intro y _
        have hp : shiftedGraph T p 0 y = (1 - ‖p y‖) • (T y : Amb n) := by
          change movingChart (T := T) 0 y - p y = _
          simp only [movingChart, Pi.zero_apply, Bg.spinGraphChart, norm_zero,
            zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_smul,
            Submodule.coe_zero, add_zero]
          nth_rw 1 [H.radial y]
          simp [sub_smul]
        rw [hp, real_inner_smul_right, abs_mul, abs_mul, abs_sub_comm 1]
        have h := mul_le_mul (H.radial_bound y)
          ((tangent_inner_other x y v hv).trans (H.pole_dist x y)) (abs_nonneg _)
          (by have := H.B_ge; positivity)
        have hh := mul_le_mul_of_nonneg_left h (abs_nonneg (A x y))
        nlinarith
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have := mul_le_mul_of_nonneg_left (H.row x)
          (show 0 ≤ B ^ 2 * τ ^ 3 by have := H.τ_pos; positivity)
        nlinarith
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem graph_inner_error (H : QuadraticData g A T p τ B η)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    let a := inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)
    let b := inner ℝ (z y) w / Real.sqrt (1 - ‖z y‖ ^ 2)
    |inner ℝ ((v : Amb n) - a • (T x : Amb n)) ((w : Amb n) - b • (T y : Amb n)) -
      inner ℝ (v : Amb n) (w : Amb n)| ≤
        (2 * B + 1) * τ ^ 2 * (1 + siteDist (g.index x) (g.index y) : ℝ) := by
  intro a b
  let d := (siteDist (g.index x) (g.index y) : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have ht := H.τ_pos
  have hB := H.B_ge
  have hz' (x : g.X) : ‖z x‖ ≤ 1 / 2 := (hz x).trans (by linarith [H.τ_le])
  have ha : |a| ≤ τ := (graph_velocity_correction x v (hz' x) hv).trans (by linarith [hz x])
  have hb : |b| ≤ τ := (graph_velocity_correction y w (hz' y) hw).trans (by linarith [hz y])
  have hvT := (tangent_inner_other x y v hv).trans (H.pole_dist x y)
  have hwT := (tangent_inner_other y x w hw).trans (H.pole_dist y x)
  rw [Bg.PathGeometry.dist_comm (g.index y) (g.index x)] at hwT
  have hTT : |inner ℝ (T x : Amb n) (T y : Amb n)| ≤ 1 := by
    simpa using abs_real_inner_le_norm (T x : Amb n) (T y : Amb n)
  have he :
      inner ℝ ((v : Amb n) - a • (T x : Amb n)) ((w : Amb n) - b • (T y : Amb n)) -
      inner ℝ (v : Amb n) (w : Amb n) =
      -(a * inner ℝ (T x : Amb n) (w : Amb n)) -
        b * inner ℝ (v : Amb n) (T y : Amb n) +
        a * b * inner ℝ (T x : Amb n) (T y : Amb n) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he]
  have h₁ := abs_add_le (-(a * inner ℝ (T x : Amb n) (w : Amb n)) -
        b * inner ℝ (v : Amb n) (T y : Amb n))
        (a * b * inner ℝ (T x : Amb n) (T y : Amb n))
  have h₂ := abs_add_le (-(a * inner ℝ (T x : Amb n) (w : Amb n)))
    (-(b * inner ℝ (v : Amb n) (T y : Amb n)))
  rw [← sub_eq_add_neg, abs_neg, abs_neg, abs_mul, abs_mul] at h₂
  rw [abs_mul, abs_mul] at h₁
  have hwt : |inner ℝ (T x : Amb n) (w : Amb n)| ≤ B * τ * (1 + d) := by
    rw [real_inner_comm]
    exact hwT
  have hh₁ := mul_le_mul ha hwt (abs_nonneg _) (show 0 ≤ τ by positivity)
  have hh₂ := mul_le_mul hb hvT (abs_nonneg _) ht.le
  have hh₃ := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) ht.le) hTT
    (abs_nonneg _) (by positivity)
  refine h₁.trans ((add_le_add h₂ le_rfl).trans ?_)
  change _ ≤ (2 * B + 1) * τ ^ 2 * (1 + d)
  nlinarith only [hh₁, hh₂, hh₃, mul_nonneg (sq_nonneg τ) hd]

private theorem single_pair (A : Matrix g.X g.X ℝ) (x y : g.X) (V W : Amb n) :
    (∑ i, ∑ j, A i j * inner ℝ ((Pi.single x V : g.X → Amb n) i)
        ((Pi.single y W : g.X → Amb n) j)) =
      A x y * inner ℝ V W := by
  rw [Finset.sum_eq_single x]
  · simp only [Pi.single_eq_same]
    rw [Finset.sum_eq_single y]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem quadratic_acceleration_bound (H : QuadraticData g A T p τ B η)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |∑ i, ∑ j, A i j * inner ℝ
        (iteratedFDeriv ℝ 2 movingChart z ![Pi.single x v, Pi.single y w] i)
        (shiftedGraph T p z j)| ≤
      4 * B * (2 * B + 1) * τ ^ 2 * Real.exp (-η * siteDist (g.index x) (g.index y)) := by
  have hz' (x : g.X) : ‖z x‖ ≤ 1 / 2 := (hz x).trans (by linarith [H.τ_le])
  obtain ⟨a, ha, hacc⟩ := graph_single_acceleration z hz' x y v w hv hw
  rw [hacc]
  by_cases hxy : x = y
  · subst y
    rw [ite_eq_left rfl, Finset.sum_eq_single x]
    · simp only [Pi.single_eq_same, siteDist, sub_self, ZMod.valMinAbs_zero,
        Int.natAbs_zero, add_zero, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ j, (4 * (2 * B + 1) * τ ^ 2) * (|A x j| *
            (1 + siteDist (g.index x) (g.index j) : ℝ)) := by
          apply Finset.sum_le_sum
          intro j _
          rw [real_inner_smul_left, abs_mul, abs_mul]
          have h := mul_le_mul ha (shiftedGraph_radial H z hz x j) (abs_nonneg _)
            (by norm_num)
          have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (A x j))
          nlinarith only [h']
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          have h := mul_le_mul_of_nonneg_left (H.row x)
            (show 0 ≤ 4 * (2 * B + 1) * τ ^ 2 by have := H.B_ge; positivity)
          nlinarith only [h]
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi]
    · simp
  · rw [ite_eq_right hxy]
    simp only [Pi.zero_apply, inner_zero_left, mul_zero, Finset.sum_const_zero, abs_zero]
    have := H.B_ge
    positivity

theorem quadratic_hessian (H : QuadraticData g A T p τ B η)
    (z : TangentCoords T) (hz : ∀ x, ‖z x‖ ≤ τ / 32)
    (x y : g.X) (v : Bg.SpinTangent (T x)) (w : Bg.SpinTangent (T y))
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |iteratedFDeriv ℝ 2 (ambientQuadratic A ∘ shiftedGraph T p) z
      ![Pi.single x v, Pi.single y w] - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
      (5 * B * (2 * B + 1)) * τ ^ 2 * Real.exp (-η * siteDist (g.index x) (g.index y)) := by
  have hz'' (x : g.X) : ‖z x‖ < 1 := (hz x).trans_lt (by linarith [H.τ_le])
  let V := (v : Amb n) -
    (inner ℝ (z x) v / Real.sqrt (1 - ‖z x‖ ^ 2)) • (T x : Amb n)
  let W := (w : Amb n) -
    (inner ℝ (z y) w / Real.sqrt (1 - ‖z y‖ ^ 2)) • (T y : Amb n)
  rw [second_comp_apply (shiftedGraph_smooth z hz'') (ambientQuadratic_smooth A).contDiffAt,
    shiftedGraph_first z hz'', shiftedGraph_second z hz'',
    graph_single_velocity z hz'', graph_single_velocity z hz'',
    quadratic_second_symm A H.symmetric, quadratic_first A H.symmetric, single_pair]
  change |A x y * inner ℝ V W + _ - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤ _
  have herror : |A x y * inner ℝ V W - A x y * inner ℝ (v : Amb n) (w : Amb n)| ≤
      B * (2 * B + 1) * τ ^ 2 * Real.exp (-η * siteDist (g.index x) (g.index y)) := by
    rw [← mul_sub, abs_mul]
    have hh := mul_le_mul_of_nonneg_left (graph_inner_error H z hz x y v w hv hw)
      (abs_nonneg (A x y))
    refine hh.trans ?_
    have hB := H.B_ge
    have he := mul_le_mul_of_nonneg_left (H.entry x y)
      (show 0 ≤ (2 * B + 1) * τ ^ 2 by positivity)
    nlinarith only [he]
  rw [add_sub_right_comm]
  refine (abs_add_le _ _).trans ((add_le_add herror
    (quadratic_acceleration_bound H z hz x y v w hv hw)).trans ?_)
  ring_nf
  rfl

end
end SigmaModel.CompactForce
