module

public import SigmaModel.Proofs.Compact.Force.Geometry
public import SigmaModel.Statements.Compact.Kernels
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Prediction and precision bounds for the force (P2:L1029–1047)
-/

public section

open scoped Matrix

namespace SigmaModel.CompactForce

open Compact

noncomputable section

theorem Q_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid) (Y : g.Y) (x : g.X) :
    0 ≤ g.Q φ Y x := by
  have hr (x : g.X) : 0 ≤ g.raw φ Y x := by
    unfold Grid.raw
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  exact div_nonneg (hr x) (Finset.sum_nonneg fun x _ => hr x)

theorem Q_support (g : Grid) (φ : ℝ → ℝ) (Y : g.Y) (x : g.X) (h : g.index x ≠ Y) :
    g.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, h]

theorem Q_sum_of_mean_ne {φ : ℝ → ℝ} {n : ℕ} {g : Grid}
    (q : Config g.X n) (Y : g.Y) (hm : g.mean φ q Y ≠ 0) :
    ∑ x, g.Q φ Y x = 1 := by
  have hp : ∑ x, g.raw φ Y x ≠ 0 := by
    intro h
    apply hm
    simp [Grid.mean, Grid.Q, h]
  simp only [Grid.Q, ← Finset.sum_div, div_self hp]

theorem Q_le_one {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid)
    (hs : ∀ Y, ∑ x, g.Q φ Y x = 1) (Y : g.Y) (x : g.X) :
    g.Q φ Y x ≤ 1 := by
  rw [← hs Y]
  exact Finset.single_le_sum (fun y _ => Q_nonneg hφ g Y y) (Finset.mem_univ x)

theorem gram_entry (g : Grid) (φ : ℝ → ℝ) (x y : g.X) :
    ((g.Q φ).transpose * g.Q φ) x y = g.Q φ (g.index x) x * g.Q φ (g.index x) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (g.index x)]
  · rfl
  · intro Y _ hY
    simp [Q_support g φ Y x (Ne.symm hY)]
  · simp

theorem gram_row {φ : ℝ → ℝ} (hφ : IsBump φ) (g : Grid)
    (hs : ∀ Y, ∑ x, g.Q φ Y x = 1) (x : g.X) :
    ∑ y, |((g.Q φ).transpose * g.Q φ) x y| ≤ 1 := by
  simp_rw [gram_entry, abs_of_nonneg (mul_nonneg (Q_nonneg hφ g _ _) (Q_nonneg hφ g _ _)),
    ← Finset.mul_sum, hs, mul_one]
  exact Q_le_one hφ g hs _ x

theorem chord_dist {R n : ℕ} {q : Config (Site R R) n} {u : ℝ}
    (hq : ∀ e, chord q e ≤ u) (x y : Site R R) :
    ‖(q y : Amb n) - (q x : Amb n)‖ ≤ u * siteDist x y := by
  apply path_lipschitz (fun x => (q x : Amb n)) ?_ x y
  intro x μ
  have h := hq (x, μ)
  simpa [chord, Bond.tip, norm_sub_rev] using h

theorem inner_unit_sub {n : ℕ} (a b : Sph n) :
    inner ℝ (a : Amb n) (b : Amb n) - 1 = -‖(a : Amb n) - (b : Amb n)‖ ^ 2 / 2 := by
  rw [norm_sub_sq_real, show ‖(a : Amb n)‖ = 1 by simp,
    show ‖(b : Amb n)‖ = 1 by simp]
  ring

theorem predict_radial {n : ℕ} {φ : ℝ → ℝ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : Grid) (K : Matrix g.X g.X ℝ),
      (∀ x, ∑ Y, g.P φ K x Y = 1) →
      g.PredictionBound φ K c C →
      ∀ (u : ℝ), 0 ≤ u → ∀ V : Config g.Y n, (∀ e, chord V e ≤ u) →
      ∀ x, ‖g.predict φ K V x - (V (g.index x) : Amb n)‖ ≤ B * u ∧
        |‖g.predict φ K V x‖ - 1| ≤ B * u ^ 2 := by
  obtain ⟨B₁, hB₁, hmass₁⟩ := radial_moment c hc 1
  obtain ⟨B₂, hB₂, hmass₂⟩ := radial_moment c hc 2
  let D := C * B₁ + (C * B₁) ^ 2 + C * B₂
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro g K Prow hP u hu V hV x
  let a := V (g.index x)
  let p := g.predict φ K V x
  have hp : ∀ Y, |g.P φ K x Y| ≤ C * Real.exp (-c * siteDist (g.index x) Y) := by
    intro Y
    exact le_trans (le_add_of_nonneg_right (by positivity : 0 ≤
      (g.L : ℝ) * |g.P φ K (x + step g.fine g.fine 0) Y - g.P φ K x Y|)) (hP x Y 0)
  have he : p - (a : Amb n) = ∑ Y, g.P φ K x Y • ((V Y : Amb n) - (a : Amb n)) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Prow, one_smul]
    rfl
  have hch (Y : g.Y) : ‖(V Y : Amb n) - (a : Amb n)‖ ≤
      u * siteDist (g.index x) Y := chord_dist hV _ _
  have hlin : ‖p - (a : Amb n)‖ ≤ (C * B₁) * u := by
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ Y, (C * u) * ((1 + (siteDist (g.index x) Y : ℝ)) ^ 1 *
          Real.exp (-c * siteDist (g.index x) Y)) := by
        apply Finset.sum_le_sum
        intro Y _
        rw [norm_smul, Real.norm_eq_abs]
        have h := mul_le_mul (hp Y) (hch Y) (norm_nonneg _) (by positivity)
        refine h.trans ?_
        simp only [pow_one]
        nlinarith [mul_nonneg (mul_nonneg hC.le hu)
          (Real.exp_nonneg (-c * siteDist (g.index x) Y))]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h := mul_le_mul_of_nonneg_left (hmass₁ g.coarse (g.index x)) (mul_nonneg hC.le hu)
        nlinarith
  refine ⟨hlin.trans (mul_le_mul_of_nonneg_right ?_ hu), ?_⟩
  · dsimp [D]
    nlinarith [sq_nonneg (C * B₁), mul_nonneg hC.le hB₂.le]
  have hin : |inner ℝ (p - (a : Amb n)) (a : Amb n)| ≤ C * B₂ * u ^ 2 / 2 := by
    rw [he, sum_inner]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ Y, (C * u ^ 2 / 2) * ((1 + (siteDist (g.index x) Y : ℝ)) ^ 2 *
          Real.exp (-c * siteDist (g.index x) Y)) := by
        apply Finset.sum_le_sum
        intro Y _
        rw [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
          show ‖(a : Amb n)‖ = 1 by simp, one_pow, inner_unit_sub, abs_mul]
        rw [abs_of_nonpos (show -(‖(V Y : Amb n) - (a : Amb n)‖ ^ 2) / 2 ≤ 0 by
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))]
        have h := mul_le_mul (hp Y)
          (pow_le_pow_left₀ (norm_nonneg _) (hch Y) 2)
          (sq_nonneg _) (by positivity)
        have h' : (siteDist (g.index x) Y : ℝ) ^ 2 ≤
            (1 + (siteDist (g.index x) Y : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        calc
          _ ≤ (C * Real.exp (-c * siteDist (g.index x) Y) *
              (u * siteDist (g.index x) Y) ^ 2) / 2 := by nlinarith
          _ ≤ _ := by
            rw [mul_pow]
            calc
              _ = (C * u ^ 2 / 2 * Real.exp (-c * siteDist (g.index x) Y)) *
                  (siteDist (g.index x) Y : ℝ) ^ 2 := by ring
              _ ≤ _ := by
                rw [mul_left_comm _ ((1 + (siteDist (g.index x) Y : ℝ)) ^ 2), mul_comm
                  ((1 + (siteDist (g.index x) Y : ℝ)) ^ 2)]
                exact mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        have h := mul_le_mul_of_nonneg_left (hmass₂ g.coarse (g.index x))
          (show 0 ≤ C * u ^ 2 / 2 by positivity)
        nlinarith
  have hnorm : ‖p‖ ^ 2 - 1 = ‖p - (a : Amb n)‖ ^ 2 +
      2 * inner ℝ (p - (a : Amb n)) (a : Amb n) := by
    have h := norm_add_sq_real (p - (a : Amb n)) (a : Amb n)
    rw [sub_add_cancel, show ‖(a : Amb n)‖ = 1 by simp] at h
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have h' : |‖p‖ ^ 2 - 1| ≤ ((C * B₁) ^ 2 + C * B₂) * u ^ 2 := by
    rw [hnorm]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  have hr : |‖p‖ - 1| ≤ |‖p‖ ^ 2 - 1| := by
    rw [show ‖p‖ ^ 2 - 1 = (‖p‖ - 1) * (‖p‖ + 1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖p‖ + 1 by positivity)]
    nlinarith [mul_nonneg (abs_nonneg (‖p‖ - 1)) (norm_nonneg p)]
  exact hr.trans (h'.trans (mul_le_mul_of_nonneg_right
    (by dsimp [D]; nlinarith [mul_nonneg hC.le hB₁.le]) (sq_nonneg _)))

theorem precision_bounds {φ : ℝ → ℝ} (hφ : IsBump φ) {C c : ℝ}
    (hC : 0 < C) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∀ (g : Grid) (K : Matrix g.X g.X ℝ), g.Legal →
      (∀ Y, ∑ x, g.Q φ Y x = 1) →
      (∀ x y, |K x y| ≤ C * Real.exp (-2 * c * siteDist x y)) →
      (∀ x, ∑ y, |g.A φ K x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤ B) ∧
      ∀ x y, |g.A φ K x y| * (1 + siteDist (g.index x) (g.index y) : ℝ) ≤
        B * Real.exp (-c * siteDist (g.index x) (g.index y)) := by
  obtain ⟨B, hB, hm⟩ := radial_moment (2 * c) (by positivity) 1
  let D := 1 + C * B + C * (1 + c⁻¹)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro g K hg hQ hK
  let d := fun x y : g.X => (siteDist (g.index x) (g.index y) : ℝ)
  let G := (g.Q φ).transpose * g.Q φ
  have hGram (x y : g.X) : |G x y| * (1 + d x y) = |G x y| := by
    by_cases he : g.index y = g.index x
    · simp [d, he, siteDist]
    · simp [G, gram_entry, Q_support g φ (g.index x) y he]
  have hGram' (x y : g.X) : |G x y| ≤ Real.exp (-c * d x y) := by
    by_cases he : g.index y = g.index x
    · simp only [d, he, siteDist, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero,
        add_zero, Nat.cast_zero, mul_zero, Real.exp_zero]
      rw [show G x y = _ from gram_entry g φ x y,
        abs_of_nonneg (mul_nonneg (Q_nonneg hφ g _ _) (Q_nonneg hφ g _ _))]
      exact (mul_le_mul_of_nonneg_right (Q_le_one hφ g hQ _ _) (Q_nonneg hφ g _ _)).trans
        (by simpa using Q_le_one hφ g hQ (g.index x) y)
    · simp [G, gram_entry, Q_support g φ (g.index x) y he, Real.exp_nonneg]
  have hle (x y : g.X) : |g.A φ K x y| ≤ |K x y| + |G x y| := abs_add_le _ _
  have hdist (x y : g.X) : d x y ≤ siteDist x y := by
    dsimp [d]
    exact_mod_cast index_dist_le g hg x y
  constructor
  · intro x
    change ∑ y, |g.A φ K x y| * (1 + d x y) ≤ D
    calc
      _ ≤ ∑ y, (|K x y| + |G x y|) * (1 + d x y) :=
        Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_right (hle x y) (by dsimp [d]; positivity))
      _ = (∑ y, |K x y| * (1 + d x y)) + ∑ y, |G x y| := by
        simp_rw [add_mul, hGram, Finset.sum_add_distrib]
      _ ≤ C * B + 1 := by
        apply add_le_add _ (gram_row hφ g hQ x)
        calc
          _ ≤ ∑ y, C * ((1 + (siteDist x y : ℝ)) ^ 1 *
              Real.exp (-(2 * c) * siteDist x y)) := by
            apply Finset.sum_le_sum
            intro y _
            rw [pow_one]
            have h := mul_le_mul (hK x y)
              (show 1 + d x y ≤ 1 + siteDist x y by linarith [hdist x y])
              (by dsimp [d]; positivity) (by positivity)
            simpa [mul_comm, mul_left_comm, mul_assoc] using h
          _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hm g.fine x) hC.le
      _ ≤ D := by dsimp [D]; nlinarith [mul_nonneg hC.le (show 0 ≤ 1 + c⁻¹ by positivity)]
  · intro x y
    change |g.A φ K x y| * (1 + d x y) ≤ D * Real.exp (-c * d x y)
    have hpos : 0 ≤ d x y := by dsimp [d]; positivity
    have hexp : Real.exp (-2 * c * siteDist x y) ≤
        Real.exp (-c * d x y) * Real.exp (-c * d x y) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr (hdist x y))]
    have hpoly : (1 + d x y) * Real.exp (-c * d x y) ≤ 1 + c⁻¹ := by
      have he := Real.add_one_le_exp (c * d x y)
      have h₀ := Real.exp_pos (c * d x y)
      rw [show -c * d x y = -(c * d x y) by ring, Real.exp_neg]
      rw [← div_eq_mul_inv]
      apply (div_le_iff₀ h₀).2
      have h₁ : 0 ≤ c * d x y := mul_nonneg hc.le hpos
      have h₂ : 1 + d x y ≤ (1 + c⁻¹) * (1 + c * d x y) := by
        have hci := mul_inv_cancel₀ hc.ne'
        have hc' : 0 ≤ c⁻¹ := by positivity
        calc
          _ ≤ 1 + d x y + c * d x y + c⁻¹ := by linarith
          _ = _ := by field_simp; ring
      exact h₂.trans (mul_le_mul_of_nonneg_left (by linarith : 1 + c * d x y ≤ _) (by positivity))
    calc
      _ ≤ (|K x y| + |G x y|) * (1 + d x y) :=
        mul_le_mul_of_nonneg_right (hle x y) (by positivity)
      _ = |K x y| * (1 + d x y) + |G x y| := by rw [add_mul, hGram]
      _ ≤ (C * (1 + c⁻¹) + 1) * Real.exp (-c * d x y) := by
        rw [add_mul, one_mul]
        apply add_le_add _ (hGram' x y)
        calc
          _ ≤ C * Real.exp (-2 * c * siteDist x y) * (1 + d x y) :=
            mul_le_mul_of_nonneg_right (hK x y) (by positivity)
          _ ≤ C * (Real.exp (-c * d x y) * Real.exp (-c * d x y)) * (1 + d x y) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity)
          _ = C * Real.exp (-c * d x y) * ((1 + d x y) * Real.exp (-c * d x y)) := by ring
          _ ≤ _ := by
            have h := mul_le_mul_of_nonneg_left hpoly
              (show 0 ≤ C * Real.exp (-c * d x y) by positivity)
            simpa [mul_assoc, mul_left_comm, mul_comm] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [mul_nonneg hC.le hB.le])
        (Real.exp_nonneg _)

end
end SigmaModel.CompactForce
