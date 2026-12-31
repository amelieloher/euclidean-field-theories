module

public import SigmaModel.Proofs.Cluster.Profile.Profile
public import SigmaModel.Statements.Screen.Decrease
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-! Periodic translation bounds for the coefficient of L6034–L6041. -/

public section

namespace SigmaModel.ScreenCommTwo

private theorem absDist_triangle {m : ℕ} (a b c : ZMod m) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

private theorem absDist_symm {m : ℕ} (a b : ZMod m) :
    (a - b).valMinAbs.natAbs = (b - a).valMinAbs.natAbs := by
  rw [← neg_sub b a, ZMod.natAbs_valMinAbs_neg]

theorem maxDist_triangle {t w : ℕ} (a b c : Site t w) :
    siteMaxDist a c ≤ siteMaxDist a b + siteMaxDist b c := by
  unfold siteMaxDist
  have h₁ := absDist_triangle a.1 b.1 c.1
  have h₂ := absDist_triangle a.2 b.2 c.2
  omega

theorem maxDist_symm {t w : ℕ} (a b : Site t w) :
    siteMaxDist a b = siteMaxDist b a := by
  unfold siteMaxDist
  rw [absDist_symm a.1 b.1, absDist_symm a.2 b.2]

private theorem coord_dist {m : ℕ} (a b c d : ZMod m) :
    |((a - b).valMinAbs.natAbs : ℝ) - ((c - d).valMinAbs.natAbs : ℝ)| ≤
      (a - c).valMinAbs.natAbs + (b - d).valMinAbs.natAbs := by
  have h₁ := absDist_triangle a c b
  have h₂ := absDist_triangle c d b
  have h₃ := absDist_triangle c a d
  have h₄ := absDist_triangle a b d
  rw [absDist_symm d b] at h₂
  rw [absDist_symm c a] at h₃
  have h₅ : (a - b).valMinAbs.natAbs ≤
      (c - d).valMinAbs.natAbs + (a - c).valMinAbs.natAbs + (b - d).valMinAbs.natAbs := by
    omega
  have h₆ : (c - d).valMinAbs.natAbs ≤
      (a - b).valMinAbs.natAbs + (a - c).valMinAbs.natAbs + (b - d).valMinAbs.natAbs := by
    omega
  have r₅ : ((a - b).valMinAbs.natAbs : ℝ) ≤
      (c - d).valMinAbs.natAbs + (a - c).valMinAbs.natAbs + (b - d).valMinAbs.natAbs := by
    exact_mod_cast h₅
  have r₆ : ((c - d).valMinAbs.natAbs : ℝ) ≤
      (a - b).valMinAbs.natAbs + (a - c).valMinAbs.natAbs + (b - d).valMinAbs.natAbs := by
    exact_mod_cast h₆
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def displacement {t w : ℕ} (x y : Site t w) : Amb 2 :=
  WithLp.toLp 2 ![((x.1 - y.1).valMinAbs.natAbs : ℝ), ((x.2 - y.2).valMinAbs.natAbs : ℝ)]

private theorem displacement_norm {t w : ℕ} (x y : Site t w) :
    ‖displacement x y‖ = ‖(WithLp.toLp 2
      ![((x.1 - y.1).valMinAbs : ℝ), ((x.2 - y.2).valMinAbs : ℝ)] : Amb 2)‖ := by
  have h (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  simp only [displacement, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, h, abs_abs]

private theorem displacement_bound {t w : ℕ} (x y : Site t w) :
    (siteMaxDist x y : ℝ) ≤ ‖displacement x y‖ ∧
      ‖displacement x y‖ ≤ 2 * siteMaxDist x y := by
  have h₁ := PiLp.norm_apply_le (displacement x y) (0 : Fin 2)
  have h₂ := PiLp.norm_apply_le (displacement x y) (1 : Fin 2)
  simp only [displacement, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
    Nat.abs_cast] at h₁ h₂
  constructor
  · unfold siteMaxDist
    simp only [Nat.cast_max]
    exact max_le h₁ h₂
  · have hsq := EuclideanSpace.norm_sq_eq (displacement x y)
    simp only [displacement, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, Nat.abs_cast] at hsq
    have h₃ : ((x.1 - y.1).valMinAbs.natAbs : ℝ) ≤ siteMaxDist x y := by
      exact_mod_cast le_max_left _ _
    have h₄ : ((x.2 - y.2).valMinAbs.natAbs : ℝ) ≤ siteMaxDist x y := by
      exact_mod_cast le_max_right _ _
    have h₅ : ‖displacement x y‖ ^ 2 ≤ (2 * (siteMaxDist x y : ℝ)) ^ 2 := by
      unfold displacement
      rw [hsq]
      nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) h₃ 2,
        pow_le_pow_left₀ (Nat.cast_nonneg _) h₄ 2]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) h₅

private theorem displacement_change {t w : ℕ} (x y x' y' : Site t w) :
    ‖displacement x y - displacement x' y'‖ ≤
      2 * ((siteMaxDist x x' : ℝ) + siteMaxDist y y') := by
  have h₁ := coord_dist x.1 y.1 x'.1 y'.1
  have h₂ := coord_dist x.2 y.2 x'.2 y'.2
  let R : ℝ := (siteMaxDist x x' : ℝ) + siteMaxDist y y'
  have bound₁ : |((x.1 - y.1).valMinAbs.natAbs : ℝ) -
      (x'.1 - y'.1).valMinAbs.natAbs| ≤ R := by
    apply h₁.trans
    dsimp [R, siteMaxDist]
    exact_mod_cast Nat.add_le_add (le_max_left _ _) (le_max_left _ _)
  have bound₂ : |((x.2 - y.2).valMinAbs.natAbs : ℝ) -
      (x'.2 - y'.2).valMinAbs.natAbs| ≤ R := by
    apply h₂.trans
    dsimp [R, siteMaxDist]
    exact_mod_cast Nat.add_le_add (le_max_right _ _) (le_max_right _ _)
  have hR : 0 ≤ R := by positivity
  have hsq := EuclideanSpace.norm_sq_eq (displacement x y - displacement x' y')
  simp only [displacement, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at hsq
  have hsq' : ‖displacement x y - displacement x' y'‖ ^ 2 ≤ (2 * R) ^ 2 := by
    unfold displacement
    rw [hsq]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) bound₁ 2,
      pow_le_pow_left₀ (abs_nonneg _) bound₂ 2]
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq'

private theorem profile_radial (χ : Amb 2 → ℝ) (hχ : IsScreenCutoff χ) (u v : ℝ)
    {x y : Amb 2} (hxy : ‖x‖ = ‖y‖) :
    screenProfile χ u v x = screenProfile χ u v y := by
  unfold screenProfile
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change χ (t⁻¹ • x) / t = χ (t⁻¹ • y) / t
  rw [hχ.2.1 (t⁻¹ • x) (t⁻¹ • y) (by simp [norm_smul, hxy])]

private theorem profile_global_lip {f : Amb 2 → ℝ} {u C : ℝ}
    (hu : 0 < u) (hC : 0 ≤ C) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hone : ∀ z, ‖z‖ ≤ u → f z = 1)
    (hder : ∀ z, u ≤ ‖z‖ → ‖iteratedFDeriv ℝ 1 f z‖ ≤ C / u) (x y : Amb 2) :
    |f x - f y| ≤ C / u * ‖x - y‖ := by
  have hbound (z : Amb 2) : ‖fderiv ℝ f z‖ ≤ C / u := by
    by_cases hz : u ≤ ‖z‖
    · rw [← norm_iteratedFDeriv_one]
      exact hder z hz
    · have hopen : IsOpen {z : Amb 2 | ‖z‖ < u} :=
        isOpen_lt continuous_norm continuous_const
      have he : f =ᶠ[nhds z] (fun _ => (1 : ℝ)) := by
        filter_upwards [hopen.eventually_mem (lt_of_not_ge hz)] with a ha
        exact hone a ha.le
      rw [he.fderiv_eq]
      simpa using (div_nonneg hC hu.le)
  exact (convex_univ : Convex ℝ (Set.univ : Set (Amb 2))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (hs.differentiable (by simp)).differentiableAt) (fun z _ => hbound z)
    (Set.mem_univ y) (Set.mem_univ x)

theorem profile_coefficient_bounds (χ : Amb 2 → ℝ) (hχ : IsScreenCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u v : ℝ), 0 < u → Real.exp 1 * u ≤ v →
      ∀ (t w : ℕ), let f := fun x y : Site t w => screenProfileAt (screenProfile χ u v) y x
      (∀ x y, |f x y| ≤ C) ∧
      (∀ x y, 2 * v ≤ siteMaxDist x y → f x y = 0) ∧
      (∀ x y x' y', |f x y - f x' y'| ≤
        2 * C / u * ((siteMaxDist x x' : ℝ) + siteMaxDist y y')) := by
  obtain ⟨C, hC, h⟩ := ScreenProfile.proof χ hχ
  refine ⟨C, hC, ?_⟩
  intro u v hu hv t w f
  obtain ⟨_, hlog, hs, _, hb, hone, hzero, hd⟩ := h u v hu hv
  have hlog₁ : 1 ≤ screenProfileLog u v := by
    unfold screenProfileLog
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hu).2 hv)
  have hd' (z : Amb 2) (hz : u ≤ ‖z‖) :
      ‖iteratedFDeriv ℝ 1 (screenProfile χ u v) z‖ ≤ C / u := by
    refine (hd 1 le_rfl (by decide) z (hu.trans_le hz)).trans ?_
    apply div_le_div_of_nonneg_left hC.le hu
    simp only [pow_one]
    exact hz.trans (le_mul_of_one_le_left (hu.trans_le hz).le hlog₁)
  have lip := profile_global_lip hu hC.le hs hone hd'
  have eval (x y : Site t w) : f x y = screenProfile χ u v (displacement x y) :=
    profile_radial χ hχ u v (displacement_norm x y).symm
  refine ⟨fun x y => hb _, fun x y hxy => ?_, fun x y x' y' => ?_⟩
  · rw [eval]
    exact hzero _ (hxy.trans (displacement_bound x y).1)
  · rw [eval, eval]
    refine (lip _ _).trans ?_
    calc
      _ ≤ C / u * (2 * ((siteMaxDist x x' : ℝ) + siteMaxDist y y')) :=
        mul_le_mul_of_nonneg_left (displacement_change x y x' y') (by positivity)
      _ = _ := by ring

end SigmaModel.ScreenCommTwo
