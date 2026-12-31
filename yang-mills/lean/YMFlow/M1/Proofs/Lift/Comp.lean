module

public import YMFlow.M1.Defs.GaussStep

/-!
# Lift: composition of kernels acting on `ℓ¹` fields (helper of Lift)
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Lift

open YMFlow

theorem comp_act {K K' : Kern} {M : ℝ}
    (hs : ∀ e f, Summable fun g => |K e g * K' g f|)
    (hb : ∀ e f, ∑' g, |K e g * K' g f| ≤ M)
    (B : Field ℤ ℝ) (hB : Summable fun f => |B f|) (e : Link ℤ) :
    (K.comp K').act B e = K.act (K'.act B) e := by
  obtain ⟨G, hGd⟩ : ∃ G : Link ℤ → Link ℤ → ℝ,
      ∀ f g, G f g = |K e g * K' g f| * |B f| :=
    ⟨fun f g => |K e g * K' g f| * |B f|, fun _ _ => rfl⟩
  have hG0 : ∀ f g, 0 ≤ G f g := fun f g => by
    rw [hGd]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hG : Summable (Function.uncurry G) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry G) (fun p => hG0 _ _)).2 ⟨fun f => ?_, ?_⟩
    · simp only [Function.uncurry_apply_pair, hGd]; exact (hs e f).mul_right _
    · refine Summable.of_nonneg_of_le (fun f => tsum_nonneg fun g => hG0 _ _) (fun f => ?_)
        (hB.mul_left M)
      simp only [Function.uncurry_apply_pair, hGd]
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (hb e f) (abs_nonneg _)
  obtain ⟨F, hFd⟩ : ∃ F : Link ℤ → Link ℤ → ℝ,
      ∀ f g, F f g = K e g * K' g f * B f := ⟨fun f g => K e g * K' g f * B f, fun _ _ => rfl⟩
  have hF : Summable (Function.uncurry F) := hG.of_norm_bounded fun p => by
    obtain ⟨f, g⟩ := p
    simp only [Function.uncurry_apply_pair, hFd, hGd, Real.norm_eq_abs, abs_mul]
    exact le_rfl
  have h1 : ∀ f, Summable fun g => F f g := fun f => hF.prod_factor f
  have h2 : ∀ g, Summable fun f => F f g := fun g => hF.prod_symm.prod_factor g
  have hL : (K.comp K').act B e = ∑' f, ∑' g, F f g := by
    unfold Kern.act Kern.comp
    refine tsum_congr fun f => ?_
    simp only [smul_eq_mul, hFd]
    rw [← tsum_mul_right]
  have hR : K.act (K'.act B) e = ∑' g, ∑' f, F f g := by
    unfold Kern.act
    refine tsum_congr fun g => ?_
    simp only [smul_eq_mul, hFd]
    rw [← tsum_mul_left]
    exact tsum_congr fun f => by ring
  rw [hL, hR]
  exact (hF.tsum_comm' h1 h2).symm

end YMFlow.M1.Lift

end
