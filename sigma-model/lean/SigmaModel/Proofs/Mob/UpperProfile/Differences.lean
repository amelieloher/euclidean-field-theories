module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Finite difference bounds for the cutoff in L5573–L5575 and L5653–L5654. -/

public section

namespace SigmaModel.FiniteDifferences

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E]

/-- Iterated differences along a list of additive shifts. -/
@[expose] def differences (f : G → E) : List G → G → E
  | [], x => f x
  | a :: w, x => differences f w (x + a) - differences f w x

theorem differences_add (f g : G → E) (w : List G) (x : G) :
    differences (f + g) w x = differences f w x + differences g w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => simp only [differences, ih]; abel

theorem differences_translate (f : G → E) (a : G) (w : List G) (x : G) :
    differences (fun y => f (y + a)) w x = differences f w (x + a) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp only [differences, ih, add_right_comm x b a]

theorem differences_cons_last (f : G → E) (a : G) (w : List G) (x : G) :
    differences (fun y => f (y + a) - f y) w x = differences f (a :: w) x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    simp only [differences, ih, add_right_comm x b a]
    abel

/-- Differences commute with affine changes of the additive variable. -/
theorem differences_affine {H : Type*} [AddCommGroup H] (f : H → E) (p : G →+ H)
    (c : H) (w : List G) (x : G) :
    differences (fun y => f (p y + c)) w x =
      differences f (w.map p) (p x + c) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [differences, List.map_cons, ih, map_add, add_right_comm (p x) (p a) c]

section Real

/-- Differentiating a finite difference of a smooth one-variable function. -/
theorem differences_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (w : List ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (differences f w) := by
  induction w with
  | nil => exact hf
  | cons a w ih =>
    change ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => differences f w (x + a) - differences f w x)
    exact (ih.comp (contDiff_id.add contDiff_const)).sub ih

theorem deriv_differences {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (w : List ℝ) :
    deriv (differences f w) = differences (deriv f) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hs := differences_smooth hf w
    ext x
    change deriv (fun y => differences f w (y + a) - differences f w y) x = _
    have h1 : DifferentiableAt ℝ (fun y => differences f w (y + a)) x :=
      (hs.comp (contDiff_id.add contDiff_const)).differentiable (by simp) x
    have h2 := hs.differentiable (by simp) x
    rw [show (fun y => differences f w (y + a) - differences f w y) =
      (fun y => differences f w (y + a)) - differences f w from rfl, deriv_sub h1 h2,
      deriv_comp_add_const, ih]
    rfl

/-- The mean value estimate for any list of shifts and a uniform derivative bound. -/
theorem differences_le_of_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (w : List ℝ) {C δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ a ∈ w, ‖a‖ ≤ δ)
    (hC : ∀ x, ‖iteratedDeriv w.length f x‖ ≤ C) :
    ∀ x, ‖differences f w x‖ ≤ C * δ ^ w.length := by
  induction w generalizing f with
  | nil => simpa [differences] using hC
  | cons a w ih =>
    intro x
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    have hb : ∀ y, ‖deriv (differences f w) y‖ ≤ C * δ ^ w.length := by
      rw [deriv_differences hf]
      exact ih hd (fun b hb => hw b (by simp [hb]))
        (by simpa only [List.length_cons, iteratedDeriv_succ'] using hC)
    have hs := differences_smooth hf w
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := differences f w) (s := Set.univ)
      (fun y _ => hs.differentiable (by simp) y) (fun y _ => hb y)
      (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ x) (Set.mem_univ (x + a))
    simp only [add_sub_cancel_left] at hm
    change ‖differences f w (x + a) - differences f w x‖ ≤ _
    rw [List.length_cons, pow_succ, ← mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left (hw a (by simp))
      (mul_nonneg (le_trans (norm_nonneg _) (hC 0)) (pow_nonneg hδ _)))

end Real

section Product

variable {A : Type*} [NormedRing A]

/-- Discrete Leibniz estimate, with a common factor per difference. -/
theorem differences_mul_bound (S : Set G) (w : List G)
    (hw : ∀ a ∈ w, a ∈ S) (f g : G → A) {F H K : ℝ}
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hf : ∀ v : List G, v.length ≤ w.length → (∀ a ∈ v, a ∈ S) →
      ∀ x, ‖differences f v x‖ ≤ F * K ^ v.length)
    (hg : ∀ v : List G, v.length ≤ w.length → (∀ a ∈ v, a ∈ S) →
      ∀ x, ‖differences g v x‖ ≤ H * K ^ v.length) :
    ∀ x, ‖differences (f * g) w x‖ ≤ F * H * (2 * K) ^ w.length := by
  induction w generalizing f g F H with
  | nil =>
    intro x
    simpa [differences] using
      (norm_mul_le (f x) (g x)).trans
        (mul_le_mul (by simpa [differences] using hf [] (by simp) (by simp) x)
          (by simpa [differences] using hg [] (by simp) (by simp) x)
          (norm_nonneg _) hF)
  | cons a w ih =>
    intro x
    have ha := hw a (by simp)
    have hw' : ∀ b ∈ w, b ∈ S := fun b hb => hw b (by simp [hb])
    let df := fun y => f (y + a) - f y
    let dg := fun y => g (y + a) - g y
    let tg := fun y => g (y + a)
    have hprod : (fun y => (f * g) (y + a) - (f * g) y) = df * tg + f * dg := by
      ext y
      simp only [Pi.mul_apply, Pi.add_apply, df, dg, tg, sub_mul, mul_sub]
      abel
    have hdf : ∀ v : List G, v.length ≤ w.length → (∀ b ∈ v, b ∈ S) →
        ∀ y, ‖differences df v y‖ ≤ (F * K) * K ^ v.length := by
      intro v hv hvs y
      dsimp only [df]
      rw [differences_cons_last]
      simpa [pow_succ, mul_assoc, mul_comm K, mul_left_comm K] using
        hf (a :: v) (by simpa using hv) (by simpa [ha] using hvs) y
    have hdg : ∀ v : List G, v.length ≤ w.length → (∀ b ∈ v, b ∈ S) →
        ∀ y, ‖differences dg v y‖ ≤ (H * K) * K ^ v.length := by
      intro v hv hvs y
      dsimp only [dg]
      rw [differences_cons_last]
      simpa [pow_succ, mul_assoc, mul_comm K, mul_left_comm K] using
        hg (a :: v) (by simpa using hv) (by simpa [ha] using hvs) y
    have ht : ∀ v : List G, v.length ≤ w.length → (∀ b ∈ v, b ∈ S) →
        ∀ y, ‖differences tg v y‖ ≤ H * K ^ v.length := by
      intro v hv hs y
      dsimp only [tg]
      rw [differences_translate]
      exact hg v (by simpa using hv.trans (Nat.le_succ _)) hs _
    have h1 := ih hw' df tg (mul_nonneg hF hK) hH hdf ht x
    have h2 := ih hw' f dg hF (mul_nonneg hH hK)
      (fun v hv => hf v (by simpa using hv.trans (Nat.le_succ _))) hdg x
    rw [← differences_cons_last, hprod, differences_add]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by simp only [List.length_cons, pow_succ]; ring

end Product

end SigmaModel.FiniteDifferences

