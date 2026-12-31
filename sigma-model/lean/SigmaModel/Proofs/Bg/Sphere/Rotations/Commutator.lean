module

public import SigmaModel.Proofs.Bg.Sphere.Rotations.Calculus
public import SigmaModel.Proofs.Bg.Sphere.Rotations.Words

/-!
# Weighted commutators for RotWordSymmetric

At L4337 the bracket has generator BA − AB. The extra generator cost at
L3002 and L3269 is bounded by twice the largest site weight.
-/

public section

namespace SigmaModel.Bg.RotationWords

open ContinuousLinearMap

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem rotWord_sub (w : List (Letter ι n)) (F G : (ι → Amb n) → E)
    (hF : ContDiff ℝ w.length F) (hG : ContDiff ℝ w.length G) :
    rotWord w (F - G) = rotWord w F - rotWord w G := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hd (H : (ι → Amb n) → E) (hH : ContDiff ℝ (c :: w).length H) :
        Differentiable ℝ (rotWord w H) :=
      (contDiff_rotWord w H 1 (by
        simpa only [List.length_cons, Nat.add_comm 1 w.length] using hH)).differentiable (by simp)
    have he := ih (hF.of_le (by simp)) (hG.of_le (by simp))
    funext q
    change fderiv ℝ (rotWord w (F - G)) q _ =
      fderiv ℝ (rotWord w F) q (siteGenerator c.1 c.2 q) -
        fderiv ℝ (rotWord w G) q (siteGenerator c.1 c.2 q)
    rw [he, fderiv_sub (hd _ hF q) (hd _ hG q)]
    rfl

private theorem rotWord_smul (w : List (Letter ι n)) (F : (ι → Amb n) → E) (t : ℝ)
    (hF : ContDiff ℝ w.length F) : rotWord w (t • F) = t • rotWord w F := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have hd : Differentiable ℝ (rotWord w F) :=
      (contDiff_rotWord w F 1 (by
        simpa only [List.length_cons, Nat.add_comm 1 w.length] using hF)).differentiable (by simp)
    have he := ih (hF.of_le (by simp))
    funext q
    change fderiv ℝ (rotWord w (t • F)) q _ =
      t • fderiv ℝ (rotWord w F) q (siteGenerator c.1 c.2 q)
    rw [he, fderiv_const_smul (hd q)]
    rfl

private theorem rotWord_zero (w : List (Letter ι n)) : rotWord w (0 : (ι → Amb n) → E) = 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    funext q
    change fderiv ℝ (rotWord w (0 : (ι → Amb n) → E)) q _ = 0
    rw [ih]
    simp

private theorem rotDeriv_smul_letter (x : ι) (A : Amb n →L[ℝ] Amb n) (t : ℝ)
    (F : (ι → Amb n) → E) : rotDeriv x (t • A) F = t • rotDeriv x A F := by
  funext q
  have hg : siteGenerator x (t • A) q = t • siteGenerator x A q := by
    funext y
    by_cases h : y = x
    · subst y
      simp [siteGenerator]
    · simp [siteGenerator, Pi.single_eq_of_ne h]
  simp only [rotDeriv, hg, map_smul, Pi.smul_apply]

private theorem commutator_skew (A B : Amb n →L[ℝ] Amb n)
    (hA : SpinSkew A) (hB : SpinSkew B) : SpinSkew (B * A - A * B) := by
  intro u v
  change inner ℝ (B (A u) - A (B u)) v = -inner ℝ u (B (A v) - A (B v))
  rw [inner_sub_left, inner_sub_right, hB (A u) v, hA u (B v), hA (B u) v, hB u (A v)]
  abel

theorem swap_rotation_bound (r : ℕ) (p s : List (Letter ι n)) (a b : Letter ι n)
    (F : (ι → Amb n) → E) (q : ι → Amb n) (hF : ContDiff ℝ (r + 1 : ℕ) F)
    (hL : (p ++ a :: b :: s).length = r + 1) (weight : ι → ℝ) (K D : ℝ)
    (hK : 1 ≤ K) (hweight : ∀ x, 0 ≤ weight x ∧ weight x ≤ K) (hD : 0 ≤ D)
    (hp : ∀ c ∈ p, SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1)
    (hs : ∀ c ∈ s, SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1)
    (ha : SpinSkew a.2 ∧ ‖a.2‖ ≤ weight a.1)
    (hb : SpinSkew b.2 ∧ ‖b.2‖ ≤ weight b.1)
    (hLower : ∀ l : List (Letter ι n), l.length = r →
      (∀ c ∈ l, SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1) → ‖rotWord l F q‖ ≤ D) :
    ‖rotWord (p ++ a :: b :: s) F q - rotWord (p ++ b :: a :: s) F q‖ ≤ 2 * K * D := by
  have hLt : s.length + 2 ≤ r + 1 := by simp at hL; omega
  have hFs := contDiff_rotWord s F 2 (hF.of_le (by
    exact_mod_cast (show 2 + s.length ≤ r + 1 by omega)))
  have hFa : ContDiff ℝ p.length (rotWord (a :: b :: s) F) :=
    contDiff_rotWord _ F _ (by rwa [← List.length_append, hL])
  have hFb : ContDiff ℝ p.length (rotWord (b :: a :: s) F) :=
    contDiff_rotWord _ F _ (by
      have ht : (p ++ b :: a :: s).length = r + 1 := by simpa using hL
      rwa [← List.length_append, ht])
  rw [rotWord_append, rotWord_append, ← Pi.sub_apply, ← rotWord_sub p _ _ hFa hFb]
  have hbr : rotWord (a :: b :: s) F - rotWord (b :: a :: s) F =
      if a.1 = b.1 then rotDeriv a.1 (b.2 * a.2 - a.2 * b.2) (rotWord s F) else 0 := by
    funext v
    rw [Pi.sub_apply]
    change rotDeriv a.1 a.2 (rotDeriv b.1 b.2 (rotWord s F)) v -
      rotDeriv b.1 b.2 (rotDeriv a.1 a.2 (rotWord s F)) v = _
    have h := RotationCalculus.proof n a.1 b.1 a.2 b.2 (rotWord s F) hFs v
    by_cases hh : a.1 = b.1
    · simpa only [hh, ite_true] using h
    · simpa only [hh, ite_false, Pi.zero_apply] using h
  rw [hbr]
  by_cases h : a.1 = b.1
  · rw [ite_eq_left h]
    let C := b.2 * a.2 - a.2 * b.2
    let d : Letter ι n := (a.1, (2 * K)⁻¹ • C)
    have ht : 0 < 2 * K := by positivity
    have hn : ‖C‖ ≤ 2 * K * weight a.1 := by
      have hnA := ha.2
      have hnB := hb.2
      rw [← h] at hnB
      have hx := (hweight a.1).1
      have hn₁ : ‖b.2 * a.2‖ ≤ K * weight a.1 :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hnB.trans (hweight _).2) hnA (norm_nonneg _) (by linarith))
      have hn₂ : ‖a.2 * b.2‖ ≤ K * weight a.1 :=
        (norm_mul_le _ _).trans
          (mul_le_mul (hnA.trans (hweight _).2) hnB (norm_nonneg _) (by linarith))
      exact (norm_sub_le _ _).trans (by linarith)
    have hd : SpinSkew d.2 ∧ ‖d.2‖ ≤ weight d.1 := by
      refine ⟨?_, ?_⟩
      · intro u v
        change inner ℝ (((2 * K)⁻¹ • C) u) v = -inner ℝ u (((2 * K)⁻¹ • C) v)
        simp only [smul_apply, real_inner_smul_left, real_inner_smul_right]
        rw [commutator_skew _ _ ha.1 hb.1 u v, mul_neg]
      · change ‖(2 * K)⁻¹ • C‖ ≤ weight a.1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul]
        exact (div_le_iff₀ ht).mpr (by simpa only [mul_comm] using hn)
    have hEq : rotDeriv a.1 C (rotWord s F) = (2 * K) • rotWord (d :: s) F := by
      change _ = (2 * K) • rotDeriv a.1 ((2 * K)⁻¹ • C) (rotWord s F)
      rw [rotDeriv_smul_letter, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    have hlen : (p ++ d :: s).length = r := by simp at hL ⊢; omega
    have hAll : ∀ c ∈ p ++ d :: s, SpinSkew c.2 ∧ ‖c.2‖ ≤ weight c.1 := by
      intro c hc
      rcases List.mem_append.mp hc with hcp | hcd
      · exact hp c hcp
      · rcases List.mem_cons.mp hcd with rfl | hcs
        · exact hd
        · exact hs c hcs
    have hFd : ContDiff ℝ p.length (rotWord (d :: s) F) :=
      contDiff_rotWord _ F _ (hF.of_le (by
        rw [← List.length_append, hlen]
        simp))
    rw [hEq, rotWord_smul p _ _ hFd, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, ← rotWord_append]
    exact mul_le_mul_of_nonneg_left (hLower _ hlen hAll) ht.le
  · rw [ite_eq_right h, rotWord_zero, Pi.zero_apply, norm_zero]
    positivity

end SigmaModel.Bg.RotationWords
