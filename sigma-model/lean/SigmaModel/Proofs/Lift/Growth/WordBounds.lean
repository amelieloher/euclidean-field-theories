module

public import SigmaModel.Proofs.Loc.Near.Ambient
public import SigmaModel.Proofs.Spin.Smoothing.Patch
public import SigmaModel.Proofs.Bg.Sphere.Calculus.HorizontalGenerator

/-! Rotation-word calculus for the polynomial growth estimate of L3995, L4064 and L4100. -/

public section

namespace SigmaModel.LiftGrowth

open Bg Classical

variable {I : Type} [Fintype I] [inst : DecidableEq I] {n : ℕ}

theorem plane_unit (a : RotPlane n) :
    SpinSkew (planeGenerator a) ∧ ‖planeGenerator a‖ ≤ 1 := by
  let u : Amb n := EuclideanSpace.single a.1.1 1
  let v : Amb n := EuclideanSpace.single a.1.2 1
  have hu : ‖u‖ = 1 := by simp [u]
  let q : Sph n := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  have hv : inner ℝ (q : Amb n) v = 0 := by
    change inner ℝ u v = 0
    simp [u, v, EuclideanSpace.inner_single_left, a.2.ne]
  obtain ⟨hs, _, hn, _⟩ := HorizontalGenerator.proof n q v hv
  exact ⟨hs, hn.le.trans (by simp [v])⟩

theorem word_smooth (w : LocWord I n) {F : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) : ContDiff ℝ (⊤ : ENat) (rotWord w F) := by
  induction w with
  | nil => exact hF
  | cons a w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply (siteGenerator a.1 a.2).contDiff

theorem word_trace (w : LocWord I n) (hw : w.IsUnit) (q : Config I n)
    {F : (I → Amb n) → ℝ} (hF : ContDiff ℝ (⊤ : ENat) F) :
    locWordDeriv w (fun p => F (ambientConfig p)) q =
      rotWord w F (ambientConfig q) := by
  have e := LocNear.ambient_word_jet w hw q _ F (fun _ => rfl)
    (hF.of_le (by simp)).contDiffAt
  have hi : inst = Classical.decEq I := Subsingleton.elim _ _
  rw [hi]
  exact e

theorem word_sum {J : Type*} (s : Finset J) (w : LocWord I n)
    (F : J → (I → Amb n) → ℝ) (hF : ∀ j ∈ s, ContDiff ℝ (⊤ : ENat) (F j)) :
    rotWord w (fun q => ∑ j ∈ s, F j q) = fun q => ∑ j ∈ s, rotWord w (F j) q := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rotWord, ih]
    funext q
    simp only [rotDeriv, fderiv_fun_sum fun j hj =>
      ((word_smooth w (hF j hj)).differentiable (by simp)).differentiableAt,
      sum_apply]

theorem word_add (w : LocWord I n) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) :
    rotWord w (fun q => F q + G q) = fun q => rotWord w F q + rotWord w G q := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rotWord, ih]
    funext q
    rw [rotDeriv, fderiv_fun_add
      ((word_smooth w hF).differentiable (by simp)).differentiableAt
      ((word_smooth w hG).differentiable (by simp)).differentiableAt,
      add_apply]
    rfl

theorem word_sub (w : LocWord I n) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G) :
    rotWord w (fun q => F q - G q) = fun q => rotWord w F q - rotWord w G q := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [rotWord, ih]
    funext q
    rw [rotDeriv, fderiv_fun_sub
      ((word_smooth w hF).differentiable (by simp)).differentiableAt
      ((word_smooth w hG).differentiable (by simp)).differentiableAt,
      sub_apply]
    rfl

/-- A fixed order of rotations on a product costs at most two terms per letter. -/
theorem word_mul_bound (m : ℕ) {F G : (I → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) (hG : ContDiff ℝ (⊤ : ENat) G)
    {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hf : ∀ w : LocWord I n, w.length ≤ m → w.IsUnit → ∀ q : Config I n,
      |rotWord w F (ambientConfig q)| ≤ A)
    (hg : ∀ w : LocWord I n, w.length ≤ m → w.IsUnit → ∀ q : Config I n,
      |rotWord w G (ambientConfig q)| ≤ B)
    (w : LocWord I n) (hw : w.IsUnit) (hl : w.length ≤ m) (q : Config I n) :
    |rotWord w (fun v => F v * G v) (ambientConfig q)| ≤ 2 ^ w.length * A * B := by
  induction w using List.reverseRecOn generalizing m F G with
  | nil => simpa [rotWord] using abs_mul (F (ambientConfig q)) (G (ambientConfig q)) ▸
      mul_le_mul (hf [] (by simp) hw q) (hg [] (by simp) hw q) (abs_nonneg _) hA
  | append_singleton w a ih =>
    have ha : LocWord.IsUnit [a] := fun c hc => hw c (List.mem_append_right _ hc)
    have hw' : LocWord.IsUnit w := fun c hc => hw c (List.mem_append_left _ hc)
    have he : rotWord [a] (fun v => F v * G v) =
        fun v => rotWord [a] F v * G v + F v * rotWord [a] G v := by
      funext v
      simp only [rotWord, rotDeriv, fderiv_fun_mul
        (hF.differentiable (by simp)).differentiableAt
        (hG.differentiable (by simp)).differentiableAt,
        add_apply, smul_apply, smul_eq_mul]
      ring
    rw [RotationWords.rotWord_append, he, word_add w
      ((word_smooth [a] hF).mul hG) (hF.mul (word_smooth [a] hG))]
    have hwlen : w.length ≤ m - 1 := by simp at hl; omega
    have extF (u : LocWord I n) (hu : u.length ≤ m - 1) (hunit : u.IsUnit)
        (z : Config I n) : |rotWord u (rotWord [a] F) (ambientConfig z)| ≤ A := by
      rw [← RotationWords.rotWord_append]
      exact hf _ (by simp at hl ⊢; omega)
        (fun c hc => (List.mem_append.mp hc).elim (hunit c) (ha c)) z
    have extG (u : LocWord I n) (hu : u.length ≤ m - 1) (hunit : u.IsUnit)
        (z : Config I n) : |rotWord u (rotWord [a] G) (ambientConfig z)| ≤ B := by
      rw [← RotationWords.rotWord_append]
      exact hg _ (by simp at hl ⊢; omega)
        (fun c hc => (List.mem_append.mp hc).elim (hunit c) (ha c)) z
    have h₁ := ih (m - 1) (word_smooth [a] hF) hG extF
      (fun u hu => hg u (hu.trans (Nat.sub_le _ _))) hw' hwlen
    have h₂ := ih (m - 1) hF (word_smooth [a] hG)
      (fun u hu => hf u (hu.trans (Nat.sub_le _ _))) extG hw' hwlen
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    simp [pow_succ]
    ring

/-- Words of rotations on a restricted function either vanish or restrict to the same length. -/
theorem word_restrict {J : Type} [Fintype J] [DecidableEq J] (e : J ↪ I)
    (w : LocWord I n) (hw : w.IsUnit) {F : (J → Amb n) → ℝ}
    (hF : ContDiff ℝ (⊤ : ENat) F) :
    rotWord w (F ∘ SpinSmoothing.patchRestriction e) = 0 ∨
      ∃ u : LocWord J n, u.length = w.length ∧ u.IsUnit ∧
        (∀ a ∈ w, a.1 ∈ Set.range e) ∧
        rotWord w (F ∘ SpinSmoothing.patchRestriction e) =
          rotWord u F ∘ SpinSmoothing.patchRestriction e := by
  induction w with
  | nil => exact Or.inr ⟨[], rfl, by simp [LocWord.IsUnit], by simp, rfl⟩
  | cons a w ih =>
    rcases ih (fun c hc => hw c (List.mem_cons_of_mem _ hc)) with h | ⟨u, hl, hu, hr, he⟩
    · left
      rw [rotWord, h]
      funext v
      simp [rotDeriv, show (0 : (I → Amb n) → ℝ) = (fun _ => 0) from rfl]
    · by_cases ha : a.1 ∈ Set.range e
      · obtain ⟨j, hj⟩ := ha
        right
        refine ⟨(j, a.2) :: u, by simp [hl], ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hw a (List.mem_cons_self ..)
          · exact hu c hc
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact ⟨j, hj⟩
          · exact hr c hc
        · funext v
          simp only [rotWord, he, ← hj, Function.comp_apply]
          exact SpinSmoothing.rotDeriv_restrict_hit e j a.2 _ _
            ((word_smooth u hF).differentiable (by simp)).differentiableAt
      · left
        funext v
        simp only [rotWord, he, Pi.zero_apply]
        exact SpinSmoothing.rotDeriv_restrict_miss e a.1 a.2 _ _
          ((word_smooth u hF).differentiable (by simp)).differentiableAt ha

end SigmaModel.LiftGrowth
