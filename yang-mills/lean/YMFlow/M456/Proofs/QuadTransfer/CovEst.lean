module

public import YMFlow.M456.Proofs.QuadTransfer.HessMom
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the expectation of the first and the third term of Bochner's formula

`E_μ[|∇∂Φ_R|² + N²/2|∂Φ_R|²] ≤ ‖𝔮‖²_HS + C(R)(...)` (`integral_cov_le`): `Γ ≈ Γ₀` in `L³`, and `Σ 𝔪𝔪Γ₀Γ₀ = ‖𝔮‖²_HS`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ} {L : ℕ+} {R : ℕ}

/-- The flat value of `Σ𝔪𝔪ΓΓ`. -/
def mmgg0 (R : ℕ) (m : LMat N) : ℝ :=
  ∑ p ∈ bI N R ×ˢ bI N R, ∑ p' ∈ bI N R ×ˢ bI N R, m p.1 p.2 * m p'.1 p'.2 *
    (gram0 R p.1 p'.1 * gram0 R p.2 p'.2)

theorem gram0_eq (x x' : Link ℤ × LieIdx N) : gram0 R x x' = ∑ c ∈ bI N R, d0 x c * d0 x' c := by
  rw [sum_bI]; rfl

theorem W0conj_d0 (hT : Sixth.TreeClaims N) {m : LMat N} (hm : m.SupportedIn R) (c a : Link ℤ × LieIdx N) :
    W0conj m c a = ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y * (d0 x c * d0 y a) := by
  rw [W0conj_eq hm, sum_bI]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_eq_single c.2 (fun i _ hi => Finset.sum_eq_zero fun y _ => by
    simp [d0, Ne.symm hi]) (fun h => absurd (Finset.mem_univ _) h), sum_bI]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [Finset.sum_eq_single a.2 (fun i _ hi => by simp [d0, Ne.symm hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [d0, if_true, mul_one, wco_eq hT]
  ring

/-- `Σ𝔪𝔪Γ₀Γ₀ = ‖𝔮‖²_HS`. -/
theorem mmgg0_eq (hT : Sixth.TreeClaims N) {m : LMat N} (hm : m.SupportedIn R) :
    mmgg0 R m = ((W0conj m).hsNorm.toReal) ^ 2 := by
  rw [hsNorm_sq (W0conj_supportedIn hT hm), mmgg0]
  simp only [gram0_eq]
  rw [← sum_sq_gram (bI N R) (bI N R) m d0, Finset.sum_comm, sum_bI]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  rw [sum_bI]
  exact Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun b _ => by rw [W0conj_d0 hT hm]

theorem abs_gram_le (hL : 2 * R < (L : ℕ)) {x x' : Link ℤ × LieIdx N} (hx : InBox R x.1) (hx' : InBox R x'.1)
    (U : Field (Torus L) (SU N)) : |gram L R x x' U| ≤ cD N R * cD N R := by
  calc _ ≤ ∑ c, |vD (cfun L R x) c U| * cD N R := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun c _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_vD_cfun_le hL hx' c U) (abs_nonneg _))
    _ = (∑ c, |vD (cfun L R x) c U|) * cD N R := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_abs_vD_cfun_le hL hx U) (cD_nonneg N R)

theorem abs_gram0_le {x x' : Link ℤ × LieIdx N} (hx : InBox R x.1) (hx' : InBox R x'.1) :
    |gram0 R x x'| ≤ (bI N R).card * (16 * R * (16 * R)) := by
  rw [gram0_eq, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_d0_le hx c) (abs_d0_le hx' c) (abs_nonneg _) (by positivity)

/-- The bound of `Σ𝔪𝔪(ΓΓ - Γ₀Γ₀)` in `L¹`. -/
def bGG (N R : ℕ) (M bg : ℝ) : ℝ :=
  (bI N R).card * (bI N R).card * ((bI N R).card * (bI N R).card *
    (M * M * (cD N R * cD N R * bg + (bI N R).card * (16 * R * (16 * R)) * bg)))

section Est

variable {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ]

theorem lpLe_mmgg_sub (hL : 2 * R < (L : ℕ)) {m : LMat N} {M bg : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    (hbg : 0 ≤ bg) (hG : ∀ x x' : Link ℤ × LieIdx N, InBox R x.1 → InBox R x'.1 →
      LpLe μ 3 (fun U => gram L R x x' U - gram0 R x x') bg) :
    LpLe μ 1 (fun U => mmgg L R m U - mmgg0 R m) (bGG N R M bg) := by
  have hcD := cD_nonneg N R
  have hG1 := fun x x' hx hx' => LpLe.mono_exp (hG x x' hx hx') (q := 1) (by norm_num)
  have hterm : ∀ p ∈ bI N R ×ˢ bI N R, ∀ p' ∈ bI N R ×ˢ bI N R,
      LpLe μ 1 (fun U => m p.1 p.2 * m p'.1 p'.2 * (gram L R p.1 p'.1 U * gram L R p.2 p'.2 U -
        gram0 R p.1 p'.1 * gram0 R p.2 p'.2))
        (M * M * (cD N R * cD N R * bg + (bI N R).card * (16 * R * (16 * R)) * bg)) := by
    intro p hp p' hp'
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    obtain ⟨h1', h2'⟩ := Finset.mem_product.1 hp'
    rw [mem_bI] at h1 h2 h1' h2'
    have c1 := continuous_gram (N := N) hL h1 h1'
    have c2 := continuous_gram (N := N) hL h2 h2'
    have a1 : LpLe μ 1 (fun U => (gram L R p.1 p'.1 U - gram0 R p.1 p'.1) * gram L R p.2 p'.2 U)
        (cD N R * cD N R * bg) := by
      have h := Lib.Misc.lpLe_const_mul (hG1 p.1 p'.1 h1 h1') (cD N R * cD N R)
      rw [abs_of_nonneg (by positivity)] at h
      refine Lib.Misc.lpLe_of_le h ((c1.sub continuous_const).mul c2).aestronglyMeasurable fun U => ?_
      rw [abs_mul, abs_mul, mul_comm, abs_of_nonneg (by positivity : 0 ≤ cD N R * cD N R)]
      exact mul_le_mul_of_nonneg_right (abs_gram_le hL h2 h2' U) (abs_nonneg _)
    have a2 := LpLe.mono_bound (Lib.Misc.lpLe_const_mul (hG1 p.2 p'.2 h2 h2') (gram0 R p.1 p'.1))
      (mul_le_mul_of_nonneg_right (abs_gram0_le h1 h1') hbg)
    have a3 := Lib.Misc.lpLe_const_mul (LpLe.add le_rfl a1 a2 (by positivity) (by positivity)) (m p.1 p.2 * m p'.1 p'.2)
    have a4 := LpLe.mono_bound a3 (mul_le_mul_of_nonneg_right (by
      rw [abs_mul]; exact mul_le_mul (hM _ _) (hM _ _) (abs_nonneg _) hM0 :
        |m p.1 p.2 * m p'.1 p'.2| ≤ M * M) (by positivity))
    refine Lib.Misc.lpLe_of_le a4 ((((c1.mul c2).sub continuous_const).const_mul _).aestronglyMeasurable) fun U => ?_
    exact le_of_eq (congrArg _ (by ring))
  have h := LpLe.sum (μ := μ) (p := 1) le_rfl (bI N R ×ˢ bI N R) (fun p hp =>
    LpLe.sum le_rfl (bI N R ×ˢ bI N R) (fun p' hp' => hterm p hp p' hp') (fun _ _ => by positivity))
    (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have e : (fun U => mmgg L R m U - mmgg0 R m) = fun U => ∑ p ∈ bI N R ×ˢ bI N R, ∑ p' ∈ bI N R ×ˢ bI N R,
      m p.1 p.2 * m p'.1 p'.2 * (gram L R p.1 p'.1 U * gram L R p.2 p'.2 U -
        gram0 R p.1 p'.1 * gram0 R p.2 p'.2) := funext fun U => by
    simp only [mmgg, mmgg0, ← Finset.sum_sub_distrib, mul_sub]
  rw [e]
  refine LpLe.mono_bound h (le_of_eq ?_)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, bGG]

/-- `Σ_y|c_y| = α^{-1/2}Σ_y|S_y|`. -/
theorem tt_eq {α : ℝ} (hα : 0 < α) (U : Field (Torus L) (SU N)) : tt L N R U = (Real.sqrt α)⁻¹ * ss α R U := by
  have hs : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  rw [tt, ss, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : sv α R y.1 y.2 U = Real.sqrt α * cfun L R y U := (sqrt_mul_cfun α R y U).symm
  rw [h1, abs_mul, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem integral_le_of_pt {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g h : Ω → ℝ} (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) {k c : ℝ}
    (hpt : ∀ x, f x ≤ g x + (k + c * h x)) : ∫ x, f x ∂ν ≤ ∫ x, g x ∂ν + (k + c * ∫ x, h x ∂ν) := by
  have h2 : Integrable (fun x => k + c * h x) ν := (integrable_const k).add (hh.const_mul c)
  calc _ ≤ ∫ x, (g x + (k + c * h x)) ∂ν := integral_mono hf (hg.add h2) hpt
    _ = _ := by
        rw [integral_add hg h2, integral_add (integrable_const k) (hh.const_mul c), integral_const_mul]
        simp

/-- **The expectation of the first and the third term.** -/
theorem integral_cov_le (hL : 2 * R < (L : ℕ)) {m : LMat N} (hm : m.IsSymm) {M bg Bz α : ℝ} (hα : 0 < α)
    (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M) (hbg : 0 ≤ bg) (hBz : 0 ≤ Bz)
    (hG : ∀ x x' : Link ℤ × LieIdx N, InBox R x.1 → InBox R x'.1 →
      LpLe μ 3 (fun U => gram L R x x' U - gram0 R x x') bg)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz) :
    Integrable (fun U => _root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi L R m)) U +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (gradField (Phi L R m) U)) μ ∧
    ∫ U, (_root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi L R m)) U +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (gradField (Phi L R m) U)) ∂μ ≤
      mmgg0 R m + bGG N R M bg + cCov N R M * ((Real.sqrt α)⁻¹ * ((bI N R).card * (4 * R * Bz))) := by
  have hΦ := isSmooth_Phi (N := N) hL m
  have hxc : ∀ a, HS.IsSmooth (xc (gradField (Phi (N := N) L R m)) a) := fun a => by
    have : xc (gradField (Phi (N := N) L R m)) a = vD (Phi L R m) a := funext fun V => cmp_gradField hΦ V a
    rw [this]; exact isSmooth_vD hΦ a
  have hcont : Continuous (fun U => _root_.YMFlow.M2.HSForm.covDerivSq (gradField (Phi (N := N) L R m)) U +
        (N : ℝ) ^ 2 / 2 * HS.vNormSq (gradField (Phi L R m) U)) :=
    (continuous_covDerivSq hxc).add (continuous_const.mul (continuous_vNormSq (continuous_field hxc)))
  have hcI : ∀ {f : Field (Torus L) (SU N) → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 := lpLe_mmgg_sub hL hM0 hM hbg hG
  have hcD := cD_nonneg N R
  have hi1 := LpLe.integrable h1
  have hb1 := Lib.Misc.lpLe_abs_integral_le h1 (by unfold bGG; positivity)
  have h2 : LpLe μ 1 (tt L N R) ((Real.sqrt α)⁻¹ * ((bI N R).card * (4 * R * Bz))) := by
    have h := Lib.Misc.lpLe_const_mul (LpLe.mono_exp (lpLe_ss (N := N) (L := L) hBz hζ) (q := 1) (by norm_num))
      (Real.sqrt α)⁻¹
    rw [abs_of_nonneg (by positivity)] at h
    have e : tt L N R = fun U => (Real.sqrt α)⁻¹ * ss α R U := funext (tt_eq hα)
    rwa [e]
  have hi2 := LpLe.integrable h2
  have hb2 := Lib.Misc.lpLe_abs_integral_le h2 (by positivity)
  refine ⟨hcI hcont, ?_⟩
  have h3 := integral_le_of_pt (hcI hcont) hi1 hi2 (k := mmgg0 R m) (c := cCov N R M) fun U => by
    have := cov_le hL hm hM0 hM U
    linarith
  have h4 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb2) (cCov_nonneg N R hM0)
  have h5 := (le_abs_self _).trans hb1
  linarith

end Est

end YMFlow.M456.Proofs.QuadTransfer
