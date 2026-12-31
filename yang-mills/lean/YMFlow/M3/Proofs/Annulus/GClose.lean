module

public import YMFlow.M3.Proofs.Annulus.GPhase
public import YMFlow.M3.Proofs.Annulus.LineAtoms
public import YMFlow.M3.Proofs.Annulus.LineTail
public import YMFlow.Lib.Taylor.Taylor37

/-!
# l.annulus, helper: lattice frames close to continuum lines at one point (B:976-982)

On the annulus `R/4 ≤ |y| ≤ 4R` a continuum line `L` of degree `-m` has `MR(L(y)) ≤ C R^{-m}` (`mr_line`), and a lattice
frame `F` which agrees with `L` at a point `y'` with `‖y' - y‖ ≤ 1` up to a remainder of l.kernels (i) of exponent
`-m-2` has `MR(F - L(y)) ≤ C R^{-m-1}` (`mr_close`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.SUChart
open YMFlow.Lib.Ward (T3 tT)

variable {N : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : ℝ → Set E} {e : ℤ} {k : ℕ} {f : ℝ → E → ℝ}

lemma BdR.val (hf : BdR O e k f) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ y ∈ O R, |f R y| ≤ C * (R ^ e * Real.log R ^ k) := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C, hC0, fun R hR y hy => ?_⟩
  have := (hC R hR).2.2.2 y hy 0 (by norm_num)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at this

lemma BdR.lip (hf : BdR O e k f) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ y y', segment ℝ y y' ⊆ O R →
      |f R y' - f R y| ≤ C * (R ^ e * Real.log R ^ k) * R⁻¹ * ‖y' - y‖ := by
  obtain ⟨C, hC0, hC⟩ := hf
  refine ⟨C, hC0, fun R hR y y' hs => ?_⟩
  have hB := hC R hR
  have hd : ∀ z ∈ segment ℝ y y', DifferentiableAt ℝ (f R) z := fun z hz =>
    (hB.cdAt (hs hz) (q := 1) (by norm_num)).differentiableAt (by norm_num)
  have hb : ∀ z ∈ segment ℝ y y', ‖fderiv ℝ (f R) z‖ ≤ C * (R ^ e * Real.log R ^ k) * R⁻¹ := fun z hz => by
    have := hB.2.2.2 z (hs hz) 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one, pow_one] at this
  have := (convex_segment y y').norm_image_sub_le_of_norm_fderiv_le hd hb (left_mem_segment ℝ y y')
    (right_mem_segment ℝ y y')
  rwa [Real.norm_eq_abs] at this

end

lemma seg_OA {R : ℝ} (hR : 32 ≤ R) {y y' : Dir → ℝ} (h1 : R / 4 ≤ enorm4 y) (h2 : enorm4 y ≤ 4 * R)
    (hy : ‖y' - y‖ ≤ 1) : segment ℝ y y' ⊆ OA (1 / 8) 8 R := by
  intro w hw
  rw [segment_eq_image'] at hw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
  have hn : enorm4 (θ • (y' - y)) ≤ 2 := by
    refine (Lib.Poly.enorm4_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
    nlinarith [norm_nonneg (y' - y)]
  have a1 := YMFlow.Lib.Taylor.enorm4_add_le y (θ • (y' - y))
  have a2 := YMFlow.Lib.Taylor.enorm4_add_le (y + θ • (y' - y)) (-(θ • (y' - y)))
  rw [add_neg_cancel_right, YMFlow.Lib.Taylor.enorm4_neg] at a2
  exact ⟨by linarith, by linarith⟩

/-- `nR` from bounds `|aⱼ| ≤ B R^{2j}`. -/
lemma nR_le3 {R B : ℝ} (hR : 0 < R) {a : T3} (h : ∀ j : Fin 3, |a j| ≤ B * R ^ (2 * (j : ℕ))) : nR R a ≤ 3 * B := by
  unfold nR
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one] at h0 h1 h2
  have r2 : |a 1| / R ^ 2 ≤ B := by rw [div_le_iff₀ (by positivity)]; simpa using h1
  have r4 : |a 2| / R ^ 4 ≤ B := by rw [div_le_iff₀ (by positivity)]; simpa using h2
  linarith

/-- **Bounds of a continuum line on the annuli** `R/8 < |y| < 8R`, for the orders `j ≤ 2`. -/
def CLine (m : ℕ) (L : ℝ → ℝ → (Dir → ℝ) → LieEnd N) : Prop :=
  (∀ R, 32 ≤ R → ∀ y, y ≠ 0 → Lib.Taylor.SmoothM fun t => L t R y) ∧
  ∀ (j : Fin 3) (α β : LieIdx N),
    BdR (OA (1 / 8) 8) (-(m : ℤ) + 2 * ((j : ℕ) : ℤ)) 0 (fun R y => taylorCoeff j (fun t => L t R y α β))

lemma zpow_jm {R : ℝ} (hR : 0 < R) (m : ℕ) (j : ℕ) :
    R ^ (-(m : ℤ) + 2 * (j : ℤ)) = (R ^ m)⁻¹ * R ^ (2 * j) := by
  rw [zpow_add₀ hR.ne', zpow_neg, zpow_natCast, show (2 : ℤ) * (j : ℤ) = ((2 * j : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

/-- The constant of a family of bounds over `j, α, β`. -/
lemma uniform_C {P : Fin 3 → LieIdx N → LieIdx N → ℝ → Prop} (hP : ∀ j α β, ∃ C, 0 ≤ C ∧ P j α β C)
    (hmono : ∀ j α β C C', C ≤ C' → P j α β C → P j α β C') : ∃ C, 0 ≤ C ∧ ∀ j α β, P j α β C := by
  choose C hC0 hC using hP
  refine ⟨∑ j, ∑ α, ∑ β, C j α β, Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 j a b, fun j α β => hmono j α β _ _ ?_ (hC j α β)⟩
  calc C j α β ≤ ∑ β', C j α β' := Finset.single_le_sum (fun b _ => hC0 j α b) (Finset.mem_univ β)
    _ ≤ ∑ α', ∑ β', C j α' β' := Finset.single_le_sum (f := fun α' => ∑ β', C j α' β')
        (fun a _ => Finset.sum_nonneg fun b _ => hC0 j a b) (Finset.mem_univ α)
    _ ≤ _ := Finset.single_le_sum (f := fun j' => ∑ α', ∑ β', C j' α' β')
        (fun j _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hC0 j a b) (Finset.mem_univ j)

/-- **The size of a continuum line** on the annulus. -/
lemma mr_line {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N} (hL : CLine m L) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R, MR R (tM fun t => L t R y) ≤ C * (R ^ m)⁻¹ := by
  obtain ⟨C, hC0, hC⟩ := uniform_C (P := fun j α β C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      |taylorCoeff j (fun t => L t R y α β)| ≤ C * (R ^ (-(m : ℤ) + 2 * ((j : ℕ) : ℤ)) * Real.log R ^ 0))
    (fun j α β => (hL.2 j α β).val) (fun j α β C C' h hP R hR y hy => (hP R hR y hy).trans
      (mul_le_mul_of_nonneg_right h (by have : 0 < R := by linarith
                                        positivity)))
  refine ⟨Fintype.card (LieIdx N) ^ 2 * (3 * C), mul_nonneg (by positivity) (by linarith), fun R hR y hy => ?_⟩
  have hR0 : 0 < R := by linarith
  have hb : ∀ α β, nR R (tM (fun t => L t R y) α β) ≤ 3 * (C * (R ^ m)⁻¹) := fun α β => by
    refine nR_le3 hR0 fun j => ?_
    have := hC j α β R hR y hy
    rw [pow_zero, mul_one, zpow_jm hR0] at this
    calc |tM (fun t => L t R y) α β j| = |taylorCoeff j (fun t => L t R y α β)| := rfl
      _ ≤ _ := this
      _ = _ := by ring
  calc MR R (tM fun t => L t R y) ≤ ∑ _α : LieIdx N, ∑ _β : LieIdx N, 3 * (C * (R ^ m)⁻¹) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hb α β
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- **A lattice frame close to a continuum line**: if `F` agrees with `L(y')` up to remainders of l.kernels (i) of
exponent `-m-2`, then `MR(F - L(y)) ≤ C R^{-m-1}` for `R/4 ≤ |y| ≤ 4R` and `‖y' - y‖ ≤ 1`. -/
lemma mr_close_R {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N} (hL : CLine m L)
    {Fn : ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hFn : ∀ (j : Fin 3) α β, BdR (OA (1 / 8) 8) (-((m : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) 1 (fun R => Fn R j α β)) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ, R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 →
      ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - L t R y') α β) = Fn R j α β y') →
      MR R (tM F - tM fun t => L t R y) ≤ C * (R ^ m)⁻¹ * R⁻¹ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := uniform_C (P := fun j α β C => ∀ R, 32 ≤ R → ∀ y ∈ OA (1 / 8) 8 R,
      |Fn R j α β y| ≤ C * (R ^ (-((m : ℤ) + 2) + 2 * ((j : ℕ) : ℤ)) * Real.log R ^ 1))
    (fun j α β => (hFn j α β).val)
    (fun j α β C C' h hP R hR y hy => (hP R hR y hy).trans
      (mul_le_mul_of_nonneg_right h (by have : 0 < R := by linarith
                                        have : 0 < Real.log R := Real.log_pos (by linarith)
                                        positivity)))
  obtain ⟨C₂, hC₂0, hC₂⟩ := uniform_C (P := fun j α β C => ∀ R, 32 ≤ R → ∀ y y', segment ℝ y y' ⊆ OA (1 / 8) 8 R →
      |taylorCoeff j (fun t => L t R y' α β) - taylorCoeff j (fun t => L t R y α β)| ≤
        C * (R ^ (-(m : ℤ) + 2 * ((j : ℕ) : ℤ)) * Real.log R ^ 0) * R⁻¹ * ‖y' - y‖)
    (fun j α β => (hL.2 j α β).lip)
    (fun j α β C C' h hP R hR y y' hs => (hP R hR y y' hs).trans
      (by have : 0 < R := by linarith
          have := norm_nonneg (y' - y)
          gcongr))
  refine ⟨Fintype.card (LieIdx N) ^ 2 * (3 * (C₁ + C₂)), mul_nonneg (by positivity) (by linarith),
    fun R hR y y' hy1 hy2 hyy F hF hag => ?_⟩
  have hR0 : 0 < R := by linarith
  have hs := seg_OA hR hy1 hy2 hyy
  have hy' : y' ∈ OA (1 / 8) 8 R := hs (right_mem_segment ℝ y y')
  have hy'0 : y' ≠ 0 := ne_zero_of_enorm4 ((by positivity : (0 : ℝ) < 1 / 8 * R).trans hy'.1)
  have hlog : Real.log R ≤ R := (Real.log_le_sub_one_of_pos hR0).trans (by linarith)
  have hb : ∀ α β, nR R ((tM F - tM fun t => L t R y) α β) ≤ 3 * ((C₁ + C₂) * ((R ^ m)⁻¹ * R⁻¹)) := fun α β => by
    refine nR_le3 hR0 fun j => ?_
    have hj : (j : ℕ) ≤ 2 := by omega
    have e1 : (tM F - tM fun t => L t R y) α β j =
        Fn R j α β y' + (taylorCoeff j (fun t => L t R y' α β) - taylorCoeff j (fun t => L t R y α β)) := by
      rw [← hag j α β]
      simp only [Pi.sub_apply, T3.sub_apply, tM, YMFlow.Lib.Ward.tT_apply, Matrix.sub_apply]
      rw [YMFlow.Lib.Taylor.taylorCoeff_sub (hF α β) (hL.1 R hR y' hy'0 α β) hj]
      ring
    rw [e1]
    have b1 := hC₁ j α β R hR y' hy'
    have b2 := hC₂ j α β R hR y y' hs
    rw [zpow_add₀ hR0.ne', zpow_neg, zpow_add₀ hR0.ne', zpow_natCast, pow_one,
      show (2 : ℤ) * ((j : ℕ) : ℤ) = ((2 * (j : ℕ) : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at b1
    rw [zpow_jm hR0, pow_zero, mul_one] at b2
    have q1 : (R ^ (2 : ℤ))⁻¹ * Real.log R ≤ R⁻¹ := by
      rw [zpow_two, mul_inv, mul_assoc, inv_mul_le_iff₀ hR0]
      calc R⁻¹ * Real.log R ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 1 := inv_mul_cancel₀ hR0.ne'
        _ ≤ R * R⁻¹ := by rw [mul_inv_cancel₀ hR0.ne']
    have p0 : 0 ≤ (R ^ m)⁻¹ * R ^ (2 * (j : ℕ)) := by positivity
    have b1' : |Fn R j α β y'| ≤ C₁ * ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * R⁻¹ := by
      refine b1.trans ?_
      have : (R ^ m * R ^ (2 : ℤ))⁻¹ * R ^ (2 * (j : ℕ)) * Real.log R =
          ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * ((R ^ (2 : ℤ))⁻¹ * Real.log R) := by rw [mul_inv]; ring
      rw [this, mul_assoc C₁ _ R⁻¹]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left q1 p0) hC₁0
    have b2' : |taylorCoeff j (fun t => L t R y' α β) - taylorCoeff j (fun t => L t R y α β)| ≤
        C₂ * ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * R⁻¹ := by
      refine b2.trans ?_
      have : 0 ≤ C₂ * ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * R⁻¹ := by positivity
      nlinarith
    calc |Fn R j α β y' + (taylorCoeff j (fun t => L t R y' α β) - taylorCoeff j (fun t => L t R y α β))|
        ≤ |Fn R j α β y'| + |taylorCoeff j (fun t => L t R y' α β) - taylorCoeff j (fun t => L t R y α β)| :=
          abs_add_le _ _
      _ ≤ C₁ * ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * R⁻¹ + C₂ * ((R ^ m)⁻¹ * R ^ (2 * (j : ℕ))) * R⁻¹ :=
          add_le_add b1' b2'
      _ = (C₁ + C₂) * ((R ^ m)⁻¹ * R⁻¹) * R ^ (2 * (j : ℕ)) := by ring
  calc MR R (tM F - tM fun t => L t R y) ≤
        ∑ _α : LieIdx N, ∑ _β : LieIdx N, 3 * ((C₁ + C₂) * ((R ^ m)⁻¹ * R⁻¹)) :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hb α β
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma mr_close {m : ℕ} {L : ℝ → ℝ → (Dir → ℝ) → LieEnd N} (hL : CLine m L)
    {Fn : Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hFn : ∀ (j : Fin 3) α β, IsFundSolBound (-((m : ℤ) + 2)) (j : ℕ) (Fn j α β)) :
    ∃ C, 0 ≤ C ∧ ∀ R, 32 ≤ R → ∀ y y' : Dir → ℝ, R / 4 ≤ enorm4 y → enorm4 y ≤ 4 * R → ‖y' - y‖ ≤ 1 →
      ∀ F : ℝ → LieEnd N, Lib.Taylor.SmoothM F →
      (∀ (j : Fin 3) α β, taylorCoeff j (fun t => (F t - L t R y') α β) = Fn j α β y') →
      MR R (tM F - tM fun t => L t R y) ≤ C * (R ^ m)⁻¹ * R⁻¹ :=
  mr_close_R hL (Fn := fun _ => Fn) fun j α β => BdR.fund (hFn j α β) (a := 1 / 8) (b := 8) (by norm_num)

end YMFlow.M3.Proofs.Annulus
