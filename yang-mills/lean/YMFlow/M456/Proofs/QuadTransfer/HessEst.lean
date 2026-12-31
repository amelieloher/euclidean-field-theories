module

public import YMFlow.M456.Proofs.QuadTransfer.Hess
public import YMFlow.Lib.Gaussian.PH1
import YMFlow.Lib.Misc.XR2

/-!
# l.quadtransfer: the Hessian term of Bochner's formula, the estimate

`|E_μ[Hess H(∂Φ_R,∂Φ_R)] - E_G⟨𝔮A, K𝔮A⟩|` is polynomial in `R` times the errors of (e.rootderivative), (e.rootmatrix) and
of the pair moments (`close_hess`); the entries of `K` enter through a bound `|K(e,e')| ≤ C_K` (l.km (ii)).
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace YMFlow.M456.Proofs.QuadTransfer

open YMFlow.Lib.Misc (boxLinks mem_boxLinks)
open YMFlow.Lib.Gaussian (abs_scalarCov_le)

open YMFlow YMFlow.Lib.Haar YMFlow.M456

variable {N : ℕ} {L : ℕ+} {R : ℕ}

/-- `Σ_y|S_y|`. -/
def ss (α : ℝ) (R : ℕ) (U : Field (Torus L) (SU N)) : ℝ := ∑ y ∈ bI N R, |sv α R y.1 y.2 U|

theorem ss_nonneg (α : ℝ) (U : Field (Torus L) (SU N)) : 0 ≤ ss α R U := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- The error of (e.rootderivative), summed. -/
def wtot (R : ℕ) (U : Field (Torus L) (SU N)) : ℝ := ∑ c ∈ bI N R, ∑ x ∈ bI N R, errD L R x c.1 U

/-- The error of (e.rootmatrix) at two links. -/
def mErr (H : Field (Torus L) (SU N) → ℝ) (α : ℝ) (R : ℕ) (Kk : Kern) (e e' : Link ℤ)
    (U : Field (Torus L) (SU N)) : ℝ :=
  matOpNorm (blockOf (α⁻¹ • formMat (HS.vHess H (rootedField 0 R U))) (linkAt 0 e) (linkAt 0 e') -
    Kk e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ))

theorem abs_yv_sub_le (hL : 2 * R < (L : ℕ)) {m : LMat N} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    (α : ℝ) (U : Field (Torus L) (SU N)) (c : Link ℤ × LieIdx N) :
    |yv α R m U c - y0 R m (fun y => sv α R y.1 y.2 U) c| ≤
      M * (∑ x ∈ bI N R, errD L R x c.1 U) * ss α R U := by
  have e : yv α R m U c - y0 R m (fun y => sv α R y.1 y.2 U) c = ∑ x ∈ bI N R, ∑ y ∈ bI N R, m x y *
      (vD (cfun L R x) (projLink L c.1, c.2) (rootedField 0 R U) - d0 x c) * sv α R y.1 y.2 U := by
    rw [yv, y0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  refine (abs_sum_sum_le (bI N R) hM
    (fun x => vD (cfun L R x) (projLink L c.1, c.2) (rootedField 0 R U) - d0 x c)
    (fun y => sv α R y.1 y.2 U)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) (ss_nonneg α U)
  refine Finset.sum_le_sum fun x hx => ?_
  have h := abs_vD_cfun_sub_le hL (mem_bI.1 hx) c.1 c.2 U
  rwa [linkAt_zero] at h

theorem abs_yv_le (hL : 2 * R < (L : ℕ)) {m : LMat N} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    (α : ℝ) (U : Field (Torus L) (SU N)) (c : Link ℤ × LieIdx N) :
    |yv α R m U c| ≤ M * ((bI N R).card * cD N R) * ss α R U := by
  refine (abs_sum_sum_le (bI N R) hM (fun x => vD (cfun L R x) (projLink L c.1, c.2) (rootedField 0 R U))
    (fun y => sv α R y.1 y.2 U)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) (ss_nonneg α U)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => abs_vD_cfun_le hL (mem_bI.1 hx) _ _

theorem abs_y0_le {m : LMat N} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    (α : ℝ) (U : Field (Torus L) (SU N)) (c : Link ℤ × LieIdx N) :
    |y0 R m (fun y => sv α R y.1 y.2 U) c| ≤ M * ((bI N R).card * (16 * R)) * ss α R U := by
  refine (abs_sum_sum_le (bI N R) hM (fun x => d0 x c) (fun y => sv α R y.1 y.2 U)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0) (ss_nonneg α U)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => abs_d0_le (mem_bI.1 hx) c

/-- `Y_cY_{c'} - Y⁰_cY⁰_{c'}`, summed against bounded entries. -/
theorem sum_prod_sub_le {β : Type} (I : Finset β) {Y Z W : β → ℝ} {k : β → β → ℝ} {CK B B0 T M : ℝ}
    (hCK : 0 ≤ CK) (hT : 0 ≤ T) (hM : 0 ≤ M) (hW : ∀ c ∈ I, 0 ≤ W c)
    (hk : ∀ c c', |k c c'| ≤ CK) (hd : ∀ c ∈ I, |Y c - Z c| ≤ M * W c * T) (hY : ∀ c ∈ I, |Y c| ≤ B * T)
    (hZ : ∀ c ∈ I, |Z c| ≤ B0 * T) :
    |∑ c ∈ I, ∑ c' ∈ I, k c c' * (Y c * Y c' - Z c * Z c')| ≤
      CK * (M * (I.card * (B + B0))) * ((∑ c ∈ I, W c) * (T * T)) := by
  have hpt : ∀ c ∈ I, ∀ c' ∈ I, |k c c' * (Y c * Y c' - Z c * Z c')| ≤
      CK * M * (T * T) * (B * W c + B0 * W c') := by
    intro c hc c' hc'
    have e : Y c * Y c' - Z c * Z c' = (Y c - Z c) * Y c' + Z c * (Y c' - Z c') := by ring
    have hWc := hW c hc
    have hWc' := hW c' hc'
    have hB0 : 0 ≤ B0 * T := (abs_nonneg _).trans (hZ c hc)
    have h1 : |(Y c - Z c) * Y c'| ≤ M * W c * T * (B * T) := by
      rw [abs_mul]
      exact mul_le_mul (hd c hc) (hY c' hc') (abs_nonneg _) (by positivity)
    have h2 : |Z c * (Y c' - Z c')| ≤ B0 * T * (M * W c' * T) := by
      rw [abs_mul]
      exact mul_le_mul (hZ c hc) (hd c' hc') (abs_nonneg _) hB0
    rw [abs_mul, e]
    calc _ ≤ CK * (M * W c * T * (B * T) + B0 * T * (M * W c' * T)) :=
          mul_le_mul (hk c c') ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) hCK
      _ = _ := by ring
  calc _ ≤ ∑ c ∈ I, ∑ c' ∈ I, CK * M * (T * T) * (B * W c + B0 * W c') :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c hc =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c' hc' => hpt c hc c' hc'))
    _ = _ := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring

/-- The two constants of the pointwise bound. -/
def kA (N R : ℕ) (CK M : ℝ) : ℝ :=
  CK * (M * ((bI N R).card * (M * ((bI N R).card * cD N R) + M * ((bI N R).card * (16 * R)))))

def kB (N R : ℕ) (M : ℝ) : ℝ := (Fintype.card (LieIdx N) * (M * ((bI N R).card * cD N R))) ^ 2

/-- The flat form of the Hessian term. -/
def hflat (R : ℕ) (Kk : Kern) (m : LMat N) (s : Link ℤ × LieIdx N → ℝ) : ℝ :=
  ∑ c ∈ bI N R, ∑ c' ∈ bI N R, scalarCov Kk c c' * (y0 R m s c * y0 R m s c')

/-- **The Hessian term against its flat form**, pointwise. -/
theorem abs_hess_sub_le (hT : Sixth.TreeClaims N) (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ)) {m : LMat N}
    (hm : m.IsSymm) (hmc : m.ConjInv) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) (hHg : GaugeInv H) {α : ℝ} (hα : 0 < α)
    {Kk : Kern} {CK : ℝ} (hCK : 0 ≤ CK) (hKk : ∀ e e', |Kk e e'| ≤ CK) (U : Field (Torus L) (SU N)) :
    |HS.vHess H U (gradField (Phi L R m) U) - hflat R Kk m fun y => sv α R y.1 y.2 U| ≤
      kA N R CK M * (wtot R U * (ss α R U * ss α R U)) +
        kB N R M * ((∑ e ∈ boxLinks R, ∑ e' ∈ boxLinks R, mErr H α R Kk e e' U) * (ss α R U * ss α R U)) := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  have hT0 := ss_nonneg (R := R) α U
  set T := ss α R U
  set Y := yv α R m U
  set Z := y0 R m fun y => sv α R y.1 y.2 U
  set Q := α⁻¹ • formMat (HS.vHess H (rootedField 0 R U)) with hQ
  have h1 := sum_prod_sub_le (bI N R) (Y := Y) (Z := Z) (W := fun c => ∑ x ∈ bI N R, errD L R x c.1 U)
    (k := scalarCov Kk) hCK hT0 hM0 (fun c _ => Finset.sum_nonneg fun x _ => errD_nonneg L R x c.1 U)
    (abs_scalarCov_le hCK hKk) (fun c _ => abs_yv_sub_le hL2 hM0 hM α U c)
    (fun c _ => abs_yv_le hL2 hM0 hM α U c) (fun c _ => abs_y0_le hM0 hM α U c)
  have hYs : ∀ e, ∑ a, |Y (e, a)| ≤ Fintype.card (LieIdx N) * (M * ((bI N R).card * cD N R)) * T := by
    intro e
    calc _ ≤ ∑ _a : LieIdx N, M * ((bI N R).card * cD N R) * T :=
          Finset.sum_le_sum fun a _ => abs_yv_le hL2 hM0 hM α U (e, a)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : |∑ c ∈ bI N R, ∑ c' ∈ bI N R, Y c * Y c' *
      (Q (projLink L c.1, c.2) (projLink L c'.1, c'.2) - scalarCov Kk c c')| ≤
      kB N R M * ((∑ e ∈ boxLinks R, ∑ e' ∈ boxLinks R, mErr H α R Kk e e' U) * (T * T)) := by
    have e1 : ∑ c ∈ bI N R, ∑ c' ∈ bI N R, Y c * Y c' *
        (Q (projLink L c.1, c.2) (projLink L c'.1, c'.2) - scalarCov Kk c c') =
        ∑ e ∈ boxLinks R, ∑ e' ∈ boxLinks R, ∑ a, ∑ b, Y (e, a) * Y (e', b) *
          (blockOf Q (linkAt 0 e) (linkAt 0 e') - Kk e e' • (1 : Matrix (LieIdx N) (LieIdx N) ℝ)) a b := by
      rw [sum_bI]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_congr rfl fun a _ => sum_bI _, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [linkAt_zero, linkAt_zero, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
      congr 1
      simp only [blockOf, scalarCov, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [e1]
    calc _ ≤ ∑ e ∈ boxLinks R, ∑ e' ∈ boxLinks R, mErr H α R Kk e e' U *
          ((Fintype.card (LieIdx N) * (M * ((bI N R).card * cD N R)) * T) *
            (Fintype.card (LieIdx N) * (M * ((bI N R).card * cD N R)) * T)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e' _ => ?_))
          refine (abs_bilin_le _ (fun a => Y (e, a)) fun b => Y (e', b)).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hYs e) (hYs e')
            (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            ((Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (hYs e))) (norm_nonneg _)
      _ = _ := by simp only [← Finset.sum_mul, kB]; ring
  have e0 : HS.vHess H U (gradField (Phi L R m) U) - hflat R Kk m (fun y => sv α R y.1 y.2 U) =
      ∑ c ∈ bI N R, ∑ c' ∈ bI N R, scalarCov Kk c c' * (Y c * Y c' - Z c * Z c') +
        ∑ c ∈ bI N R, ∑ c' ∈ bI N R, Y c * Y c' *
          (Q (projLink L c.1, c.2) (projLink L c'.1, c'.2) - scalarCov Kk c c') := by
    rw [hess_eq hT hR hL hm hmc hH hHg hα U, hflat, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c' _ => by ring
  rw [e0]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ### The `L¹` bound -/

section Est

variable {μ : Measure (Field (Torus L) (SU N))} [IsProbabilityMeasure μ] {α Bz b bm : ℝ}

theorem lpLe_abs {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {p : ENNReal} {f : Ω → ℝ} {B : ℝ}
    (h : LpLe ν p f B) : LpLe ν p (fun x => |f x|) B :=
  Lib.Misc.lpLe_of_le h h.1.norm fun x => by rw [abs_abs]

omit [IsProbabilityMeasure μ] in
theorem lpLe_ss (hBz : 0 ≤ Bz)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz) :
    LpLe μ 6 (ss (N := N) (L := L) α R) ((bI N R).card * (4 * R * Bz)) := by
  have h := LpLe.sum (μ := μ) (p := 6) (by norm_num) (bI N R) (f := fun y U => |sv α R y.1 y.2 U|)
    (b := fun _ => 4 * R * Bz) (fun y hy => lpLe_abs (lpLe_sv hBz hζ (mem_bI.1 hy) y.2))
    (fun _ _ => by positivity)
  exact LpLe.mono_bound h (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))

/-- The bound of the error of the Hessian term. -/
def bHess (N R : ℕ) (CK M Bz b bm : ℝ) : ℝ :=
  kA N R CK M * ((bI N R).card * ((bI N R).card * (4 * R * b)) *
      ((bI N R).card * (4 * R * Bz) * ((bI N R).card * (4 * R * Bz)))) +
    kB N R M * ((boxLinks R).card * ((boxLinks R).card * bm) *
      ((bI N R).card * (4 * R * Bz) * ((bI N R).card * (4 * R * Bz))))

theorem lpLe_hess_sub (hT : Sixth.TreeClaims N) (hR : 1 ≤ R) (hL : 4 * R < (L : ℕ)) {m : LMat N}
    (hm : m.IsSymm) (hmc : m.ConjInv) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x y, |m x y| ≤ M)
    {H : Field (Torus L) (SU N) → ℝ} (hH : HS.IsSmooth H) (hHg : GaugeInv H) (hα : 0 < α)
    {Kk : Kern} {CK : ℝ} (hCK : 0 ≤ CK) (hKk : ∀ e e', |Kk e e'| ≤ CK) (hBz : 0 ≤ Bz) (hb : 0 ≤ b)
    (hbm : 0 ≤ bm)
    (hζ : ∀ (q : Plaq ℤ) (a : LieIdx N), PlaqWithin (InCube 0 R) q → LpLe μ 6 (zv α R q a) Bz)
    (hRD : ∀ (e' : Link ℤ) (q : Plaq ℤ) (a : LieIdx N), InBox R e' → PlaqWithin (InCube 0 R) q →
      LpLe μ 3 (fun U => ‖lieGrad (Fpxi (0 : Pt (Torus L)) R (plaqAt 0 q) (lieBasis N a)) (rootedField 0 R U)
        (linkAt 0 e') - curlTest q e' • lieBasis N a‖) b)
    (hRM : ∀ e e' : Link ℤ, InBox R e → InBox R e' → LpLe μ 2 (mErr H α R Kk e e') bm) :
    LpLe μ 1 (fun U => HS.vHess H U (gradField (Phi L R m) U) - hflat R Kk m fun y => sv α R y.1 y.2 U)
      (bHess N R CK M Bz b bm) := by
  have hL2 : 2 * R < (L : ℕ) := by omega
  have hcD := cD_nonneg N R
  have hS := lpLe_ss (N := N) (L := L) hBz hζ
  have hSS : LpLe μ 3 (fun U => ss (N := N) (L := L) α R U * ss α R U)
      ((bI N R).card * (4 * R * Bz) * ((bI N R).card * (4 * R * Bz))) :=
    LpLe.mul (p := 6) (q := 6) (r := 3) hS hS (by positivity)
  have hW : LpLe μ 3 (wtot (N := N) (L := L) R) ((bI N R).card * ((bI N R).card * (4 * R * b))) := by
    have h := LpLe.sum (μ := μ) (p := 3) (by norm_num) (bI N R)
      (f := fun c U => ∑ x ∈ bI N R, errD L R x c.1 U) (b := fun _ => (bI N R).card * (4 * R * b))
      (fun c hc => LpLe.mono_bound (LpLe.sum (by norm_num) (bI N R) (b := fun _ => 4 * R * b)
        (fun x hx => lpLe_errD hb (mem_bI.1 hx) (mem_bI.1 hc) hRD) (fun _ _ => by positivity))
        (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))) (fun _ _ => by positivity)
    exact LpLe.mono_bound h (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hMo : LpLe μ 2 (fun U => ∑ e ∈ boxLinks R, ∑ e' ∈ boxLinks R, mErr H α R Kk e e' U)
      ((boxLinks R).card * ((boxLinks R).card * bm)) := by
    have h := LpLe.sum (μ := μ) (p := 2) (by norm_num) (boxLinks R)
      (f := fun e U => ∑ e' ∈ boxLinks R, mErr H α R Kk e e' U) (b := fun _ => (boxLinks R).card * bm)
      (fun e he => LpLe.mono_bound (LpLe.sum (by norm_num) (boxLinks R) (b := fun _ => bm)
        (fun e' he' => hRM e e' (mem_boxLinks.1 he) (mem_boxLinks.1 he')) (fun _ _ => hbm))
        (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))) (fun _ _ => by positivity)
    exact LpLe.mono_bound h (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hSS2 := LpLe.mono_exp hSS (q := 2) (by norm_num)
  have h1 := LpLe.mul (p := 2) (q := 2) (r := 1) (LpLe.mono_exp hW (q := 2) (by norm_num)) hSS2 (by positivity)
  have h2 := LpLe.mul (p := 2) (q := 2) (r := 1) hMo hSS2 (by positivity)
  have hkA : 0 ≤ kA N R CK M := by unfold kA; positivity
  have hkB : 0 ≤ kB N R M := sq_nonneg _
  have h3 := LpLe.add le_rfl (Lib.Misc.lpLe_const_mul h1 (kA N R CK M)) (Lib.Misc.lpLe_const_mul h2 (kB N R M))
    (by positivity) (by positivity)
  rw [abs_of_nonneg hkA, abs_of_nonneg hkB] at h3
  refine Lib.Misc.lpLe_of_le h3 ?_ fun U => (abs_hess_sub_le hT hR hL hm hmc hM0 hM hH hHg hα hCK hKk U).trans
    (le_abs_self _)
  have hΦ := isSmooth_Phi (N := N) hL2 m
  refine (continuous_vHess_grad hH hΦ).aestronglyMeasurable.sub ?_
  have hsv : ∀ y ∈ bI N R, AEStronglyMeasurable (fun U : Field (Torus L) (SU N) => sv α R y.1 y.2 U) μ :=
    fun y hy => (lpLe_sv hBz hζ (mem_bI.1 hy) y.2).1
  have hy0 : ∀ c, AEStronglyMeasurable
      (fun U : Field (Torus L) (SU N) => y0 R m (fun y => sv α R y.1 y.2 U) c) μ := fun c =>
    Finset.aestronglyMeasurable_fun_sum _ fun x _ => Finset.aestronglyMeasurable_fun_sum _ fun y hy =>
      (hsv y hy).const_mul _
  exact Finset.aestronglyMeasurable_fun_sum _ fun c _ => Finset.aestronglyMeasurable_fun_sum _ fun c' _ =>
    ((hy0 c).mul (hy0 c')).const_mul _

end Est

end YMFlow.M456.Proofs.QuadTransfer
