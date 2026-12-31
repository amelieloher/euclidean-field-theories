module

public import YMFlow.M3.Proofs.Insert.Dc
public import YMFlow.Lib.Misc.PI1

/-!
# l.insert, helper: the bounds of `[t^j](𝒢^χ - G̊^χ)`

With `φ = χ_R`, `h = ½e_i`, `F₁ = φm₁(i',·)`, `F₂ = φm₂(i',·)` and Taylor's formula (`Rem`):
`F(z+h) - F(z-h) = 2∂_hF(z) + E₃F(z)`, `E₃F = Rem₃F(-h) - Rem₃F(h)`; `φ(z+h) + φ(z-h) - 2φ(z) = D₂`,
`φ(z+h) - φ(z-h) = D₁` (remainders of order 2 and 1). Then `S₁(i,i',z) = E₃F₁ + 2∂_hφ·m₁` and
`S₂(i,i',z) = E₃F₂ + 2∂_hφ·m₂ + cφδ_{ii'}/192 + (ℓ_i/4)(m₁D₂ + m₁(h)D₁)`, and the terms `2∂_hφ·m` of `S_j(i,i',z)`
and `(-1)^jS_j(i',i,-z)` give `[t^j]G̊^χ`, up to `(c/48)R⁻²χ'z_iz_{i'}` at `j = 2`. The polynomials which multiply
`D₂`, `D₁` are cut off by `θ_R = χ_{3R}`, which is one where `D₁, D₂ ≠ 0`. Every term is a scaled family of
order `-4 + 2j` (helper Sc).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Insert

open YMFlow YMFlow.M3

/-! ## Central differences -/

theorem central3 {F : (Dir → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (z h : Dir → ℝ) :
    F (z + h) - F (z - h) = 2 * dd F h z + (Rem 3 F (-h) z - Rem 3 F h z) := by
  have h1 := taylor_eq 3 hF z h
  have h2 := taylor_eq 3 hF z (-h)
  rw [← sub_eq_add_neg, neg_neg, show -h = (-1 : ℝ) • h by simp] at h2
  simp only [ddn_smul_dir _ hF, Finset.sum_range_succ, Finset.sum_range_zero, Pi.smul_apply] at h1 h2
  rw [h1, h2]
  simp only [ddn_zero, ddn_succ', smul_eq_mul, Nat.factorial, Nat.cast_one]
  ring

theorem second2 {F : (Dir → ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) (z h : Dir → ℝ) :
    F (z + h) + F (z - h) - 2 * F z = Rem 2 F (-h) z + Rem 2 F h z := by
  have h1 := taylor_eq 2 hF z h
  have h2 := taylor_eq 2 hF z (-h)
  rw [← sub_eq_add_neg, neg_neg, show -h = (-1 : ℝ) • h by simp] at h2
  simp only [ddn_smul_dir _ hF, Finset.sum_range_succ, Finset.sum_range_zero, Pi.smul_apply] at h1 h2
  rw [h1, h2]
  simp only [ddn_zero, smul_eq_mul, Nat.factorial, Nat.cast_one]
  ring

theorem first1 (F : (Dir → ℝ) → ℝ) (z h : Dir → ℝ) :
    F (z + h) - F (z - h) = Rem 1 F (-h) z - Rem 1 F h z := by
  simp [Rem, ddn_zero]

/-! ## The functions -/

variable (χ : ℝ → ℝ)

/-- `F₁ = χ_R m₁(i',·)`. -/
def F1 (R : ℝ) (i' : Dir) (z : Dir → ℝ) : ℝ := chiR χ R z * YMFlow.Lib.Critical.m1 i' z

/-- `F₂ = χ_R m₂(i',·)`. -/
def F2 (R : ℝ) (i' : Dir) (z : Dir → ℝ) : ℝ := chiR χ R z * YMFlow.Lib.Critical.m2 i' z

/-- `E₃F = Rem₃F(-h) - Rem₃F(h)`. -/
def Ec3 (F : (Dir → ℝ) → ℝ) (i : Dir) (z : Dir → ℝ) : ℝ := Rem 3 F (-hv i) z - Rem 3 F (hv i) z

/-- `D₂ = Rem₂φ(-h) + Rem₂φ(h)`. -/
def D2 (R : ℝ) (i : Dir) (z : Dir → ℝ) : ℝ := Rem 2 (chiR χ R) (-hv i) z + Rem 2 (chiR χ R) (hv i) z

/-- `D₁ = Rem₁φ(-h) - Rem₁φ(h)`. -/
def D1 (R : ℝ) (i : Dir) (z : Dir → ℝ) : ℝ := Rem 1 (chiR χ R) (-hv i) z - Rem 1 (chiR χ R) (hv i) z

/-- The terms of `S₂(i,i',z)` other than `2∂_hφ·m₂`. -/
def Q2 (R : ℝ) (i i' : Dir) (z : Dir → ℝ) : ℝ :=
  Ec3 (F2 χ R i') i z + chiR χ R z * (YMFlow.Lib.Laplace.kap * (if i = i' then 1 else 0) / 192) +
    chiR χ (3 * R) z * (ell i z * YMFlow.Lib.Critical.m1 i' z / 4) * D2 χ R i z +
      chiR χ (3 * R) z * (ell i z / 4 * YMFlow.Lib.Critical.m1 i' (hv i)) * D1 χ R i z

/-- **`[t^j](𝒢^χ - G̊^χ)` in transport frames, without the colour factor `A^j`.** -/
def TG (R : ℝ) (j : ℕ) (i i' : Dir) (z : Dir → ℝ) : ℝ :=
  if j = 1 then Ec3 (F1 χ R i') i z - Ec3 (F1 χ R i) i' (-z)
  else if j = 2 then Q2 χ R i i' z + Q2 χ R i' i (-z) + YMFlow.Lib.Laplace.kap / 48 * (deriv χ (esq z / R ^ 2) / R ^ 2 * (z i * z i'))
  else 0

/-! ## The identity -/

variable {χ}

theorem dotv_hv (z : Dir → ℝ) (i : Dir) : Lib.Misc.dot z (hv i) = z i / 2 := by
  unfold Lib.Misc.dot hv
  simp [Pi.single_apply]
  ring

theorem hv_apply (i k : Dir) : hv i k = if k = i then 1 / 2 else 0 := by
  simp [hv, Pi.single_apply]

theorem dd_chiR_hv (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (z : Dir → ℝ) (i : Dir) :
    dd (chiR χ R) (hv i) z = deriv χ (esq z / R ^ 2) * (z i / R ^ 2) := by
  rw [dd_chiR hχ, dotv_hv]; ring

theorem Sg_one (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i i' : Dir) (z : Dir → ℝ) :
    Sg χ R 1 i i' z = Ec3 (F1 χ R i') i z + 2 * (deriv χ (esq z / R ^ 2) * (z i / R ^ 2)) * YMFlow.Lib.Critical.m1 i' z := by
  have hF : ContDiff ℝ ∞ (F1 χ R i') := (contDiff_chiR hχ R).mul (contDiff_m1 i')
  have key := central3 hF z (hv i)
  have hdd : dd (F1 χ R i') (hv i) z = dd (chiR χ R) (hv i) z * YMFlow.Lib.Critical.m1 i' z + chiR χ R z * dd (YMFlow.Lib.Critical.m1 i') (hv i) z :=
    dd_mul ((contDiff_chiR hχ R).differentiable (by simp) z) ((contDiff_m1 i').differentiable (by simp) z) _
  rw [hdd, dd_m1, dd_chiR_hv hχ] at key
  simp only [F1] at key
  simp only [Sg, YMFlow.Lib.Critical.ec, if_true, Ec3]
  rw [m1_add, m1_sub] at key ⊢
  linear_combination key

theorem m2_kappa (i i' : Dir) (z : Dir → ℝ) :
    2 * dd (YMFlow.Lib.Critical.m2 i') (hv i) z - YMFlow.Lib.Critical.m2 i' (z + hv i) + YMFlow.Lib.Critical.m2 i' (z - hv i) = YMFlow.Lib.Laplace.kap * (if i = i' then 1 else 0) / 192 := by
  rw [dd_m2, dotv_hv]
  have hm : z - hv i = z + (-1 : ℝ) • hv i := by simp [sub_eq_add_neg]
  have hp : z + hv i = z + (1 : ℝ) • hv i := by simp
  simp only [YMFlow.Lib.Critical.m2]
  rw [hm, hp, esq_add_hv, esq_add_hv]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_apply]
  by_cases h : i' = i
  · subst h; simp only [if_true]; ring
  · simp only [h, if_false, show ¬ i = i' from fun h' => h h'.symm]; ring

theorem Sg_two (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (i i' : Dir) (z : Dir → ℝ) :
    Sg χ R 2 i i' z = Ec3 (F2 χ R i') i z + 2 * (deriv χ (esq z / R ^ 2) * (z i / R ^ 2)) * YMFlow.Lib.Critical.m2 i' z +
      chiR χ R z * (YMFlow.Lib.Laplace.kap * (if i = i' then 1 else 0) / 192) +
      ell i z / 4 * (YMFlow.Lib.Critical.m1 i' z * D2 χ R i z + YMFlow.Lib.Critical.m1 i' (hv i) * D1 χ R i z) := by
  have hF : ContDiff ℝ ∞ (F2 χ R i') := (contDiff_chiR hχ R).mul (contDiff_m2 i')
  have key := central3 hF z (hv i)
  have hdd : dd (F2 χ R i') (hv i) z = dd (chiR χ R) (hv i) z * YMFlow.Lib.Critical.m2 i' z + chiR χ R z * dd (YMFlow.Lib.Critical.m2 i') (hv i) z :=
    dd_mul ((contDiff_chiR hχ R).differentiable (by simp) z) ((contDiff_m2 i').differentiable (by simp) z) _
  rw [hdd, dd_chiR_hv hχ] at key
  simp only [F2] at key
  have hk := m2_kappa i i' z
  have h2 := second2 (contDiff_chiR hχ R) z (hv i)
  have h1 := first1 (chiR χ R) z (hv i)
  simp only [Sg, YMFlow.Lib.Critical.ec, Ec3, D2, D1, show (2 : ℕ) ≠ 1 by norm_num, if_false, if_true]
  rw [m1_add, m1_sub]
  linear_combination key + chiR χ R z * hk + ell i z / 4 * YMFlow.Lib.Critical.m1 i' z * h2 + ell i z / 4 * YMFlow.Lib.Critical.m1 i' (hv i) * h1

/-- `D₁ = D₂ = 0` where `θ_R ≠ 1`. -/
theorem th_D (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) (i : Dir) (z : Dir → ℝ) :
    (1 - chiR χ (3 * R) z) * D2 χ R i z = 0 ∧ (1 - chiR χ (3 * R) z) * D1 χ R i z = 0 := by
  by_cases hz : enorm4 z ≤ 3 * R
  · have h1 : chiR χ (3 * R) z = 1 := by
      unfold chiR
      have hR0 : 0 < (3 * R) ^ 2 := by positivity
      refine hχ.2.2.1 _ (div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _) hR0.le)
        ((div_le_one hR0).2 ?_)
      rw [Lib.Misc.esq_eq_sq]
      have := Real.sqrt_nonneg (esq z)
      exact pow_le_pow_left₀ this hz 2
    rw [h1]; simp
  · have hz' : enorm4 z ≤ R - 1 ∨ 2 * R + 1 ≤ enorm4 z := Or.inr (by linarith)
    have hp := chiR_hv χ hχ hR hz' i (s := 1) (Or.inl rfl)
    have hm := chiR_hv χ hχ hR hz' i (s := -1) (Or.inr rfl)
    rw [one_smul] at hp
    rw [neg_one_smul, ← sub_eq_add_neg] at hm
    have h2 := second2 (contDiff_chiR hχ.1 R) z (hv i)
    have h1 := first1 (chiR χ R) z (hv i)
    rw [hp, hm] at h2 h1
    simp only [D2, D1]
    constructor
    · rw [← h2]; ring
    · rw [← h1]; ring

theorem chiR_neg (R : ℝ) (z : Dir → ℝ) : chiR χ R (-z) = chiR χ R z := by
  simp [chiR, YMFlow.Lib.Ward.esq_neg]

theorem ell_neg (i : Dir) (z : Dir → ℝ) : ell i (-z) = -ell i z := by
  simp only [ell, Pi.neg_apply]; split_ifs <;> ring

/-- **The identity**: `S_j(i,i',z) + (-1)^jS_j(i',i,-z) - g_j = T_j`. -/
theorem TG_eq (hχ : IsCutoff χ) {R : ℝ} (hR : 2 ≤ R) {j : ℕ} (hj : j ≤ 2) (i i' : Dir) (z : Dir → ℝ) :
    Sg χ R j i i' z + (-1) ^ j * Sg χ R j i' i (-z) - gG χ R j i i' z = TG χ R j i i' z := by
  have hR0 : R ^ 2 ≠ 0 := by positivity
  interval_cases j
  · simp [Sg, gG, YMFlow.Lib.Critical.ec, TG]
  · rw [Sg_one hχ.1, Sg_one hχ.1]
    simp only [TG, gG, YMFlow.Lib.Critical.ec, if_true, YMFlow.Lib.Ward.esq_neg, Pi.neg_apply, YMFlow.Lib.Critical.m1, YMFlow.Lib.Ward.perpV_neg]
    field_simp
    ring
  · rw [Sg_two hχ.1, Sg_two hχ.1]
    obtain ⟨a2, a1⟩ := th_D hχ hR i z
    obtain ⟨b2, b1⟩ := th_D hχ hR i' (-z)
    rw [chiR_neg] at b2 b1
    simp only [TG, gG, YMFlow.Lib.Critical.ec, Q2, show (2 : ℕ) ≠ 1 by norm_num, if_true, if_false, YMFlow.Lib.Ward.esq_neg, Pi.neg_apply, YMFlow.Lib.Critical.m2,
      chiR_neg, ell_neg]
    rw [show (if i' = i then (1 : ℝ) else 0) = if i = i' then 1 else 0 by simp [eq_comm]]
    linear_combination (ell i z * YMFlow.Lib.Critical.m1 i' z / 4) * a2 + (ell i z / 4 * YMFlow.Lib.Critical.m1 i' (hv i)) * a1 +
      (-ell i' z * YMFlow.Lib.Critical.m1 i (-z) / 4) * b2 + (-ell i' z / 4 * YMFlow.Lib.Critical.m1 i (hv i')) * b1

/-! ## The bounds -/

theorem Sc.of_eq {a b : ℝ} (h : a = b) {f : ℝ → (Dir → ℝ) → ℝ} (hf : Sc a f) : Sc b f := h ▸ hf

theorem ell_smul (i : Dir) (r : ℝ) (z : Dir → ℝ) : ell i (r • z) = r * ell i z := by
  simp only [ell, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

theorem sc_chiR_P (hχ : IsCutoff χ) {P : (Dir → ℝ) → ℝ} (hP : ContDiff ℝ ∞ P) (d : ℕ)
    (hom : ∀ (r : ℝ) z, P (r • z) = r ^ d * P z) : Sc d fun R z => chiR χ R z * P z :=
  sc_cut hχ.1 (fun s hs => hχ.2.2.2 s hs) hP d hom

theorem sc_th_P (hχ : IsCutoff χ) {P : (Dir → ℝ) → ℝ} (hP : ContDiff ℝ ∞ P) (d : ℕ)
    (hom : ∀ (r : ℝ) z, P (r • z) = r ^ d * P z) : Sc d fun R z => chiR χ (3 * R) z * P z := by
  have h := sc_cut (ψ := fun s => χ (s / 9)) (hχ.1.comp (contDiff_id.div_const 9)) (S := 36)
    (fun s hs => hχ.2.2.2 _ (by linarith)) hP d hom
  refine h.congr fun R hR => funext fun z => ?_
  simp only [chiR]
  congr 2
  ring

theorem sc_F1 (hχ : IsCutoff χ) (i' : Dir) : Sc 1 fun R z => F1 χ R i' z :=
  (sc_chiR_P hχ (contDiff_m1 i') 1 fun r z => by rw [m1_smul, pow_one]).of_eq (by norm_num)

theorem sc_F2 (hχ : IsCutoff χ) (i' : Dir) : Sc 3 fun R z => F2 χ R i' z := by
  have h3 := (sc_chiR_P hχ (P := fun z => -(YMFlow.Lib.Laplace.kap / 48) * (esq z * z i'))
    ((contDiff_const.mul (Lib.Torus.contDiff_esq.mul (contDiff_apply ℝ ℝ i')))) 3
    fun r z => by simp only [Lib.Misc.esq_smul, Pi.smul_apply, smul_eq_mul]; ring).of_eq (by norm_num : ((3 : ℕ) : ℝ) = 3)
  have h1 := ((sc_chiR_P hχ (P := fun z => YMFlow.Lib.Laplace.kap / 192 * z i') (contDiff_const.mul (contDiff_apply ℝ ℝ i')) 1
    fun r z => by simp only [Pi.smul_apply, smul_eq_mul]; ring).of_eq (by norm_num : ((1 : ℕ) : ℝ) = 1)).mono
    (by norm_num : (1 : ℝ) ≤ 3)
  refine (h3.add h1).congr fun R _ => funext fun z => ?_
  simp only [F2, YMFlow.Lib.Critical.m2]
  ring

theorem sc_Ec3 {a : ℝ} {F : ℝ → (Dir → ℝ) → ℝ} (hF : Sc a F) (i : Dir) :
    Sc (a - 3) fun R z => Ec3 (F R) i z :=
  ((hF.rem 3 (-hv i)).sub (hF.rem 3 (hv i))).of_eq (by norm_num)

theorem sc_chiR (hχ : IsCutoff χ) : Sc 0 fun R z => chiR χ R z :=
  ((sc_chiR_P hχ (P := fun _ => 1) contDiff_const 0 fun r z => by simp).of_eq (by norm_num)).congr
    fun R _ => funext fun z => mul_one _

theorem sc_D2 (hχ : IsCutoff χ) (i : Dir) : Sc (-2) fun R z => D2 χ R i z :=
  (((sc_chiR hχ).rem 2 (-hv i)).add ((sc_chiR hχ).rem 2 (hv i))).of_eq (by norm_num)

theorem sc_D1 (hχ : IsCutoff χ) (i : Dir) : Sc (-1) fun R z => D1 χ R i z :=
  (((sc_chiR hχ).rem 1 (-hv i)).sub ((sc_chiR hχ).rem 1 (hv i))).of_eq (by norm_num)

theorem sc_Q2 (hχ : IsCutoff χ) (i i' : Dir) : Sc 0 fun R z => Q2 χ R i i' z := by
  have e1 := (sc_Ec3 (sc_F2 hχ i') i).of_eq (by norm_num : (3 : ℝ) - 3 = 0)
  have e2 := ((sc_chiR_P hχ (P := fun _ => YMFlow.Lib.Laplace.kap * (if i = i' then 1 else 0) / 192) contDiff_const 0
    fun r z => by simp)).of_eq (by norm_num : ((0 : ℕ) : ℝ) = 0)
  have e3 := ((sc_th_P hχ (P := fun z => ell i z * YMFlow.Lib.Critical.m1 i' z / 4)
    (by
      have : ContDiff ℝ ∞ (ell i) := by unfold ell; split_ifs <;> fun_prop
      exact (this.mul (contDiff_m1 i')).div_const 4) 2
    fun r z => by rw [ell_smul, m1_smul]; ring).mul (sc_D2 hχ i)).of_eq (by norm_num : ((2 : ℕ) : ℝ) + -2 = 0)
  have e4 := ((sc_th_P hχ (P := fun z => ell i z / 4 * YMFlow.Lib.Critical.m1 i' (hv i))
    (by
      have : ContDiff ℝ ∞ (ell i) := by unfold ell; split_ifs <;> fun_prop
      exact (this.div_const 4).mul contDiff_const) 1
    fun r z => by rw [ell_smul]; ring).mul (sc_D1 hχ i)).of_eq (by norm_num : ((1 : ℕ) : ℝ) + -1 = 0)
  exact ((e1.add e2).add e3).add e4

theorem sc_chiPrime (hχ : IsCutoff χ) (i i' : Dir) :
    Sc 0 fun R z => YMFlow.Lib.Laplace.kap / 48 * (deriv χ (esq z / R ^ 2) / R ^ 2 * (z i * z i')) := by
  have h := (sc_cut (contDiff_deriv hχ.1) (S := 5) (fun s hs => deriv_chi_zero hχ hs)
    (P := fun z => z i * z i') ((contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i')) 2
    fun r z => by simp only [Pi.smul_apply, smul_eq_mul]; ring).rpow_mul (-2)
  refine ((h.const_mul (YMFlow.Lib.Laplace.kap / 48)).of_eq (by norm_num)).congr fun R hR => funext fun z => ?_
  have hR0 : 0 < R := by linarith
  rw [Real.rpow_neg hR0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- **The bounds of `T_j`**: a scaled family of order `-4 + 2j`. -/
theorem sc_TG (hχ : IsCutoff χ) {j : ℕ} (hj : j ≤ 2) (i i' : Dir) :
    Sc (-4 + 2 * (j : ℝ)) fun R z => TG χ R j i i' z := by
  interval_cases j
  · exact (Sc.zero _).congr fun R _ => funext fun z => by simp [TG]
  · have h1 := (sc_Ec3 (sc_F1 hχ i') i).sub (sc_Ec3 (sc_F1 hχ i) i').negArg
    exact (h1.of_eq (by norm_num)).congr fun R _ => funext fun z => by simp [TG]
  · have h := (((sc_Q2 hχ i i').add (sc_Q2 hχ i' i).negArg).add (sc_chiPrime hχ i i')).of_eq
      (by norm_num : (0 : ℝ) = -4 + 2 * ((2 : ℕ) : ℝ))
    exact h.congr fun R _ => funext fun z => by simp [TG]

end YMFlow.M3.Proofs.Insert
