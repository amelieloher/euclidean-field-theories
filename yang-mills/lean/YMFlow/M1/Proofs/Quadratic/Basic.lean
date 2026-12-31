module

public import YMFlow.M1.Statements.Kernels
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Quadratic: moments of a kernel row about the midpoints of the links

`mid e` is the midpoint of the link `e`, `dv e e'` the vector between the midpoints, and
`mom F e g = ∑_{e'} F(e,e') g(dir e', dv e e')` a moment of the row of `e`. For `norm4 ≠ ⊤` these
series converge absolutely when `g` grows at most like the fourth power of `dv`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

/-- The midpoint `x + e_i/2` of the link `(x,i)`. -/
def mid (e : Link ℤ) : Dir → ℝ := fun a => (e.1 a : ℝ) + if a = e.2 then 1 / 2 else 0

/-- The vector between the midpoints of two links. -/
def dv (e e' : Link ℤ) : Dir → ℝ := fun a => mid e' a - mid e a

/-- A moment of the row of `e`. -/
def mom (F : Kern) (e : Link ℤ) (g : Dir → (Dir → ℝ) → ℝ) : ℝ :=
  ∑' e' : Link ℤ, F e e' * g e'.2 (dv e e')

/-- The `ℓ¹` norm of a vector. -/
def dn (d : Dir → ℝ) : ℝ := ∑ a, |d a|

/-- A function of the direction and the vector which grows at most like `(1 + dn d)^4`. -/
def Adm (g : Dir → (Dir → ℝ) → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ j d, |g j d| ≤ C * (1 + dn d) ^ 4

theorem abs_sub_le_ldist (e e' : Link ℤ) (a : Dir) : |(e'.1 a : ℝ) - e.1 a| ≤ ldist e e' := by
  have h : (e.1 a - e'.1 a).natAbs ≤ ldist e e' :=
    Finset.le_sup (f := fun i => CoordAbs.cabs (e.1 i - e'.1 i)) (Finset.mem_univ a)
  have h2 : |((e.1 a - e'.1 a : ℤ) : ℝ)| ≤ ((e.1 a - e'.1 a).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [abs_sub_comm]
  push_cast at h2
  exact h2.trans (by exact_mod_cast h)

theorem dn_dv_le (e e' : Link ℤ) : dn (dv e e') ≤ 4 * ldist e e' + 1 := by
  have h1 : ∀ a, |dv e e' a| ≤ ldist e e' + ((if a = e'.2 then 1 / 2 else 0) +
      (if a = e.2 then 1 / 2 else 0) : ℝ) := by
    intro a
    have h := abs_sub_le_ldist e e' a
    have hh : dv e e' a = ((e'.1 a : ℝ) - e.1 a) + (if a = e'.2 then 1 / 2 else 0) -
        (if a = e.2 then 1 / 2 else 0) := by simp only [dv, mid]; ring
    rw [hh]
    have h3 : (0 : ℝ) ≤ (if a = e'.2 then 1 / 2 else 0) := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ (if a = e.2 then 1 / 2 else 0) := by split_ifs <;> norm_num
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  unfold dn
  calc ∑ a, |dv e e' a| ≤ ∑ a, (ldist e e' + ((if a = e'.2 then 1 / 2 else 0) +
      (if a = e.2 then 1 / 2 else 0) : ℝ)) := Finset.sum_le_sum fun a _ => h1 a
    _ = 4 * ldist e e' + 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp
      ring

variable {F : Kern}

theorem row_summable (hF : F.norm4 ≠ ⊤) (e : Link ℤ) :
    Summable fun e' : Link ℤ => (1 + (ldist e e' : ℝ)) ^ 4 * |F e e'| := by
  have h1 : ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hF (le_iSup (fun e : Link ℤ => ∑' e' : Link ℤ,
      ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal)) e)
  refine (ENNReal.summable_toReal h1).congr fun e' => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  simp

theorem row_tsum_le (hF : F.norm4 ≠ ⊤) (e : Link ℤ) :
    ∑' e' : Link ℤ, (1 + (ldist e e' : ℝ)) ^ 4 * |F e e'| ≤ F.norm4.toReal := by
  have h1 : ∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal) ≠ ⊤ :=
    ne_top_of_le_ne_top hF (le_iSup (fun e : Link ℤ => ∑' e' : Link ℤ,
      ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal)) e)
  have h2 := ENNReal.tsum_toReal_eq (f := fun e' : Link ℤ =>
    ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal)) (fun e' => by
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)
  have h3 : ∑' e' : Link ℤ, (1 + (ldist e e' : ℝ)) ^ 4 * |F e e'| =
      (∑' e' : Link ℤ, ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal)).toReal := by
    rw [h2]
    refine tsum_congr fun e' => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp
  rw [h3]
  exact ENNReal.toReal_mono hF (le_iSup (fun e : Link ℤ => ∑' e' : Link ℤ,
      ENNReal.ofReal ((1 + (ldist e e' : ℝ)) ^ 4) * (‖F e e'‖₊ : ENNReal)) e)

theorem one_add_dn_le (e e' : Link ℤ) : (1 + dn (dv e e')) ^ 4 ≤ 256 * (1 + (ldist e e' : ℝ)) ^ 4 := by
  have h := dn_dv_le e e'
  have h0 : (0 : ℝ) ≤ dn (dv e e') := Finset.sum_nonneg fun a _ => abs_nonneg _
  have : 1 + dn (dv e e') ≤ 4 * (1 + (ldist e e' : ℝ)) := by linarith
  calc (1 + dn (dv e e')) ^ 4 ≤ (4 * (1 + (ldist e e' : ℝ))) ^ 4 := by gcongr
    _ = 256 * (1 + (ldist e e' : ℝ)) ^ 4 := by ring

theorem summable_mom (hF : F.norm4 ≠ ⊤) {g : Dir → (Dir → ℝ) → ℝ} (hg : Adm g) (e : Link ℤ) :
    Summable fun e' : Link ℤ => F e e' * g e'.2 (dv e e') := by
  obtain ⟨C, hC0, hC⟩ := hg
  refine Summable.of_norm_bounded ((row_summable hF e).mul_left (256 * C)) fun e' => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hC e'.2 (dv e e')
  have h2 := one_add_dn_le e e'
  calc |F e e'| * |g e'.2 (dv e e')| ≤ |F e e'| * (C * (256 * (1 + (ldist e e' : ℝ)) ^ 4)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = 256 * C * ((1 + (ldist e e' : ℝ)) ^ 4 * |F e e'|) := by ring

theorem abs_mom_le (hF : F.norm4 ≠ ⊤) {g : Dir → (Dir → ℝ) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ j d, |g j d| ≤ C * (1 + dn d) ^ 4) (e : Link ℤ) :
    |mom F e g| ≤ 256 * C * F.norm4.toReal := by
  have hs := summable_mom hF ⟨C, hC0, hC⟩ e
  unfold mom
  have hb : ∀ e' : Link ℤ, ‖F e e' * g e'.2 (dv e e')‖ ≤
      256 * C * ((1 + (ldist e e' : ℝ)) ^ 4 * |F e e'|) := by
    intro e'
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hC e'.2 (dv e e')
    have h2 := one_add_dn_le e e'
    calc |F e e'| * |g e'.2 (dv e e')| ≤ |F e e'| * (C * (256 * (1 + (ldist e e' : ℝ)) ^ 4)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = 256 * C * ((1 + (ldist e e' : ℝ)) ^ 4 * |F e e'|) := by ring
  have := tsum_of_norm_bounded ((row_summable hF e).mul_left (256 * C)).hasSum hb
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [tsum_mul_left]
  have := row_tsum_le hF e
  nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 256) hC0]

theorem Adm.add {g h : Dir → (Dir → ℝ) → ℝ} (hg : Adm g) (hh : Adm h) : Adm fun j d => g j d + h j d := by
  obtain ⟨C, hC0, hC⟩ := hg
  obtain ⟨D, hD0, hD⟩ := hh
  exact ⟨C + D, add_nonneg hC0 hD0, fun j d => (abs_add_le _ _).trans (by
    have := hC j d; have := hD j d; nlinarith)⟩

theorem Adm.smul {g : Dir → (Dir → ℝ) → ℝ} (c : ℝ) (hg : Adm g) : Adm fun j d => c * g j d := by
  obtain ⟨C, hC0, hC⟩ := hg
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC0, fun j d => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC j d) (abs_nonneg _)

theorem mom_add (hF : F.norm4 ≠ ⊤) {g h : Dir → (Dir → ℝ) → ℝ} (hg : Adm g) (hh : Adm h)
    (e : Link ℤ) : mom F e (fun j d => g j d + h j d) = mom F e g + mom F e h := by
  unfold mom
  rw [← Summable.tsum_add (summable_mom hF hg e) (summable_mom hF hh e)]
  exact tsum_congr fun e' => by ring

theorem mom_smul (c : ℝ) (g : Dir → (Dir → ℝ) → ℝ) (e : Link ℤ) :
    mom F e (fun j d => c * g j d) = c * mom F e g := by
  unfold mom
  rw [← tsum_mul_left]
  exact tsum_congr fun e' => by ring

theorem mom_congr (e : Link ℤ) {g h : Dir → (Dir → ℝ) → ℝ} (hgh : ∀ j d, g j d = h j d) :
    mom F e g = mom F e h := by
  unfold mom
  exact tsum_congr fun e' => by rw [hgh]

theorem Adm.zero : Adm fun _ _ => 0 := ⟨0, le_rfl, fun _ _ => by simp⟩

theorem Adm.sum {ι : Type} (s : Finset ι) (g : ι → Dir → (Dir → ℝ) → ℝ) (h : ∀ i ∈ s, Adm (g i)) :
    Adm fun j d => ∑ i ∈ s, g i j d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Adm.zero
  | insert a s ha ih =>
    have := (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using this

theorem mom_sum (hF : F.norm4 ≠ ⊤) {ι : Type} (s : Finset ι) (g : ι → Dir → (Dir → ℝ) → ℝ)
    (h : ∀ i ∈ s, Adm (g i)) (e : Link ℤ) :
    mom F e (fun j d => ∑ i ∈ s, g i j d) = ∑ i ∈ s, mom F e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mom]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := Adm.sum s g fun i hi => h i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [mom_add hF h1 h3, h2]

end YMFlow.M1.Quadratic
