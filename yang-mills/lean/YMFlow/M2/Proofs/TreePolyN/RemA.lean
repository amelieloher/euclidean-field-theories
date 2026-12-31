module

public import YMFlow.M2.Proofs.TreePolyN.Norm
public import YMFlow.M2.Proofs.TreePolyN.LogBox
public import YMFlow.M1.Statements.Local
import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Taylor.Taylor03
import YMFlow.Lib.Taylor.Taylor13

/-!
# TreePolyN: the polynomial of the cube and the far part (12:89-93)

`P(1_Y B) = P_Y(B)` where `P_Y` keeps the coefficients with all links in the cube. The coefficients
of `P - P_Y` have a link at distance `≥ R`, so their contribution to the Taylor coefficients
`a_k = (P∘𝒲)_k(A)` is `≤ C r₀^{k+d} e^{-νR/2} ‖P‖°_ν`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.TreePolyN

open YMFlow Finset
open scoped ENNReal

variable {N : ℕ}

/-! ## Real forms of the weighted sums -/

theorem real_wsum (hPS : M2.NormEquiv.PartSum N) {ν : ℝ} {P : ZPoly N}
    (hP : ZPoly.wnorm ν P ≠ ⊤) (l : ℕ) :
    Summable (fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y|) ∧
      ∑' y : Fin l → Lib.Taylor.Slot N, Real.exp (ν * rad y) * |P l y| ≤
        (Fintype.card (LieIdx N) : ℝ) ^ l * (ZPoly.wnorm ν P).toReal := by
  have hle := KS_le hPS ν P l
  have hKS : KS ν P l ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hP) hle
  rw [KS] at hKS hle
  simp only [enorm_ofReal_mul _ _ (Real.exp_pos _).le] at hKS hle
  have hs : Summable fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y| :=
    (ENNReal.summable_toReal hKS).congr fun y => by
      rw [ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  refine ⟨hs, ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hs]
    at hle
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)) hP) hle
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun y => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at this
  exact this

theorem real_sum (hPS : M2.NormEquiv.PartSum N) {ν : ℝ} (hν : 0 < ν) {P : ZPoly N}
    (hP : ZPoly.wnorm ν P ≠ ⊤) (l : ℕ) :
    ∑' y : Fin l → Lib.Taylor.Slot N, |P l y| ≤ (Fintype.card (LieIdx N) : ℝ) ^ l * (ZPoly.wnorm ν P).toReal := by
  obtain ⟨hs, hle⟩ := real_wsum hPS hP l
  refine le_trans (Summable.tsum_le_tsum (fun y => ?_) ?_ hs) hle
  · exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  · exact (growth_of_wnorm hPS hν hP).summable l

/-! ## The polynomial of the cube -/

open Classical in
/-- `P_Y`: the coefficients of `P` with all links in the cube. -/
def boxP (R : ℕ) (P : ZPoly N) : ZPoly N := fun l y => if ∀ i, InBox R (y i).1 then P l y else 0

theorem boxP_degLE {R : ℕ} {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) : (boxP R P).DegLE d := by
  intro l hl
  funext y
  simp [boxP, hd l hl]

theorem abs_boxP_le (R : ℕ) (P : ZPoly N) (l : ℕ) (y : Fin l → Lib.Taylor.Slot N) : |boxP R P l y| ≤ |P l y| := by
  unfold boxP
  split_ifs
  · exact le_rfl
  · simp

theorem boxP_ne {R : ℕ} {P : ZPoly N} {l : ℕ} {y : Fin l → Lib.Taylor.Slot N} (h : boxP R P l y ≠ 0) :
    ∀ i, InBox R (y i).1 := by
  unfold boxP at h
  split_ifs at h with h1
  · exact h1
  · exact absurd rfl h

theorem eval_box {R : ℕ} {P : ZPoly N} {d : ℕ} (hd : P.DegLE d) (B : Field ℤ (Lie N)) :
    P.eval (boxRestrict R B) = (boxP R P).eval B := by
  classical
  rw [eval_eq_sum hd, eval_eq_sum (boxP_degLE hd)]
  refine Finset.sum_congr rfl fun l _ => tsum_congr fun y => ?_
  have hc : ∀ x : Lib.Taylor.Slot N, Lib.Taylor.coord (boxRestrict R B) x = if InBox R x.1 then Lib.Taylor.coord B x else 0 := by
    intro x
    unfold Lib.Taylor.coord boxRestrict
    split_ifs <;> simp
  simp only [hc]
  unfold boxP
  by_cases h : ∀ i, InBox R (y i).1
  · rw [if_pos h]
    congr 1
    exact Finset.prod_congr rfl fun i _ => if_pos (h i)
  · rw [if_neg h, zero_mul]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (mem_univ i) (if_neg hi))

/-! ## Links outside the cube are far -/

theorem R_le_rad {R : ℕ} {l : ℕ} {y : Fin l → Lib.Taylor.Slot N} (h : ¬ ∀ i, InBox R (y i).1) : R ≤ rad y := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  refine (Lib.LatticeSym.le_pdist_of_not_inBox hi).trans ?_
  unfold rad tupleRadius
  exact Finset.le_sup (f := fun i => pdist ((fun i => (y i).1) i).1 0) (mem_univ i)

/-! ## The size of `Θ` on bounded fields -/

theorem abs_ev_le_lam {A : Field ℤ (Lie N)} {r₀ : ℝ} (hr : 0 ≤ r₀) (hA : ∀ e, ‖A e‖ ≤ r₀) {l : ℕ}
    (y : Fin l → Lib.Taylor.Slot N) (k : ℕ) :
    |ev (Lib.Taylor.coord A) (Th y k)| ≤ r₀ ^ (k + l) * (CL N ^ l * lam N (rad y) ^ (k + l)) := by
  have h1 := norm_ev_le (φ := fun _ => r₀ * 1) (fun x => by
    rw [mul_one]; exact (Lib.Taylor.abs_coord_le A x).trans (hA _)) (Th y k)
  rw [Nw_scale (φ := fun _ => (1 : ℝ)) (Th_hom y k) r₀] at h1
  rw [← Real.norm_eq_abs]
  refine h1.trans (mul_le_mul_of_nonneg_left (Th_N1_le y k) (by positivity))

/-- The constant of the far part, degree `l`. -/
def Cfar (N : ℕ) (ν : ℝ) (k l : ℕ) : ℝ :=
  CL N ^ l * (4 * (K0 N + 1)) ^ (k + l) * pexp (ν / 2) (k + l)

theorem Cfar_nonneg {ν : ℝ} (hν : 0 < ν) (k l : ℕ) : 0 ≤ Cfar N ν k l := by
  unfold Cfar
  have := pexp_nonneg (half_pos hν) (k + l)
  have := CL_nonneg (N := N)
  have := K0_nonneg (N := N)
  positivity

theorem lam_pow_le {ν : ℝ} (hν : 0 < ν) (m r : ℕ) :
    lam N r ^ m ≤ (4 * (K0 N + 1)) ^ m * pexp (ν / 2) m * Real.exp (ν / 2 * r) := by
  rw [lam, mul_pow, mul_assoc]
  have := K0_nonneg (N := N)
  exact mul_le_mul_of_nonneg_left (poly_le_exp (half_pos hν) m (Nat.cast_nonneg r)) (by positivity)

/-- The far part of one degree. -/
theorem far_l {ν : ℝ} (hν : 0 < ν) {P : ZPoly N} {l : ℕ}
    (hs : Summable fun y : Fin l → Lib.Taylor.Slot N => Real.exp (ν * rad y) * |P l y|)
    {A : Field ℤ (Lie N)} {r₀ : ℝ} (hr : 1 ≤ r₀) (hA : ∀ e, ‖A e‖ ≤ r₀) (R k : ℕ) :
    Summable (fun y : Fin l → Lib.Taylor.Slot N => |P l y - boxP R P l y| * |ev (Lib.Taylor.coord A) (Th y k)|) ∧
      ∑' y : Fin l → Lib.Taylor.Slot N, |P l y - boxP R P l y| * |ev (Lib.Taylor.coord A) (Th y k)| ≤
        r₀ ^ (k + l) * Cfar N ν k l * Real.exp (-(ν * R / 2)) *
          ∑' y : Fin l → Lib.Taylor.Slot N, Real.exp (ν * rad y) * |P l y| := by
  have hc : 0 ≤ r₀ ^ (k + l) * Cfar N ν k l * Real.exp (-(ν * R / 2)) := by
    have := Cfar_nonneg (N := N) hν k l
    have : 0 ≤ r₀ := by linarith
    positivity
  have hb : ∀ y : Fin l → Lib.Taylor.Slot N, |P l y - boxP R P l y| * |ev (Lib.Taylor.coord A) (Th y k)| ≤
      r₀ ^ (k + l) * Cfar N ν k l * Real.exp (-(ν * R / 2)) * (Real.exp (ν * rad y) * |P l y|) := by
    intro y
    classical
    by_cases h : ∀ i, InBox R (y i).1
    · have : boxP R P l y = P l y := if_pos h
      rw [this, sub_self, abs_zero, zero_mul]
      exact mul_nonneg hc (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    · have e1 : boxP R P l y = 0 := if_neg h
      rw [e1, sub_zero]
      have hR := R_le_rad h
      have hR' : (R : ℝ) ≤ rad y := by exact_mod_cast hR
      have h1 := abs_ev_le_lam (by linarith) hA y k
      have h2 := lam_pow_le (N := N) hν (k + l) (rad y)
      have h3 : Real.exp (ν / 2 * rad y) ≤ Real.exp (-(ν * R / 2)) * Real.exp (ν * rad y) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith)
      have hr0 : 0 ≤ r₀ := by linarith
      have hCL := CL_nonneg (N := N)
      have := pexp_nonneg (half_pos hν) (k + l)
      have := K0_nonneg (N := N)
      calc |P l y| * |ev (Lib.Taylor.coord A) (Th y k)|
          ≤ |P l y| * (r₀ ^ (k + l) * (CL N ^ l * ((4 * (K0 N + 1)) ^ (k + l) *
              pexp (ν / 2) (k + l) * (Real.exp (-(ν * R / 2)) * Real.exp (ν * rad y))))) := by
            gcongr
            exact h1.trans (by gcongr; exact h2.trans (by gcongr))
        _ = _ := by unfold Cfar; ring
  have hsum := (hs.mul_left (r₀ ^ (k + l) * Cfar N ν k l * Real.exp (-(ν * R / 2))))
  refine ⟨Summable.of_nonneg_of_le (fun _ => by positivity) hb hsum, ?_⟩
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ => by positivity) hb hsum) hsum

end YMFlow.M2.Proofs.TreePolyN
