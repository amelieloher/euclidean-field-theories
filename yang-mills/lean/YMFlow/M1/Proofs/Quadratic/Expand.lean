module

public import YMFlow.M1.Proofs.Quadratic.Tensor
public import YMFlow.M1.Proofs.Quadratic.Symbol
public import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.Taylor.Taylor03

/-!
# Quadratic: an entry of the symbol as a moment of the row

`F̂_{ii'}(k) = e^{i(k_i - k_{i'})/2} ∑_z F((0,i),(z,i')) e^{ik·d}`, `d` the vector between the midpoints,
and the sum is `mom F (0,i)` of `cos(k·d)` plus `i` times that of `sin(k·d)`.
-/

public section

noncomputable section

namespace YMFlow.M1.Quadratic

open YMFlow

variable {F : Kern}

theorem adm_of_abs_le_one {g : Dir → (Dir → ℝ) → ℝ} (h : ∀ j d, |g j d| ≤ 1) : Adm g := by
  refine ⟨1, zero_le_one, fun j d => (h j d).trans ?_⟩
  have := dn_nonneg d
  have h1 : (1 : ℝ) ≤ 1 + dn d := by linarith
  simpa using one_le_pow₀ (n := 4) h1

theorem mom_ite (i i' : Dir) (h : (Dir → ℝ) → ℝ) :
    mom F (0, i) (fun j d => if j = i' then h d else 0) =
      ∑' z : Pt ℤ, F (0, i) (z, i') * h (dv (0, i) (z, i')) := by
  unfold mom
  rw [show ∑' z : Pt ℤ, F (0, i) (z, i') * h (dv (0, i) (z, i')) =
    ∑' z : Pt ℤ, (fun e' : Link ℤ => F (0, i) e' * h (dv (0, i) e')) (z, i') from rfl,
    ← Lib.Taylor.tsum_slice (fun e' : Link ℤ => F (0, i) e' * h (dv (0, i) e')) i']
  exact tsum_congr fun e' => by split_ifs <;> simp_all

theorem mom_odd_sin (hS : F.SymInv) (hT : F.TransInv) (i i' : Dir) (k : Dir → ℝ) :
    mom F (0, i) (fun j d => if j = i' then Real.sin (Lib.Misc.dot k d) else 0) = 0 := by
  refine mom_odd hS hT i _ fun j d => ?_
  have : Lib.Misc.dot k (-d) = - Lib.Misc.dot k d := by
    unfold Lib.Misc.dot; simp [Finset.sum_neg_distrib]
  simp only [this, Real.sin_neg]
  split_ifs <;> simp

theorem adm_cos (k : Dir → ℝ) (i' : Dir) :
    Adm fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0 :=
  adm_of_abs_le_one fun j d => by
    split_ifs
    · exact Real.abs_cos_le_one _
    · simp

theorem adm_sin (k : Dir → ℝ) (i' : Dir) :
    Adm fun j d => if j = i' then Real.sin (Lib.Misc.dot k d) else 0 :=
  adm_of_abs_le_one fun j d => by
    split_ifs
    · exact Real.abs_sin_le_one _
    · simp

theorem dot_dv_eq (k : Dir → ℝ) (z : Pt ℤ) (i i' : Dir) :
    Lib.Misc.dot k (dv ((0 : Pt ℤ), i) (z, i')) = (∑ a, k a * (z a : ℝ)) + (k i' - k i) / 2 := by
  rw [dot_dv]; unfold Lib.Misc.lin; ring

theorem symbolK_term (k : Dir → ℝ) (z : Pt ℤ) (i i' : Dir) :
    (F (0, i) (z, i') : ℂ) * Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) =
      ph ((k i - k i') / 2) * ((F (0, i) (z, i') : ℂ) * ph (Lib.Misc.dot k (dv ((0 : Pt ℤ), i) (z, i')))) := by
  rw [dot_dv_eq]
  unfold ph
  have : Complex.exp (Complex.I * ∑ a, (k a : ℂ) * (z a : ℂ)) =
      Complex.exp (((k i - k i') / 2 : ℝ) * Complex.I) *
        Complex.exp ((((∑ a, k a * (z a : ℝ)) + (k i' - k i) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [this]
  ring

theorem symbolK_entry (hF : F.norm4 ≠ ⊤) (hS : F.SymInv) (hT : F.TransInv) (k : Dir → ℝ)
    (i i' : Dir) :
    F.symbolK k i i' = ph ((k i - k i') / 2) *
      ((mom F (0, i) (fun j d => if j = i' then Real.cos (Lib.Misc.dot k d) else 0) : ℝ) : ℂ) := by
  have hc := mom_ite (F := F) i i' fun d => Real.cos (Lib.Misc.dot k d)
  have hs := mom_ite (F := F) i i' fun d => Real.sin (Lib.Misc.dot k d)
  rw [mom_odd_sin hS hT] at hs
  have sc := summable_slice (summable_mom hF (adm_cos k i') (0, i)) i'
  have ss := summable_slice (summable_mom hF (adm_sin k i') (0, i)) i'
  have sc' : Summable fun z : Pt ℤ => F (0, i) (z, i') * Real.cos (Lib.Misc.dot k (dv (0, i) (z, i'))) :=
    sc.congr fun z => by simp
  have ss' : Summable fun z : Pt ℤ => F (0, i) (z, i') * Real.sin (Lib.Misc.dot k (dv (0, i) (z, i'))) :=
    ss.congr fun z => by simp
  unfold Kern.symbolK
  simp only [Matrix.of_apply]
  simp only [symbolK_term]
  rw [tsum_mul_left, hc]
  congr 1
  have e : ∀ z : Pt ℤ, (F (0, i) (z, i') : ℂ) * ph (Lib.Misc.dot k (dv ((0 : Pt ℤ), i) (z, i'))) =
      ((F (0, i) (z, i') * Real.cos (Lib.Misc.dot k (dv (0, i) (z, i'))) : ℝ) : ℂ) +
        ((F (0, i) (z, i') * Real.sin (Lib.Misc.dot k (dv (0, i) (z, i'))) : ℝ) : ℂ) * Complex.I := by
    intro z
    rw [ph_eq]
    push_cast
    ring
  simp only [e]
  rw [Summable.tsum_add (Complex.summable_ofReal.2 sc') ((Complex.summable_ofReal.2 ss').mul_right _),
    tsum_mul_right, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum]
  have : ∑' z : Pt ℤ, F (0, i) (z, i') * Real.sin (Lib.Misc.dot k (dv (0, i) (z, i'))) = 0 := hs.symm
  simp [this]

end YMFlow.M1.Quadratic
