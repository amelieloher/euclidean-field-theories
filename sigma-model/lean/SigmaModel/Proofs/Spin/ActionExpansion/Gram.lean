module

public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-!
# Local Gram functions for SpinActionExpansion

The kinetic and observation costs at L3324 and L3477 are functions of the
quadratic Gram coordinates. This makes their linear and quadratic Taylor
terms the required homogeneous polynomials in the tangent field.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace SigmaModel.SpinActionExpansion

noncomputable section

variable {J : Type*} [Fintype J]

/-- A scalar product of graph spins as a function of the tangent Gram entries. -/
def gramSpin (i j : J) (G : J × J → ℝ) : ℝ :=
  Real.sqrt (1 - G (i, i)) * Real.sqrt (1 - G (j, j)) + G (i, j)

omit [Fintype J] in
theorem gramSpin_zero (i j : J) : gramSpin i j 0 = 1 := by
  simp [gramSpin]

def gramEntry (i j : J) : (J × J → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (i, j)

/-- The linear variation of the scalar product in Gram entries. -/
def gramSpinLinear (i j : J) : (J × J → ℝ) →L[ℝ] ℝ :=
  gramEntry i j - (1 / 2 : ℝ) • (gramEntry i i + gramEntry j j)

private theorem sqrt_one_sub_hasFDerivAt (i : J) :
    HasFDerivAt (fun G : J × J → ℝ => Real.sqrt (1 - G (i, i)))
      (-((1 / 2 : ℝ) • gramEntry i i)) 0 := by
  have he : HasFDerivAt (fun G : J × J → ℝ => 1 - G (i, i)) (-gramEntry i i) 0 :=
    (gramEntry i i).hasFDerivAt.const_sub 1
  have h := he.sqrt (by simp)
  simpa only [Pi.zero_apply, sub_zero, Real.sqrt_one, mul_one, smul_neg] using h

theorem gramSpin_hasFDerivAt (i j : J) :
    HasFDerivAt (gramSpin i j) (gramSpinLinear i j) 0 := by
  have hd := ((sqrt_one_sub_hasFDerivAt i).mul (sqrt_one_sub_hasFDerivAt j)).add
    (gramEntry i j).hasFDerivAt
  have he : (Real.sqrt (1 - (0 : J × J → ℝ) (i, i)) • (-((1 / 2 : ℝ) • gramEntry j j)) +
      Real.sqrt (1 - (0 : J × J → ℝ) (j, j)) • (-((1 / 2 : ℝ) • gramEntry i i)) +
      gramEntry i j) = gramSpinLinear i j := by
    ext G
    simp [gramSpinLinear]
    ring
  rw [he] at hd
  exact hd

private theorem sqrt_analyticAt_one : AnalyticAt ℝ Real.sqrt 1 := by
  have hl := analyticAt_log (by norm_num : (0 : ℝ) < 1)
  have he : AnalyticAt ℝ (fun y => Real.exp ((1 / 2 : ℝ) * Real.log y)) 1 :=
    analyticAt_rexp.comp (f := fun y : ℝ => (1 / 2 : ℝ) * Real.log y)
      (analyticAt_const.mul hl)
  refine he.congr ?_
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [mul_comm, ← Real.rpow_def_of_pos hy, Real.sqrt_eq_rpow]

private theorem sqrt_one_sub_analyticAt (i : J) :
    AnalyticAt ℝ (fun G : J × J → ℝ => Real.sqrt (1 - G (i, i))) 0 := by
  have h : AnalyticAt ℝ (fun G : J × J → ℝ => 1 - G (i, i)) 0 :=
    analyticAt_const.sub ((gramEntry i i).analyticAt 0)
  have hs : AnalyticAt ℝ Real.sqrt ((fun G : J × J → ℝ => 1 - G (i, i)) 0) := by
    simpa only [Pi.zero_apply, sub_zero] using sqrt_analyticAt_one
  exact hs.comp (f := fun G : J × J → ℝ => 1 - G (i, i)) h

theorem gramSpin_analyticAt (i j : J) : AnalyticAt ℝ (gramSpin i j) 0 :=
  ((sqrt_one_sub_analyticAt i).mul (sqrt_one_sub_analyticAt j)).add ((gramEntry i j).analyticAt 0)

def gramSum {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → J)
    (G : J × J → ℝ) : ℝ :=
  ∑ k, w k * gramSpin (a k) (b k) G

def gramSumLinear {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → J) :
    (J × J → ℝ) →L[ℝ] ℝ :=
  ∑ k, w k • gramSpinLinear (a k) (b k)

omit [Fintype J] in
private theorem gramSum_zero {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → J) :
    gramSum w a b 0 = ∑ k, w k := by simp [gramSum, gramSpin_zero]

private theorem gramSum_hasFDerivAt {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → J) :
    HasFDerivAt (gramSum w a b) (gramSumLinear w a b) 0 := by
  exact HasFDerivAt.fun_sum fun k _ => (gramSpin_hasFDerivAt (a k) (b k)).const_mul (w k)

private theorem gramSum_analyticAt {ι : Type*} [Fintype ι] (w : ι → ℝ) (a b : ι → J) :
    AnalyticAt ℝ (gramSum w a b) 0 := by
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    analyticAt_const.mul (gramSpin_analyticAt (a k) (b k))

/-- The observation cost divided by the strength on the mean-direction branch. -/
def gramObservation (w : J → ℝ) (y : J) (G : J × J → ℝ) : ℝ :=
  1 - gramSum w (fun _ => y) id G /
    Real.sqrt (gramSum (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd G)

/-- The observation contribution to the leading Gaussian form. -/
def gramObservationLinear (w : J → ℝ) (y : J) : (J × J → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • gramSumLinear (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd -
    gramSumLinear w (fun _ => y) id

private theorem gramSum_pair_zero {w : J → ℝ} (hw : ∑ j, w j = 1) :
    gramSum (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd 0 = 1 := by
  rw [gramSum_zero, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hw, mul_one]
  exact hw

theorem gramObservation_zero {w : J → ℝ} (hw : ∑ j, w j = 1) (y : J) :
    gramObservation w y 0 = 0 := by
  simp [gramObservation, gramSum_pair_zero hw, gramSum_zero, hw]

theorem gramObservation_analyticAt {w : J → ℝ} (hw : ∑ j, w j = 1) (y : J) :
    AnalyticAt ℝ (gramObservation w y) 0 := by
  let b := gramSum (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd
  have hb : b 0 = 1 := gramSum_pair_zero hw
  have hS : AnalyticAt ℝ Real.sqrt (b 0) := hb ▸ sqrt_analyticAt_one
  have hB := hS.comp (gramSum_analyticAt (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd)
  exact analyticAt_const.sub ((gramSum_analyticAt w (fun _ => y) id).div hB
    (by simp [gramSum_pair_zero hw]))

theorem gramObservation_hasFDerivAt {w : J → ℝ} (hw : ∑ j, w j = 1) (y : J) :
    HasFDerivAt (gramObservation w y) (gramObservationLinear w y) 0 := by
  have hn := gramSum_hasFDerivAt w (fun _ => y) id
  have hd := gramSum_hasFDerivAt (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd
  have hs := hd.sqrt (by rw [gramSum_pair_zero hw]; norm_num)
  have hne : Real.sqrt (gramSum (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd 0) ≠ 0 :=
    by simp [gramSum_pair_zero hw]
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt 0 hs
  have he := (hn.mul hinv).const_sub 1
  have he' : HasFDerivAt (fun G => 1 - gramSum w (fun _ => y) id G *
      (Real.sqrt (gramSum (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd G))⁻¹)
      (-gramSumLinear w (fun _ => y) id +
        (2 : ℝ)⁻¹ • gramSumLinear (fun k : J × J => w k.1 * w k.2) Prod.fst Prod.snd) 0 := by
    simpa [gramSum_pair_zero hw, gramSum_zero, hw] using he
  unfold gramObservation gramObservationLinear
  simp only [div_eq_mul_inv, one_mul, sub_eq_add_neg, add_comm] at he' ⊢
  exact he'

theorem gramObservationLinear_apply {w : J → ℝ} (hw : ∑ j, w j = 1) (y : J)
    (G : J × J → ℝ) :
    gramObservationLinear w y G =
      (G (y, y) + ∑ i, ∑ j, w i * w j * G (i, j)) / 2 - ∑ j, w j * G (y, j) := by
  simp only [gramObservationLinear, gramSumLinear, gramSpinLinear, gramEntry, sub_apply,
    smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply,
    Fintype.sum_prod_type, id_eq, smul_eq_mul]
  have h₀ (y : J) : (∑ j, w j * ((1 / 2 : ℝ) * (G (y, y) + G (j, j)))) =
      (G (y, y) + ∑ j, w j * G (j, j)) / 2 := by
    calc
      _ = (1 / 2 : ℝ) * ∑ j, (w j * G (y, y) + w j * G (j, j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]; ring
  have h₁ (i : J) : (∑ j, w i * w j * ((1 / 2 : ℝ) * (G (i, i) + G (j, j)))) =
      (w i / 2) * (G (i, i) + ∑ j, w j * G (j, j)) := by
    calc
      _ = w i * ∑ j, w j * ((1 / 2 : ℝ) * (G (i, i) + G (j, j))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h₀ i]; ring
  have h₂ : (∑ i, (w i / 2) * (G (i, i) + ∑ j, w j * G (j, j))) = ∑ i, w i * G (i, i) := by
    calc
      _ = (1 / 2 : ℝ) * ∑ i, (w i * G (i, i) + w i * ∑ j, w j * G (j, j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, h₀, h₁, h₂]
  ring

/-- A tangent scalar product when the tangent plane is based at a chart spin. -/
def gramRelative (o i j : J) (G : J × J → ℝ) : ℝ :=
  gramSpin i j G - gramSpin o i G * gramSpin o j G

omit [Fintype J] in
theorem gramRelative_zero (o i j : J) : gramRelative o i j 0 = 0 := by
  simp [gramRelative, gramSpin_zero]

theorem gramRelative_analyticAt (o i j : J) : AnalyticAt ℝ (gramRelative o i j) 0 :=
  (gramSpin_analyticAt i j).sub ((gramSpin_analyticAt o i).mul (gramSpin_analyticAt o j))

theorem gramRelative_hasFDerivAt (o i j : J) :
    HasFDerivAt (gramRelative o i j)
      (gramEntry i j - gramEntry o i - gramEntry o j + gramEntry o o) 0 := by
  have hd := (gramSpin_hasFDerivAt i j).sub
    ((gramSpin_hasFDerivAt o i).mul (gramSpin_hasFDerivAt o j))
  have hlin : gramSpinLinear i j -
      (gramSpin o i 0 • gramSpinLinear o j + gramSpin o j 0 • gramSpinLinear o i) =
      gramEntry i j - gramEntry o i - gramEntry o j + gramEntry o o := by
    ext G
    simp [gramSpin_zero, gramSpinLinear]
    ring
  rw [hlin] at hd
  exact hd

/-- The one-site log area term on the interior of the graph chart. -/
def gramArea (i : J) (G : J × J → ℝ) : ℝ := Real.log (1 - G (i, i)) / 2

theorem gramArea_analyticAt (i : J) : AnalyticAt ℝ (gramArea i) 0 := by
  have h : AnalyticAt ℝ (fun G : J × J → ℝ => 1 - G (i, i)) 0 :=
    analyticAt_const.sub ((gramEntry i i).analyticAt 0)
  have hl : AnalyticAt ℝ Real.log ((fun G : J × J → ℝ => 1 - G (i, i)) 0) :=
    analyticAt_log (by simp)
  exact (hl.comp (f := fun G : J × J → ℝ => 1 - G (i, i)) h).div
    (analyticAt_const (v := (2 : ℝ))) (by norm_num)

end

end SigmaModel.SpinActionExpansion

