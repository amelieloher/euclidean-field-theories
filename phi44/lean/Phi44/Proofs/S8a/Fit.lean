module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.Foundations.S7.ReferenceSmooth
import Phi44.Proofs.S8a.Fit.Analytic
import Phi44.Proofs.S8a.Fit.Envelopes
import Phi44.Proofs.S8a.Fit.Shape
import Phi44.Proofs.S8a.Expand.Average
import Phi44.Proofs.S7b.Ord5.GaussianMean
import Phi44.Proofs.S7.Ref.RealSymbol
import Phi44.Proofs.S8a.StepA.Schedule
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! The averaged Hessian estimate and the unique fit, paper lines 1742–1784. -/

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix Topology

namespace Phi44.Proofs

open Fit

variable {b m N : ℕ} [NeZero b] [NeZero N]
variable {t ν ϱ ε : ℝ} {H : TorusField N → ℝ}

private theorem trial_pos {u : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 2) : 0 < u :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le hu.1

omit [NeZero b] in
private theorem mass_pos (hb : 3 ≤ b) (ht : 0 < t) :
    0 < 1 + t * tau b m :=
  zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le (tau_mem_Icc hb m).1))

omit [NeZero b] in
private theorem mass_inv_sq_le (hb : 3 ≤ b) (ht : t ∈ Ioc (0 : ℝ) 1) :
    ((((1 + t * tau b m)⁻¹) ^ 2)⁻¹ : ℝ) ≤ 9 := by
  have hτ := tau_mem_Icc hb m
  have h := mul_le_mul ht.2 hτ.2 hτ.1 (by norm_num : (0 : ℝ) ≤ 1)
  rw [← inv_pow, inv_inv]
  exact (pow_le_pow_left₀ (mass_pos hb ht.1).le (show 1 + t * tau b m ≤ 3 by linarith only [h]) 2).trans_eq
    (by norm_num)

private theorem quartic_average_bound {B : ℝ} (hr : 0 < ϱ) (hε : 0 ≤ ε)
    (hH : ContDiff ℝ 8 H) (h4 : DerivBound ϱ 4 H ε)
    (hC : (refCov b m N ν t).PosDef) (hvar : ∀ i, refCov b m N ν t i i ≤ B)
    (xs : Fin 4 → TorusSite N) :
    |refAvgDeriv b m N ν t 4 H xs| ≤
      ε * ((2 * Real.exp (B / 2)) * convexExpMass ϱ) * env ϱ 1 xs := by
  have he (u : TorusSite N) : Integrable (fun φ => Real.exp |φ u|) (refLaw b m N ν t) ∧
      (∫ φ, Real.exp |φ u| ∂refLaw b m N ν t) ≤ 2 * Real.exp (B / 2) := by
    simpa only [refLaw, WithLp.toLp_zero, Pi.zero_apply, abs_zero, Real.exp_zero, mul_one]
      using ordFive_gaussian_abs_exp 0 (refCov b m N ν t) hC.posSemidef u (hvar u)
  exact Expand.average_envelope hr hε (by positivity) xs (fun u => (he u).1)
    (fun u => (he u).2) (quartic_integrable hr.le hε hH h4 xs) (fun φ => h4 φ xs)

private theorem averaged_slope_bound {B C : ℝ} (hs : ReferenceMatrices.contDiff.Stmt)
    (ht : 0 < t) (hν : 0 < ν) (hr : 0 < ϱ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hH : ContDiff ℝ 8 H) (h4 : DerivBound ϱ 4 H ε)
    (hpos : (refCov b m N ν t).PosDef) (hvar : ∀ i, refCov b m N ν t i i ≤ B)
    (hcov : ∀ i j, |deriv (fun u => refCov b m N u t i j) ν| ≤ C)
    (x y : TorusSite N) :
    |avgSlope b m N t H ν x y| ≤
      (C * Real.exp (B / 2) * convexExpMass ϱ ^ 3) * ε * env ϱ 1 ![x, y] := by
  let A := (2 * Real.exp (B / 2)) * convexExpMass ϱ
  have hA : 0 ≤ A := mul_nonneg (by positivity) (convexExpMass_pos hr).le
  change |deriv (fun u => refAvgHessian b m N u t H x y) ν| ≤ _
  rw [(hessian_deriv (b := b) (m := m) hs ht hν hr.le hε hH h4 x y).deriv,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ 1 / 2 * (∑ i, ∑ j, (C * (ε * A)) * env ϱ 1 (Fin.cons j (Fin.cons i ![x, y]))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hcov i j) (quartic_average_bound hr hε hH h4 hpos hvar _)
        (abs_nonneg _) hC
    _ ≤ 1 / 2 * (C * (ε * A) * (convexExpMass ϱ ^ 2 * env ϱ 1 ![x, y])) := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (envelope_sum_two hr _)
        (by positivity)) (by norm_num)
    _ = _ := by dsimp only [A]; ring

private theorem shape_error_bound {q C E S T : ℝ}
    (hq : 0 < q) (hqi : q⁻¹ ≤ 9) (hC : 0 ≤ C) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (ha : |secondMoment (avgSlope b m N t H ν)| ≤ E * ε * S)
    (hb : |matrixTotal (avgSlope b m N t H ν)| ≤ E * ε * T)
    (hcd : |secondMoment (refInvDerivT b m N ν t)| +
      |deriv (fun u => secondMoment (refInvDerivT b m N u t)) ν| ≤ C) :
    |shapeSlope b m N t H q ν + secondMoment (refInvDerivNu b m N ν t)| ≤
      (1 + E + E * S + 9 * C * (E * T + 1)) * (ε + |matrixTotal (coordB b m N t H ν)|) := by
  let B := |matrixTotal (coordB b m N t H ν)|
  have hB : 0 ≤ B := abs_nonneg _
  have hcs := (le_add_of_nonneg_right (abs_nonneg (deriv (fun u => secondMoment (refInvDerivT b m N u t)) ν))).trans hcd
  have hct := (le_add_of_nonneg_left (abs_nonneg (secondMoment (refInvDerivT b m N ν t)))).trans hcd
  unfold shapeSlope
  rw [sub_right_comm, sub_add_cancel]
  refine (abs_sub _ _).trans ?_
  rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
  calc
    _ ≤ E * ε * S + (E * ε * T * C + B * C) * 9 := by
      refine add_le_add ha (mul_le_mul ?_ hqi (inv_nonneg.mpr hq.le)
        (add_nonneg (by positivity) (mul_nonneg hB hC)))
      refine (abs_add_le ..).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hb hcs (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hct hB)
    _ ≤ _ := by
      change _ ≤ (1 + E + E * S + 9 * C * (E * T + 1)) * (ε + B)
      have hh : 0 ≤ (1 + E) * (ε + B) + E * S * B + 9 * C * (E * T * B + ε) := by positivity
      linarith only [hh]

public theorem referenceTotalsPartEnergy_of (h1 : Phi44.ReferenceTotals.partRef.Stmt)
    (h2 : Phi44.GaussianReference.Stmt) (h3 : Phi44.ReferenceMatrices.contDiff.Stmt) :
    Phi44.ReferenceTotals.partEnergy.Stmt := by
  obtain ⟨c, _, C, hC, hRef⟩ := h1
  obtain ⟨cG, _, B, _, hG⟩ := h2
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hr'
  have hr : 0 < r := hr'
  let E := C * Real.exp (B / 2) * convexExpMass r ^ 3
  let S := convexExpMass (r / 2) * ((4 / r) ^ 2 * convexExpMass (r / 4))
  let T := convexExpMass (r / 2) ^ 2
  have hE : 0 ≤ E := mul_nonneg (by positivity) (pow_nonneg (convexExpMass_pos hr).le _)
  have hS : 0 ≤ S := mul_nonneg (convexExpMass_pos (by positivity)).le
    (mul_nonneg (sq_nonneg _) (convexExpMass_pos (by positivity)).le)
  have hT : 0 ≤ T := sq_nonneg _
  let K := 1 + E + E * S + 9 * C * (E * T + 1)
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro b _ hb hob N _ hoN m t H hH ε hε h4 ν hν
  obtain ⟨ht, hsize, hsmooth, _, _, _⟩ := hH
  let q := ((1 + t * tau b m)⁻¹)^2
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr (mass_pos hb ht.1))
  have hR (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :=
    hRef b hb hob N hoN m u hu t ht hsize
  obtain ⟨hpos, hdiff, hTdiff, _, _, hzero, _, hcov, _, hcd⟩ := hR ν hν
  have hden (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      matrixTotal (refInvDerivT b m N u t) = q := (hR u hu).2.2.2.2.1
  have hv := ((hG b hb hob).1 N hoN m ν hν t ht).2.2.2.2.2.2.2.1 hsize
  have hvar (i : TorusSite N) : refCov b m N ν t i i ≤ B := by
    have hh := hv i i
    have hd : torusDist i i = 0 := by simp [torusDist, cdist]
    rw [hd, add_zero, one_pow, div_one] at hh
    exact (le_abs_self _).trans hh
  have hd := hessian_deriv (b := b) (m := m) h3 ht.1 (trial_pos hν) hr.le hε hsmooth h4
  have ha (x y : TorusSite N) : |avgSlope b m N t H ν x y| ≤ E * ε * env r 1 ![x, y] :=
    averaged_slope_bound h3 ht.1 (trial_pos hν) hr hε hC.le hsmooth h4 hpos hvar hcov x y
  constructor
  · intro x y
    refine ⟨_, (hd x y).differentiableAt.hasDerivAt, (ha x y).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show E ≤ K by dsimp only [K]; linarith only [mul_nonneg hE hS,
        show 0 ≤ 9 * C * (E * T + 1) by positivity]) hε) (convex_env_nonneg r _)
  · refine ⟨shapeSlope b m N t H q ν, shape_deriv hν (fun x y => (hd x y).differentiableAt)
      (fun x y => (hdiff x y).2.1) hzero hTdiff (totalT_diff h3 ht.1 (trial_pos hν)) hden hq.ne', ?_⟩
    exact shape_error_bound hq (mass_inv_sq_le hb ht) hC.le hE hε hS hT
      (moment_bound hr (by positivity) ha) (total_bound hr (by positivity) ha) hcd

private theorem total_move {C : ℝ} (hr : 0 < ϱ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {u v : ℝ} (hu : u ∈ Icc (1 / 2 : ℝ) 2) (hv : v ∈ Icc (1 / 2 : ℝ) 2)
    (havg : ∀ w ∈ Icc (1 / 2 : ℝ) 2, ∀ x y, ∃ d,
      HasDerivAt (fun z => refAvgHessian b m N z t H x y) d w ∧ |d| ≤ C * ε * env ϱ 1 ![x, y])
    (hinv : ∀ w ∈ Icc (1 / 2 : ℝ) 2, ∀ x y,
      DifferentiableAt ℝ (fun z => (refCov b m N z t)⁻¹ x y) w)
    (hzero : ∀ w ∈ Icc (1 / 2 : ℝ) 2, matrixTotal (refInvDerivNu b m N w t) = 0) :
    |matrixTotal (coordB b m N t H u) - matrixTotal (coordB b m N t H v)| ≤
      2 * C * (convexExpMass (ϱ / 2)) ^ 2 * ε := by
  have hd w hw (x y : TorusSite N) :
      DifferentiableAt ℝ (fun z => refAvgHessian b m N z t H x y) w :=
    (havg w hw x y).choose_spec.1.differentiableAt
  have hD (w : ℝ) (hw : w ∈ Icc (1 / 2 : ℝ) 2) :=
    coord_total_deriv (hd w hw) (hinv w hw) (hzero w hw)
  have hbd (w : ℝ) (hw : w ∈ Icc (1 / 2 : ℝ) 2) :
      ‖matrixTotal (avgSlope b m N t H w)‖ ≤ C * ε * (convexExpMass (ϱ / 2)) ^ 2 := by
    rw [Real.norm_eq_abs]
    refine total_bound hr (by positivity) fun x y => ?_
    obtain ⟨d, hder, hbound⟩ := havg w hw x y
    simpa only [avgSlope, Matrix.of_apply, hder.deriv] using hbound
  have hh := (convex_Icc (1 / 2 : ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w hw => (hD w hw).hasDerivWithinAt) hbd hv hu
  simp only [Real.norm_eq_abs] at hh
  have hab : |u - v| ≤ 2 := abs_le.mpr ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩
  exact hh.trans ((mul_le_mul_of_nonneg_left hab (by positivity)).trans_eq (by ring))

private theorem zero_on_trial {f D : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Icc (3 / 4 : ℝ) (5 / 4)) (hsmall : |f a| ≤ 1 / 8)
    (hd : ∀ u ∈ Icc (1 / 2 : ℝ) 2, HasDerivAt f (D u) u ∧ 1 ≤ D u) :
    ∃! u, u ∈ Icc (1 / 2 : ℝ) 2 ∧ f u = 0 := by
  let I := Icc (1 / 2 : ℝ) 2
  have hcont : ContinuousOn f I := fun u hu => (hd u hu).1.continuousAt.continuousWithinAt
  have hsec : ∀ x ∈ I, ∀ y ∈ I, x ≤ y → 1 * (y - x) ≤ f y - f x :=
    (convex_Icc (1 / 2 : ℝ) 2).mul_sub_le_image_sub_of_le_deriv hcont
      (fun z hz => (hd z (interior_subset hz)).1.differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z (interior_subset hz)).1.deriv ▸ (hd z (interior_subset hz)).2)
  have hL : (1 / 2 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
  have hR : (2 : ℝ) ∈ I := ⟨hL.2, le_rfl⟩
  have hA : a ∈ I := ⟨by linarith only [ha.1], by linarith only [ha.2]⟩
  have hl := hsec _ hL _ hA hA.1
  have hr := hsec _ hA _ hR hA.2
  have hsgn : (0 : ℝ) ∈ Icc (f (1 / 2)) (f 2) :=
    ⟨by linarith only [hl, ha.1, (abs_le.mp hsmall).2],
      by linarith only [hr, ha.2, (abs_le.mp hsmall).1]⟩
  obtain ⟨u, hu, huz⟩ := intermediate_value_Icc hL.2 hcont hsgn
  refine ⟨u, ⟨hu, huz⟩, ?_⟩
  intro v ⟨hv, hvz⟩
  rcases lt_trichotomy v u with h | h | h
  · have hh := hsec v hv u hu h.le
    linarith only [hh, hvz, huz, h]
  · exact h
  · have hh := hsec u hu v hv h.le
    linarith only [hh, hvz, huz, h]

private theorem unique_coordinates {θ : ℝ}
    (hset : CoordsSetting b m N θ t H)
    (hroot : ∃! u, u ∈ Icc (1 / 2 : ℝ) 2 ∧ coordPsi b m N t H u = 0)
    (h4i : ∀ u ∈ Icc (1 / 2 : ℝ) 2, ∀ xs : Fin 4 → TorusSite N,
      Integrable (fun φ => derivEntry 4 H φ xs) (refLaw b m N u t))
    (h6i : ∀ u ∈ Icc (1 / 2 : ℝ) 2, coordPsi b m N t H u = 0 → ∀ xs : Fin 6 → TorusSite N,
      Integrable (fun φ => derivEntry 6 H φ xs) (refLaw b m N u t))
    (hT : ∀ u ∈ Icc (1 / 2 : ℝ) 2, 0 < matrixTotal (refInvDerivT b m N u t))
    (hP : ∀ u ∈ Icc (1 / 2 : ℝ) 2, 0 < tensorTotal (quarticProfile b m N u t)) :
    ∃! c : ℝ × ℝ × ℝ, IsCoords b m N θ t H c.1 c.2.1 c.2.2 := by
  obtain ⟨u, ⟨hu, hz⟩, huniq⟩ := hroot
  let A := u * matrixTotal (refInvDerivT b m N u t)
  let G := 6 * u ^ 2 * tensorTotal (quarticProfile b m N u t)
  let R := matrixTotal (coordB b m N t H u) / A
  let g := tensorTotal (refAvgDeriv b m N u t 4 H) / G
  have hA : A ≠ 0 := (mul_pos (trial_pos hu) (hT u hu)).ne'
  have hG : G ≠ 0 := (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (trial_pos hu))) (hP u hu)).ne'
  have hR : u * R * matrixTotal (refInvDerivT b m N u t) = matrixTotal (coordB b m N t H u) := by
    rw [mul_right_comm, ← show A = u * matrixTotal (refInvDerivT b m N u t) from rfl, mul_comm A]
    exact div_mul_cancel₀ _ hA
  have hg : 6 * u ^ 2 * g * tensorTotal (quarticProfile b m N u t) =
      tensorTotal (refAvgDeriv b m N u t 4 H) := by
    rw [mul_right_comm, ← show G = 6 * u ^ 2 * tensorTotal (quarticProfile b m N u t) from rfl, mul_comm G]
    exact div_mul_cancel₀ _ hG
  refine ⟨(u, R, g), ⟨hset, hu, h4i u hu, h6i u hu hz, hz, hR, hg⟩, ?_⟩
  rintro ⟨v, s, k⟩ ⟨_, hv, _, _, hvz, hs, hk⟩
  have he : v = u := huniq v ⟨hv, hvz⟩
  subst v
  change u * s * matrixTotal (refInvDerivT b m N u t) = _ at hs
  change 6 * u ^ 2 * k * tensorTotal (quarticProfile b m N u t) = _ at hk
  rw [mul_right_comm] at hR hs hg hk
  exact Prod.ext rfl (Prod.ext (mul_left_cancel₀ hA (hs.trans hR.symm))
    (mul_left_cancel₀ hG (hk.trans hg.symm)))

private theorem ref_slope_lower {C c : ℝ} (hb : 3 ≤ b) (hC : 0 < C) (hc : 0 < c)
    (ht : t ∈ Ioc (0 : ℝ) (1 / 16)) (hsize : 1 ≤ t * (N : ℝ)^2)
    (hsmall : C * (1 + 24 / c^4) * t^2 ≤ 1 / 4)
    (hR : |secondMoment (refInvDerivNu b m N ν t) + 2 * ((1 + t * tau b m)⁻¹)^2| ≤
      C * (t^2 + Real.exp (-c * N))) :
    5 / 4 ≤ -secondMoment (refInvDerivNu b m N ν t) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hs := stepA_finiteSize_le hc hN hsize
  have hErr : C * (t^2 + Real.exp (-c * N)) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (add_le_add_right hs _) hC.le).trans (by
      convert hsmall using 1; ring)
  have htau := tau_mem_Icc hb m
  have hprod := mul_le_mul ht.2 htau.2 htau.1 (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hh : 1 + t * tau b m ≤ 9 / 8 := by linarith only [hprod]
  have hi : (8 / 9 : ℝ) ≤ (1 + t * tau b m)⁻¹ := by
    simpa using inv_anti₀ (mass_pos hb ht.1) hh
  have hd := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8 / 9) hi 2
  have hUpper := (abs_le.mp (hR.trans hErr)).2
  linarith only [hUpper, hd]

public theorem fittedEquation_of (h1 : Phi44.ReferenceTotals.partRef.Stmt)
    (h2 : Phi44.ReferenceTotals.partEnergy.Stmt) (h3 : Phi44.ReferenceMatrices.contDiff.Stmt) :
    Phi44.FittedEquation.Stmt := by
  obtain ⟨c, hc, C, hC, hRef⟩ := h1
  filter_upwards [h2, eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hE hr'
  have hr : 0 < r := hr'
  obtain ⟨E, hEpos, hEnergy⟩ := hE
  intro b _ hb hob
  let R := C * (1 + 24 / c^4)
  have hRpos : 0 < R := by dsimp [R]; positivity
  let θmax := min (1 / 16 : ℝ) (1 / (4 * (R + 1)))
  have hθmax : 0 < θmax := by dsimp [θmax]; positivity
  have hevent : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Iio θmax :=
    (show ∀ᶠ θ in 𝓝 (0 : ℝ), θ ∈ Iio θmax from Iio_mem_nhds hθmax).filter_mono nhdsWithin_le_nhds
  filter_upwards [hevent] with θ hθ
  let T := convexExpMass (r / 2) ^ 2
  let S := convexExpMass (r / 2) * ((4 / r)^2 * convexExpMass (r / 4))
  have hT : 0 ≤ T := sq_nonneg _
  have hS : 0 ≤ S := mul_nonneg (convexExpMass_pos (by positivity)).le
    (mul_nonneg (sq_nonneg _) (convexExpMass_pos (by positivity)).le)
  let J := T + 2 * E * T
  let P := S + 9 * C * T
  let K := E * (1 + J) + P + 1
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  let ε₀ := 1 / (8 * K)
  have hε : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hεK : K * ε₀ = 1 / 8 := by dsimp only [ε₀]; field_simp
  have hεP : P * ε₀ ≤ 1 / 8 := by
    rw [← hεK]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [mul_nonneg hEpos.le (show 0 ≤ 1 + J by positivity)]) hε.le
  have hεD : E * (1 + J) * ε₀ ≤ 1 / 8 := by
    rw [← hεK]
    exact mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith only [hP]) hε.le
  refine ⟨ε₀, hε, ?_⟩
  intro N _ hoN m t H hset h6i ν₀ hν₀ hbase h4
  obtain ⟨htθ, hsize, hH, heven, hsym, hI⟩ := hset
  have ht₁₆ : t ∈ Ioc (0 : ℝ) (1 / 16) := ⟨htθ.1, htθ.2.trans ((le_of_lt hθ).trans (min_le_left _ _))⟩
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨htθ.1, ht₁₆.2.trans (by norm_num)⟩
  have hsmall : R * t^2 ≤ 1 / 4 := by
    have ht' : t ≤ 1 / (4 * (R + 1)) := htθ.2.trans ((le_of_lt hθ).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * (R + 1))).mp ht'
    have hsq : t^2 ≤ t := by nlinarith only [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2)]
    nlinarith only [hh, mul_le_mul_of_nonneg_left hsq hRpos.le, ht.1.le]
  let q := ((1 + t * tau b m)⁻¹)^2
  have hq : 0 < q := sq_pos_of_pos (inv_pos.mpr (mass_pos hb ht.1))
  have hR (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) := hRef b hb hob N hoN m u hu t ht hsize
  have hD (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :=
    hEnergy b hb hob N hoN m t H ⟨ht, hsize, hH, heven, hsym, hI⟩ ε₀ hε.le h4 u hu
  have hinv (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) (x y : TorusSite N) := ((hR u hu).2.1 x y).2.1
  have hzero (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) := (hR u hu).2.2.2.2.2.1
  have hden (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      matrixTotal (refInvDerivT b m N u t) = q := (hR u hu).2.2.2.2.1
  have hνI : ν₀ ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith only [hν₀.1], by linarith only [hν₀.2]⟩
  have hTB := total_bound hr hε.le hbase
  have hmB := moment_bound hr hε.le hbase
  have hB (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      |matrixTotal (coordB b m N t H u)| ≤ J * ε₀ := by
    have hh := total_move hr hε.le hEpos.le hu hνI (fun w hw => (hD w hw).1) hinv hzero
    have heq : matrixTotal (coordB b m N t H u) =
        (matrixTotal (coordB b m N t H u) - matrixTotal (coordB b m N t H ν₀)) +
        matrixTotal (coordB b m N t H ν₀) := by ring
    rw [heq]
    exact (abs_add_le ..).trans ((add_le_add hh hTB).trans_eq (by dsimp only [J, T]; ring))
  have hTS (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      |secondMoment (refInvDerivT b m N u t)| ≤ C :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (hR u hu).2.2.2.2.2.2.2.2.2
  have hψ₀ : |coordPsi b m N t H ν₀| ≤ 1 / 8 := by
    unfold coordPsi shapeDefect
    rw [hden ν₀ hνI]
    refine (abs_sub _ _).trans (le_trans ?_ hεP)
    rw [div_eq_mul_inv, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hq.le)]
    refine (add_le_add hmB (mul_le_mul (mul_le_mul hTB (hTS ν₀ hνI) (abs_nonneg _) (by positivity))
      (mass_inv_sq_le hb ht) (inv_nonneg.mpr hq.le) (by positivity))).trans_eq ?_
    dsimp only [P, T, S]
    ring
  let D := shapeSlope b m N t H q
  have hDer (u : ℝ) (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
      HasDerivAt (coordPsi b m N t H) (D u) u ∧ 1 ≤ D u := by
    have hd := shape_deriv hu (fun x y => ((hD u hu).1 x y).choose_spec.1.differentiableAt)
      (hinv u hu) (hzero u hu) (hR u hu).2.2.1
      (totalT_diff h3 ht.1 (trial_pos hu)) hden hq.ne'
    obtain ⟨d, hdu, hde⟩ := (hD u hu).2
    have hdiff : D u = d := hd.unique hdu
    have hl := ref_slope_lower hb hC hc ht₁₆ hsize hsmall (hR u hu).2.2.2.2.2.2.2.2.1
    have herr := (hde.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hB u hu) _) hEpos.le)).trans
      (show E * (ε₀ + J * ε₀) ≤ 1 / 8 by convert hεD using 1; ring)
    rw [← hdiff] at herr
    exact ⟨hd, by linarith only [hl, (abs_le.mp herr).1]⟩
  have hcont : ContinuousOn D (Icc (1 / 2 : ℝ) 2) := by
    have ha (x y : TorusSite N) := hessian_deriv_continuous (b := b) (m := m) h3 ht.1 hr.le hε.le hH h4 x y
    have hBcont (x y : TorusSite N) :
        ContinuousOn (fun u => coordB b m N t H u x y) (Ioi 0) := by
      have hh : ContinuousOn (fun u => refAvgHessian b m N u t H x y) (Ioi 0) :=
        fun u hu => (hessian_deriv (b := b) (m := m) h3 ht.1 hu hr.le hε.le hH h4 x y).continuousAt.continuousWithinAt
      exact hh.sub (inv_smooth (b := b) (m := m) h3 x y ht.1).continuousOn
    exact (shape_slope_continuous h3 ht.1 ha hBcont q).mono fun u hu => trial_pos hu
  refine ⟨⟨D, hcont, fun u hu => ⟨(hDer u hu).1.hasDerivWithinAt, (by norm_num : (1 / 2 : ℝ) ≤ 1).trans
    (hDer u hu).2⟩⟩, ?_⟩
  refine unique_coordinates ⟨htθ, hsize, hH, heven, hsym, hI⟩ (zero_on_trial hν₀ hψ₀ hDer)
    (fun u _ xs => quartic_integrable hr.le hε.le hH h4 xs) h6i
    (fun u hu => (hden u hu).symm ▸ hq) ?_
  intro u hu
  rw [(hR u hu).2.2.2.2.2.2.1]
  exact pow_pos (inv_pos.mpr (mass_pos hb ht.1)) _

end Phi44.Proofs
