module

public import Phi44.Statements.Foundations.P1b.Dynamics
public import Phi44.Statements.Foundations.S1011.FreeState
public import Phi44.Statements.S9.CriticalPoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pathwise uniqueness for the critical Langevin equation

We use the drift in (e.langevin), paper line 199, and its one-sided bound
(e.cone), lines 4452–4456. For the weighted energy argument at line 4471
we integrate the finite-site inequalities before taking the infinite sum.
-/

open Filter MeasureTheory Set WithLp
open scoped ENNReal Topology

namespace Phi44.Proofs

private noncomputable def siteWeight (x : Site) : ℝ := Real.exp (-siteNorm x)

private theorem siteWeight_pos (x : Site) : 0 < siteWeight x :=
  Real.exp_pos _

private theorem siteNorm_eq_norm (x : Site) :
    siteNorm x = ‖(toLp 2 (fun k => (x k : ℝ)) : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq, siteNorm]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem siteNorm_unitVec (k : Fin 4) : siteNorm (unitVec k) = 1 := by
  rw [siteNorm_eq_norm]
  have h : (fun j => ((unitVec k) j : ℝ)) = Pi.single k 1 := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [unitVec]
    · simp [unitVec, Pi.single_eq_of_ne hj]
  rw [h, PiLp.toLp_single, PiLp.norm_single, norm_one]

private theorem siteNorm_add_le (x y : Site) :
    siteNorm (x + y) ≤ siteNorm x + siteNorm y := by
  simp only [siteNorm_eq_norm, Pi.add_apply, Int.cast_add]
  exact norm_add_le (toLp 2 fun k => (x k : ℝ)) (toLp 2 fun k => (y k : ℝ))

private theorem siteNorm_neg (x : Site) : siteNorm (-x) = siteNorm x := by
  simp only [siteNorm, Pi.neg_apply, Int.cast_neg, neg_sq]

private theorem siteWeight_le_of_add {x a : Site} (ha : siteNorm a ≤ 1) :
    siteWeight x ≤ Real.exp 1 * siteWeight (x + a) := by
  rw [siteWeight, siteWeight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [siteNorm_add_le x a, ha]

private theorem weighted_cross_le {x a : Site} (ha : siteNorm a ≤ 1) (u : Field) :
    2 * siteWeight x * u x * u (x + a) ≤
      siteWeight x * u x ^ 2 + Real.exp 1 * (siteWeight (x + a) * u (x + a) ^ 2) := by
  have h₁ : 2 * u x * u (x + a) ≤ u x ^ 2 + u (x + a) ^ 2 := by
    nlinarith only [sq_nonneg (u x - u (x + a))]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (siteWeight_pos x).le
  have h₃ := mul_le_mul_of_nonneg_right (siteWeight_le_of_add (x := x) ha)
    (sq_nonneg (u (x + a)))
  linear_combination h₂ + h₃

private theorem continuous_drift {m g : ℝ} {a : ℝ → Field}
    (ha : ∀ x, Continuous (fun t => a t x)) (x : Site) :
    Continuous (fun t => langevinDrift m g (a t) x) := by
  simp only [langevinDrift, latticeLaplacian]
  exact ((continuous_finsetSum _ fun k _ =>
    ((ha (x + unitVec k)).add (ha (x - unitVec k))).sub ((ha x).const_mul 2)).sub
      ((ha x).const_mul m)).sub (((ha x).pow 3).const_mul g)

private theorem derivative_of_difference {m g : ℝ} {a b : ℝ → Field}
    (ha : ∀ x, ContinuousOn (fun t => a t x) (Ici 0))
    (hb : ∀ x, ContinuousOn (fun t => b t x) (Ici 0))
    (hrat : ∀ (q : ℚ), (0 : ℝ) ≤ q → ∀ x,
      a q x - b q x =
        (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift m g (a s) x) -
          (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift m g (b s) x))
    (x : Site) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => a s x - b s x)
      (langevinDrift m g (a t) x - langevinDrift m g (b t) x) t := by
  -- Extend each drift continuously to use the ordinary fundamental theorem of calculus.
  let A : ℝ → Field := fun s => a (max s 0)
  let B : ℝ → Field := fun s => b (max s 0)
  have hA (y : Site) : Continuous (fun s => A s y) :=
    (ha y).comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  have hB (y : Site) : Continuous (fun s => B s y) :=
    (hb y).comp_continuous (continuous_id.max continuous_const) fun s => le_max_right s 0
  let d : ℝ → ℝ := fun s => langevinDrift m g (A s) x - langevinDrift m g (B s) x
  have hd : Continuous d := (continuous_drift hA x).sub (continuous_drift hB x)
  let J : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, d r
  have hJ (s : ℝ) : HasDerivAt J (d s) s :=
    intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable _ _)
      hd.aestronglyMeasurable.stronglyMeasurableAtFilter hd.continuousAt
  have hEq : EqOn (fun s => A s x - B s x) J
      (Ici 0 ∩ range ((↑) : ℚ → ℝ)) := by
    rintro s ⟨hs, q, rfl⟩
    change 0 ≤ (q : ℝ) at hs
    have hAB : ∀ r ∈ uIcc (0 : ℝ) (q : ℝ), A r = a r ∧ B r = b r := by
      rw [uIcc_of_le hs]
      exact fun r hr => by simp only [A, B, max_eq_left hr.1, and_self]
    change a (max (q : ℝ) 0) x - b (max (q : ℝ) 0) x = _
    rw [max_eq_left hs, hrat q hs x]
    unfold J d
    rw [intervalIntegral.integral_sub
      ((continuous_drift hA x).intervalIntegrable _ _)
      ((continuous_drift hB x).intervalIntegrable _ _)]
    congr 1
    · exact intervalIntegral.integral_congr fun r hr => by rw [(hAB r hr).1]
    · exact intervalIntegral.integral_congr fun r hr => by rw [(hAB r hr).2]
  have hClosed : closure (Ici (0 : ℝ) ∩ range ((↑) : ℚ → ℝ)) = Ici 0 := by
    rw [closure_ordConnected_inter_rat (ordConnected_Ici) ⟨0, le_rfl, 1, zero_le_one,
      zero_ne_one⟩, isClosed_Ici.closure_eq]
  have hEq' := hEq.closure ((hA x).sub (hB x)) (continuous_iff_continuousAt.mpr fun s => (hJ s).continuousAt)
  rw [hClosed] at hEq'
  have hevent : J =ᶠ[𝓝 t] (fun s => a s x - b s x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    change 0 < s at hs
    simpa only [A, B, max_eq_left hs.le] using (hEq' hs.le).symm
  have hderiv := (hJ t).congr_of_eventuallyEq hevent.symm
  simpa only [d, A, B, max_eq_left ht.le] using hderiv

private noncomputable def siteEnergy (u : Field) (x : Site) : ℝ :=
  siteWeight x * u x ^ 2

private theorem siteEnergy_nonneg (u : Field) (x : Site) : 0 ≤ siteEnergy u x :=
  mul_nonneg (siteWeight_pos x).le (sq_nonneg _)

private theorem energy_le_pathSize {a : ℝ → Field} {T t : ℝ} (ht : t ∈ Icc 0 T)
    (hsize : weightedPathSize a T < ⊤) (x : Site) :
    siteEnergy (a t) x ≤
      (ENNReal.ofReal (siteWeight x) * ⨆ s ∈ Icc 0 T, ENNReal.ofReal (a s x ^ 2)).toReal := by
  let v : Site → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (siteWeight y) * ⨆ s ∈ Icc 0 T, ENNReal.ofReal (a s y ^ 2)
  have hv : v x ≠ ⊤ := ((ENNReal.le_tsum x : v x ≤ ∑' y, v y).trans_lt hsize).ne
  have hle : ENNReal.ofReal (siteEnergy (a t) x) ≤ v x := by
    rw [siteEnergy, ENNReal.ofReal_mul (siteWeight_pos x).le]
    have hs : ENNReal.ofReal (a t x ^ 2) ≤ ⨆ s ∈ Icc 0 T, ENNReal.ofReal (a s x ^ 2) :=
      le_iSup₂_of_le t ht le_rfl
    exact mul_le_mul_right hs _
  simpa only [ENNReal.toReal_ofReal (siteEnergy_nonneg _ _)] using ENNReal.toReal_mono hv hle

private theorem energySlope_le {m g : ℝ} (hg : 0 ≤ g) (a b : Field) (x : Site) :
    let u : Field := fun y => a y - b y
    2 * siteWeight x * u x * (langevinDrift m g a x - langevinDrift m g b x) ≤
      (8 + 2 * |m|) * siteEnergy u x +
        Real.exp 1 * ∑ k : Fin 4, (siteEnergy u (x + unitVec k) + siteEnergy u (x - unitVec k)) := by
  let u : Field := fun y => a y - b y
  change 2 * siteWeight x * u x * _ ≤
    (8 + 2 * |m|) * siteEnergy u x +
      Real.exp 1 * ∑ k : Fin 4, (siteEnergy u (x + unitVec k) + siteEnergy u (x - unitVec k))
  have hdiff :
      langevinDrift m g a x - langevinDrift m g b x =
        latticeLaplacian u x - m * u x - g * (a x ^ 3 - b x ^ 3) := by
    have hlap : latticeLaplacian a x - latticeLaplacian b x = latticeLaplacian u x := by
      simp only [latticeLaplacian, ← Finset.sum_sub_distrib, u]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp only [langevinDrift] at *
    linear_combination hlap
  have hcubic : 0 ≤ u x * (a x ^ 3 - b x ^ 3) := by
    have hfactor : 0 ≤ a x ^ 2 + a x * b x + b x ^ 2 := by
      nlinarith only [sq_nonneg (a x + b x), sq_nonneg (a x), sq_nonneg (b x)]
    calc
      0 ≤ u x ^ 2 * (a x ^ 2 + a x * b x + b x ^ 2) :=
        mul_nonneg (sq_nonneg _) hfactor
      _ = u x * (a x ^ 3 - b x ^ 3) := by dsimp [u]; ring
  have hm := mul_le_mul_of_nonneg_right (neg_le_abs m) (siteEnergy_nonneg u x)
  have hc := mul_nonneg (mul_nonneg (siteWeight_pos x).le hg) hcubic
  have hdiag : 0 ≤ 4 * siteEnergy u x :=
    mul_nonneg (by norm_num) (siteEnergy_nonneg u x)
  have hneighbor (k : Fin 4) :
      2 * siteWeight x * u x * (u (x + unitVec k) + u (x - unitVec k) - 2 * u x) ≤
        2 * siteEnergy u x +
          Real.exp 1 * (siteEnergy u (x + unitVec k) + siteEnergy u (x - unitVec k)) := by
    have hp := weighted_cross_le (x := x) (le_of_eq (siteNorm_unitVec k)) u
    have hneg : siteNorm (-unitVec k) ≤ 1 := by rw [siteNorm_neg, siteNorm_unitVec]
    have hn := weighted_cross_le (x := x) hneg u
    rw [← sub_eq_add_neg] at hn
    simp only [siteEnergy] at hdiag ⊢
    linear_combination hp + hn + hdiag
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => hneighbor k
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [hdiff]
  simp only [latticeLaplacian]
  simp only [siteEnergy, Finset.sum_add_distrib] at hm hsum ⊢
  linear_combination hsum + 2 * hm + 2 * hc

private theorem difference_zero_of_growth {m g : ℝ} (hg : 0 ≤ g)
    {a b : ℝ → Field}
    (ha : ∀ x, ContinuousOn (fun t => a t x) (Ici 0))
    (hb : ∀ x, ContinuousOn (fun t => b t x) (Ici 0))
    (aSize : ∀ T, weightedPathSize a T < ⊤) (bSize : ∀ T, weightedPathSize b T < ⊤)
    (hinit : a 0 = b 0)
    (hderiv : ∀ x {t : ℝ}, 0 < t → HasDerivAt (fun s => a s x - b s x)
      (langevinDrift m g (a t) x - langevinDrift m g (b t) x) t)
    (T : ℝ) (hT : 0 ≤ T) : a T = b T := by
  let u : ℝ → Field := fun t x => a t x - b t x
  let e : ℝ → Site → ℝ := fun t x => siteEnergy (u t) x
  let E : ℝ → ℝ := fun t => ∑' x, e t x
  have he_nonneg (t : ℝ) (x : Site) : 0 ≤ e t x := siteEnergy_nonneg _ _
  have he_cont (x : Site) : ContinuousOn (fun t => e t x) (Icc 0 T) :=
    (((ha x).sub (hb x)).pow 2 |>.const_mul (siteWeight x)).mono Icc_subset_Ici_self
  let bound (f : ℝ → Field) (x : Site) : ℝ :=
    (ENNReal.ofReal (siteWeight x) * ⨆ s ∈ Icc 0 T, ENNReal.ofReal (f s x ^ 2)).toReal
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) (x : Site) : e t x ≤ 2 * (bound a x + bound b x) := by
    have hsq : (a t x - b t x) ^ 2 ≤ 2 * (a t x ^ 2 + b t x ^ 2) := by
      nlinarith only [sq_nonneg (a t x + b t x)]
    have hw := mul_le_mul_of_nonneg_left hsq (siteWeight_pos x).le
    have h₁ := energy_le_pathSize ht (aSize T) x
    have h₂ := energy_le_pathSize ht (bSize T) x
    change siteEnergy (a t) x ≤ bound a x at h₁
    change siteEnergy (b t) x ≤ bound b x at h₂
    change siteWeight x * (a t x - b t x) ^ 2 ≤ _
    simp only [siteEnergy] at h₁ h₂
    linear_combination hw + 2 * h₁ + 2 * h₂
  -- The path growth condition gives one summable majorant for the entire time interval.
  have hsum_bound (f : ℝ → Field) (hf : weightedPathSize f T < ⊤) :
      Summable (bound f) := ENNReal.summable_toReal hf.ne
  have hsum_dom : Summable (fun x => 2 * (bound a x + bound b x)) :=
    ((hsum_bound a (aSize T)).add (hsum_bound b (bSize T))).mul_left 2
  have he_sum {t : ℝ} (ht : t ∈ Icc 0 T) : Summable (e t) :=
    hsum_dom.of_nonneg_of_le (he_nonneg t) (hdom t ht)
  have hE : ContinuousOn E (Icc 0 T) := by
    refine continuousOn_tsum he_cont hsum_dom fun x t ht => ?_
    rw [Real.norm_of_nonneg (he_nonneg t x)]
    exact hdom t ht x
  have hE_nonneg (t : ℝ) : 0 ≤ E t := tsum_nonneg (he_nonneg t)
  have he_zero (x : Site) : e 0 x = 0 := by
    simp only [e, siteEnergy, u, hinit, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
  let C : ℝ := 8 + 2 * |m| + 8 * Real.exp 1
  let F : ℝ → ℝ := fun t => E (max 0 (min t T))
  have hproj (t : ℝ) : max 0 (min t T) ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hF : Continuous F :=
    hE.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) hproj
  have hFE {t : ℝ} (ht : t ∈ Icc 0 T) : F t = E t := by
    simp only [F, min_eq_left ht.2, max_eq_right ht.1]
  let slope (t : ℝ) (x : Site) :=
    2 * siteWeight x * u t x * (langevinDrift m g (a t) x - langevinDrift m g (b t) x)
  have hSlope (t : ℝ) (ht : t ∈ Icc 0 T) (S : Finset Site) :
      ∑ x ∈ S, slope t x ≤ C * F t := by
    have hsum (z : Site) : ∑ x ∈ S, e t (x + z) ≤ E t := by
      let shift : Site ≃ Site := Equiv.addRight z
      have hs : Summable (fun x => e t (shift x)) :=
        (shift.summable_iff (f := e t)).mpr (he_sum ht)
      calc
        _ ≤ ∑' x, e t (shift x) := hs.sum_le_tsum S (fun x _ => he_nonneg t (shift x))
        _ = E t := shift.tsum_eq (e t)
    have hS : ∑ x ∈ S, e t x ≤ E t :=
      (he_sum ht).sum_le_tsum S (fun x _ => he_nonneg t x)
    have hn (k : Fin 4) :
        ∑ x ∈ S, (e t (x + unitVec k) + e t (x - unitVec k)) ≤ 2 * E t := by
      rw [Finset.sum_add_distrib]
      simp only [sub_eq_add_neg]
      linarith only [hsum (unitVec k), hsum (-unitVec k)]
    have hn' := Finset.sum_le_sum (s := Finset.univ) fun k _ => hn k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hn'
    calc
      _ ≤ ∑ x ∈ S, ((8 + 2 * |m|) * e t x + Real.exp 1 *
          ∑ k : Fin 4, (e t (x + unitVec k) + e t (x - unitVec k))) :=
        Finset.sum_le_sum fun x _ => energySlope_le hg (a t) (b t) x
      _ = (8 + 2 * |m|) * (∑ x ∈ S, e t x) + Real.exp 1 *
          ∑ k : Fin 4, ∑ x ∈ S, (e t (x + unitVec k) + e t (x - unitVec k)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        rw [Finset.sum_comm (s := S)]
      _ ≤ C * F t := by
        rw [hFE ht]
        have h₁ := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 8 + 2 * |m|)
        have h₂ := mul_le_mul_of_nonneg_left hn' (Real.exp_pos 1).le
        dsimp [C]
        linear_combination h₁ + h₂
  let G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, F s
  have hG (t : ℝ) : HasDerivAt G (F t) t :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  -- Apply the differential inequality to finite sums and then take their supremum.
  have hIntegral (t : ℝ) (ht : t ∈ Icc 0 T) : E t ≤ C * G t := by
    apply (he_sum ht).tsum_le_of_sum_le
    intro S
    have hsub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := fun s =>
      ∑ x ∈ S, slope s x) (φ := fun s => C * F s) ht.1
      (continuousOn_finsetSum S fun x _ => (he_cont x).mono (Icc_subset_Icc le_rfl ht.2))
      (fun s hs => (HasDerivAt.fun_sum fun x (_ : x ∈ S) => by
        have hx := ((hderiv x hs.1).pow 2).const_mul (siteWeight x)
        have hrewrite :
            siteWeight x * (2 * (u s x) ^ (2 - 1) *
              (langevinDrift m g (a s) x - langevinDrift m g (b s) x)) = slope s x := by
          dsimp [slope]
          ring
        rw [← hrewrite]
        exact hx).hasDerivWithinAt)
      ((hF.const_mul C).continuousOn.integrableOn_Icc)
      (fun s hs => hSlope s ⟨hs.1.le, hs.2.le.trans ht.2⟩ S)
    simpa only [he_zero, Finset.sum_const_zero, sub_zero, intervalIntegral.integral_const_mul]
      using hsub
  have hG_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ G t :=
    intervalIntegral.integral_nonneg ht (fun s _ => hE_nonneg (max 0 (min s T)))
  -- The energy controls the derivative of its primitive through the integral inequality.
  have hG_zero : ∀ t ∈ Icc 0 T, G t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      ((show Differentiable ℝ G from fun t => (hG t).differentiableAt).continuous.continuousOn)
      (fun t _ => (hG t).hasDerivWithinAt) (intervalIntegral.integral_same)
    intro t ht
    have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    rw [hFE ht', Real.norm_of_nonneg (hE_nonneg t), Real.norm_of_nonneg (hG_nonneg ht.1)]
    exact hIntegral t ht'
  have ht : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hzero : E T = 0 := by
    have hle := hIntegral T ht
    rw [hG_zero T ht, mul_zero] at hle
    exact hle.antisymm (hE_nonneg T)
  funext x
  have hsingle : e T x ≤ E T :=
    (he_sum ht).le_tsum x (fun y _ => he_nonneg T y)
  rw [hzero] at hsingle
  have hzero_x := hsingle.antisymm (he_nonneg T x)
  change siteWeight x * (a T x - b T x) ^ 2 = 0 at hzero_x
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (Or.resolve_left (mul_eq_zero.mp hzero_x)
    (siteWeight_pos x).ne'))

public theorem criticalLangevinUnique_of (h1 : Phi44.CriticalPoint.Stmt)
    (h2 : Phi44.FreeStateLaw.Stmt) (h3 : Phi44.FreeStateCorrelationsNonnegative.ofLimit.Stmt) :
    Phi44.CriticalLangevinUnique.Stmt := by
  obtain ⟨g₀, hg₀, C, _, c, _, hcrit⟩ := h1
  refine ⟨g₀, hg₀, fun g hg => ⟨?_, ?_⟩⟩
  · have hc := hcrit g hg.1 hg.2.le
    exact ⟨hc.1, fun lam => (h2 g hg.1 lam).2.1, hc.2.1,
      fun lam => h3 g hg.1 lam _ (h2 g hg.1 lam).1 (hc.2.1 lam),
      hc.2.2.2.2.2.2.1⟩
  · intro Ω _ P _ ξ φ φ' hφ hφ' hinit
    change IsLangevinSolution (criticalMass g) g (criticalLaw g) ξ φ P at hφ
    change IsLangevinSolution (criticalMass g) g (criticalLaw g) ξ φ' P at hφ'
    have hrat : ∀ᵐ ω ∂P, ∀ (q : ℚ), (0 : ℝ) ≤ q → ∀ x,
        φ q ω x - φ' q ω x =
          (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift (criticalMass g) g (φ s ω) x) -
            (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift (criticalMass g) g (φ' s ω) x) := by
      rw [ae_all_iff]
      intro q
      by_cases hq : (0 : ℝ) ≤ q
      · suffices h : ∀ᵐ ω ∂P, ∀ x, φ q ω x - φ' q ω x =
            (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift (criticalMass g) g (φ s ω) x) -
              (∫ s in (0 : ℝ)..(q : ℝ), langevinDrift (criticalMass g) g (φ' s ω) x) from
          h.mono fun _ hw _ => hw
        rw [ae_all_iff]
        intro x
        filter_upwards [hφ.integral_eq q hq x, hφ'.integral_eq q hq x, hinit] with ω h h' h₀
        rw [h, h', congrFun h₀ x]
        ring
      · exact Eventually.of_forall fun _ h => (hq h).elim
    filter_upwards [hφ.continuous, hφ'.continuous, hφ.growth, hφ'.growth, hinit, hrat]
      with ω hcont hcont' hsize hsize' h₀ hq
    intro t ht
    exact difference_zero_of_growth hg.1.le hcont hcont' hsize hsize' h₀
      (fun x _ hs => derivative_of_difference hcont hcont' hq x hs) t ht

end Phi44.Proofs
