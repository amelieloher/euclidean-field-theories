module

public import Phi44Eps.Defs.S7.Shapes
public import Phi44Eps.Defs.S1112.ContinuumKernels
public import Phi44Eps.Proofs.S9.PathPosed.Means
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S1112.Free.Symbol
import Phi44Eps.Proofs.S5.FiniteSet.Groups
import Phi44Eps.Proofs.S5.KernelBounds.Heat

/-!
# Exponential decay of the kernels `Q_u`

For `u` in a compact interval of positive lengths the kernels `Q_u/u` on `ℤ³` and on `ℝ³` are bounded by `C e^{-s|x|}` (`paper/phi44eps.tex`, lines 970, 3156 and 3188: "decays exponentially"), and the sum of `e^{-s|y-z|}(1+|z|)` over
the lattice is at most `K(1+|y|)` for every `y ∈ ℝ³`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Phi44Eps.Proofs.PathPosed

theorem siteToSpace_sub (x y : Site) : siteToSpace (x - y) = siteToSpace x - siteToSpace y := by
  ext k
  simp [siteToSpace]

/-- Every point has a site at a distance of at most one. -/
private theorem exists_site (y : Space) : ∃ z : Site, ‖y - siteToSpace z‖ ≤ 1 := by
  refine ⟨fun k => round (y k), ?_⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff, one_pow, Fin.sum_univ_three]
  refine ⟨zero_le_one, ?_⟩
  have h (k : Fin 3) : ‖(y - siteToSpace fun k => round (y k)) k‖ ^ 2 ≤ 1 / 4 := by
    have h1 : ‖(y - siteToSpace fun k => round (y k)) k‖ ≤ 1 / 2 := abs_sub_round (y k)
    calc _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = _ := by norm_num
  linarith [h 0, h 1, h 2]

theorem exists_tsum_exp_le {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : Space, ∑' z : Site, ENNReal.ofReal (Real.exp (-(s * ‖y - siteToSpace z‖))) * ENNReal.ofReal (siteWeight z) ≤ ENNReal.ofReal (K * (1 + ‖y‖)) := by
  have hT := FiniteSet.tsum_exp_siteNorm_lt_top (t := s / 2) (by positivity)
  set T := ∑' z : Site, ENNReal.ofReal (Real.exp (-(s / 2 * siteNorm z))) with hTdef
  refine ⟨(1 + 2 / s) * Real.exp (s / 2) * (T.toReal + 1), by positivity, fun y => ?_⟩
  obtain ⟨z₀, hz₀⟩ := exists_site y
  have hpt (z : Site) : Real.exp (-(s * ‖y - siteToSpace z‖)) * siteWeight z ≤ (1 + 2 / s) * Real.exp (s / 2) * (1 + ‖y‖) * Real.exp (-(s / 2 * siteNorm (z - z₀))) := by
    set r := ‖y - siteToSpace z‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1 : siteWeight z ≤ (1 + ‖y‖) * (1 + r) := by
      have h : ‖siteToSpace z‖ ≤ ‖y‖ + r := by
        have := norm_sub_le y (y - siteToSpace z)
        rwa [sub_sub_cancel] at this
      have h' : siteWeight z = 1 + ‖siteToSpace z‖ := rfl
      rw [h']
      nlinarith [norm_nonneg y]
    have h2 : 1 + r ≤ (1 + 2 / s) * Real.exp (s / 2 * r) := by
      have h := Real.add_one_le_exp (s / 2 * r)
      calc 1 + r ≤ (1 + 2 / s) * (s / 2 * r + 1) := by
            have e : (1 + 2 / s) * (s / 2 * r + 1) = 1 + r + (s / 2 * r + 2 / s) := by
              field_simp
              ring
            rw [e]
            have : 0 ≤ s / 2 * r + 2 / s := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have h3 : siteNorm (z - z₀) ≤ r + 1 := by
      have e : siteToSpace (z - z₀) = (y - siteToSpace z₀) - (y - siteToSpace z) := by rw [siteToSpace_sub]; abel
      rw [siteNorm, e]
      exact (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ Real.exp (-(s * r)) * ((1 + ‖y‖) * ((1 + 2 / s) * Real.exp (s / 2 * r))) := by gcongr; exact h1.trans (by gcongr)
      _ = (1 + 2 / s) * (1 + ‖y‖) * (Real.exp (-(s * r)) * Real.exp (s / 2 * r)) := by ring
      _ ≤ (1 + 2 / s) * (1 + ‖y‖) * (Real.exp (s / 2) * Real.exp (-(s / 2 * siteNorm (z - z₀)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith
      _ = _ := by ring
  calc _ ≤ ∑' z : Site, ENNReal.ofReal ((1 + 2 / s) * Real.exp (s / 2) * (1 + ‖y‖)) * ENNReal.ofReal (Real.exp (-(s / 2 * siteNorm (z - z₀)))) := by
        refine ENNReal.tsum_le_tsum fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal ((1 + 2 / s) * Real.exp (s / 2) * (1 + ‖y‖)) * T := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight z₀).tsum_eq fun z => ENNReal.ofReal (Real.exp (-(s / 2 * siteNorm z)))
    _ ≤ _ := by
        refine (le_of_eq (by rw [ENNReal.ofReal_mul (q := T.toReal) (by positivity), ENNReal.ofReal_toReal hT.ne])).trans
          (ENNReal.ofReal_le_ofReal (p := (1 + 2 / s) * Real.exp (s / 2) * (1 + ‖y‖) * T.toReal) ?_)
        have h0 : 0 ≤ (1 + 2 / s) * Real.exp (s / 2) * (1 + ‖y‖) := by positivity
        linarith

/-! ### The kernels -/

theorem continuousOn_cutMass (ε : ℝ) {a b : ℝ} (ha : 0 < a) : ContinuousOn (cutMass ε) (Icc a b) := by
  unfold cutMass
  exact (continuousOn_id.rpow_const fun u hu => Or.inl (ha.trans_le hu.1).ne').div_const _

theorem abs_heatKernel_le {b : ℝ} (hb : 0 < b) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ b → ∀ x : Site, |heatKernel (u ^ 2) x| ≤ C * Real.exp (-(1 / (b + 1) * siteNorm x)) := by
  obtain ⟨C, hC⟩ := heatKernelBounds.1 0 1 one_pos
  refine ⟨|C| + Real.exp (6 * Real.exp 1), by positivity, fun u hu hub x => ?_⟩
  have hx : 0 ≤ siteNorm x := norm_nonneg _
  have hb1 : 0 < b + 1 := by linarith
  rcases le_total 1 u with h | h
  · have h1 := hC (u ^ 2) (one_le_pow₀ h) x [] rfl
    rw [Real.sqrt_sq hu.le, one_mul] at h1
    refine (h1.trans ?_ : |heatKernel (u ^ 2) x| ≤ |C| * Real.exp (-(1 / (b + 1) * siteNorm x))).trans (by gcongr; linarith [Real.exp_pos (6 * Real.exp 1)])
    have h2 : (u ^ 2) ^ (-((3 + ((0 : ℕ) : ℝ)) / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ h) (by norm_num)
    have h3 : 1 / (b + 1) * siteNorm x ≤ siteNorm x / u := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hx hu (by linarith)
    refine mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (mul_le_of_le_one_right (abs_nonneg C) h2)) (Real.exp_le_exp.2 (by linarith)) (by positivity) (abs_nonneg C)
  · have hu1 : u ^ 2 ≤ 1 := pow_le_one₀ hu.le h
    have h1 := heatKernelBounds.2.2 (u ^ 2) (by positivity) hu1 x
    rw [abs_of_nonneg (Kernels.heatKernel_nonneg (by positivity) x)]
    set n := siteOneNorm x
    have h2 := Real.pow_div_factorial_le_exp (6 * Real.exp 1) (by positivity) n
    have h3 : (6 * u ^ 2) ^ n / n.factorial ≤ Real.exp (6 * Real.exp 1) * Real.exp (-(n : ℝ)) := by
      calc _ ≤ (6 : ℝ) ^ n / n.factorial := by gcongr; linarith
        _ = (6 * Real.exp 1) ^ n / n.factorial * Real.exp (-(n : ℝ)) := by
            rw [mul_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
            field_simp
        _ ≤ _ := by gcongr
    refine (h1.trans h3).trans ?_
    have h4 : 1 / (b + 1) * siteNorm x ≤ n := by
      refine le_trans ?_ (KernelBounds.siteNorm_le_siteOneNorm x)
      rw [one_div_mul_eq_div]
      exact div_le_self hx (by linarith)
    exact mul_le_mul (by linarith [abs_nonneg C]) (Real.exp_le_exp.2 (by linarith)) (by positivity) (by positivity)

/-- The kernel of situation (b). -/
theorem exists_flowKernel_le (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ x : Site, |flowKernel ε u x / u| ≤ C * Real.exp (-(1 / (b + 1) * siteNorm x)) := by
  obtain ⟨C, hC, h⟩ := abs_heatKernel_le (ha.trans_le hab)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun u => alphaExp ε * cutMass ε u / u)
    ((continuousOn_const.mul (continuousOn_cutMass ε (b := b) ha)).div continuousOn_id fun u hu => (ha.trans_le hu.1).ne')
  refine ⟨|A| * C, by positivity, fun u hu x => ?_⟩
  have e : flowKernel ε u x / u = alphaExp ε * cutMass ε u / u * heatKernel (u ^ 2) x := by
    rw [flowKernel, smoothingKernel]
    ring
  rw [e, abs_mul, mul_assoc]
  exact mul_le_mul ((hA u hu).trans (le_abs_self A)) (h u (ha.trans_le hu.1) hu.2 x) (abs_nonneg _) (abs_nonneg A)

/-- The kernel of situation (a). -/
theorem exists_cutDensity_le (ε : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc a b, ∀ y : Space, |cutDensity ε u y / 2 / u| ≤ C * Real.exp (-(1 / b * ‖y‖)) := by
  have hb := ha.trans_le hab
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun u : ℝ => alphaExp ε * cutMass ε u * (4 * Real.pi * u ^ 2) ^ (-(3 / 2) : ℝ) / 2 / u) (s := Icc a b) (by
    refine ContinuousOn.div (ContinuousOn.div_const ((continuousOn_const.mul (continuousOn_cutMass ε ha)).mul ?_) _) continuousOn_id fun u hu => (ha.trans_le hu.1).ne'
    refine ContinuousOn.rpow_const (by fun_prop) fun u hu => Or.inl ?_
    have := ha.trans_le hu.1
    positivity)
  refine ⟨|A| * Real.exp 1, by positivity, fun u hu y => ?_⟩
  have hu0 := ha.trans_le hu.1
  have e : cutDensity ε u y / 2 / u = alphaExp ε * cutMass ε u * (4 * Real.pi * u ^ 2) ^ (-(3 / 2) : ℝ) / 2 / u * Real.exp (-(‖y‖ ^ 2 / (4 * u ^ 2))) := by
    rw [cutDensity, spaceHeatKernel]
    ring
  rw [e, abs_mul, mul_assoc |A|, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul ((hA u hu).trans (le_abs_self A)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg A)
  have h1 : 1 / b * ‖y‖ ≤ ‖y‖ / u := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (norm_nonneg y) hu0 hu.2
  have h2 : ‖y‖ ^ 2 / (4 * u ^ 2) - ‖y‖ / u + 1 = (‖y‖ / (2 * u) - 1) ^ 2 := by
    field_simp
    ring
  linarith [sq_nonneg (‖y‖ / (2 * u) - 1)]

end Phi44Eps.Proofs.PathPosed
