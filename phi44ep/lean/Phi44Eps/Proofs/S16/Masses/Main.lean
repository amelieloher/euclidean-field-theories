module

public import Phi44Eps.Statements.S16.Facts
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S16.Laws.Joint
import Phi44Eps.Proofs.S16.Masses.Heat
import Phi44Eps.Proofs.S5.FiniteSet.Periodic
import Phi44Eps.Proofs.S9.Tangent.Response

/-!
# The mass of the covariance and the decay of the smoothing kernels (e.obs.mass, e.obs.heat)

Paper `paper/phi44eps.tex`, lines 5981 and 6019.

* `obsMass`: the bounds of a good torus (`GoodTorusBounds`) and `g_R ≤ ḡ`. At zero source the covariance `G_R(x,0)` is the two-point function.
* `obsHeatDecay`: the first two terms are `ObsMasses.exists_torusHeat_decay`. The third is the convolution of the first with `G_r`, whose sum against `e^{4c₁|x|/r}` is at most `C r^α` by `obsMass`.
-/

public section

open Filter Finset
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

/-- **The mass and the row bound on the torus** (`Phi44Eps.ObsMass.Stmt`, e.obs.mass, line 5981, and e.vol.row). -/
theorem obsMass : Phi44Eps.ObsMass.Stmt := fun K => by
  obtain ⟨Cw, h⟩ := goodTorusBounds.exists
  obtain ⟨c, C, hc, hC, h⟩ := h K
  obtain ⟨δ, h⟩ := Eventually.exists h
  obtain ⟨gw, h⟩ := h.exists
  filter_upwards [Ioo_mem_nhdsGT (show 0 < c / 8 by positivity)] with c₁ hc₁
  refine ⟨C, hC, 1, one_pos, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with Rstar ⟨ε₀, hε₀, h⟩ hR0
  refine ⟨min (ε₀ / 2) (1 / 5), lt_min (half_pos hε₀) (by norm_num), fun M gbar Rmax _ hM R hsR hR => ?_⟩
  have hA := hM.isAdmissible (min_le_right _ _) hR0
  have hR1 : 0 < R := hR0.trans_le (hM.Rstar_le.trans hsR)
  have hε : M.ε < ε₀ := (hM.ε_le.trans (min_le_left _ _)).trans_lt (half_lt_self hε₀)
  obtain ⟨-, -, h1, -, -, -, h2⟩ := (h M.ε hM.ε_pos hε M.g hA.param.1 M.lam M.N Rmax hM.good).1 R ⟨hM.Rstar_le.trans hsR, hR⟩
  have e (x : TorusSite M.N) : M.cov (.ofReal R) x 0 = twoPoint (torusCutLaw M.N M.ε M.g M.lam R 0) x := by
    rw [ObsModel.cov, ObsModel.covAt, ObsModel.spinLaw, ObsLaws.cutLawTop_ofReal hR1, SourceTangent.fieldCov_zero_eq_twoPoint hA.param]
  have h0 (x : TorusSite M.N) : 0 ≤ twoPoint (torusCutLaw M.N M.ε M.g M.lam R 0) x := SourceTangent.twoPoint_nonneg hA.ε_nonneg hA.ε_le hA.param hR1 x
  simp only [ObsModel.chi, e]
  refine ⟨h2.trans (mul_le_mul_of_nonneg_left (hM.coupling_le R hsR) hC.le), h0, le_trans (sum_le_sum fun x _ => ?_) h1⟩
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (FiniteSet.torusNorm_nonneg x)) hR1.le)) (h0 x)
  linarith [hc₁.2]

/-- **Decay of the smoothing kernels** (`Phi44Eps.ObsHeatDecay.Stmt`, e.obs.heat, line 6019). -/
theorem obsHeatDecay : Phi44Eps.ObsHeatDecay.Stmt := fun K => by
  obtain ⟨A, hA, hheat⟩ := ObsMasses.exists_torusHeat_decay
  filter_upwards [obsMass K, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with c₁ ⟨C, hC, g₀, hg₀, h⟩ hc₁
  refine ⟨2 * A + A * C, by positivity, g₀, hg₀, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with Rstar ⟨ε₀, hε₀, h⟩ hR2
  refine ⟨ε₀, hε₀, fun M gbar Rmax hg hM r hsr hr x => ?_⟩
  obtain ⟨-, hG0, hG⟩ := h M gbar Rmax hg hM r hsr hr
  have hr2 : 2 ≤ r := hR2.trans (hM.Rstar_le.trans hsr)
  have hr0 : 0 < r := by linarith
  have hrN : r ≤ M.N := hr.trans hM.good.le_side
  have hr3 : 0 < r ^ (-3 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have hc0 : 0 < c₁ := hc₁.1
  have hdecay (t : ℝ) (h1 : r ^ 2 / 2 ≤ t) (h2 : t ≤ r ^ 2) (y : TorusSite M.N) : torusHeatKernel M.N t y ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r y := by
    refine (hheat M.N r t hr2 hrN h1 h2 y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity))
    have h3 : 4 * c₁ * torusNorm y ≤ torusNorm y / 2 := by nlinarith [FiniteSet.torusNorm_nonneg y, hc₁.2]
    calc 4 * c₁ * torusNorm y / r ≤ torusNorm y / 2 / r := div_le_div_of_nonneg_right h3 hr0.le
      _ = _ := div_div _ _ _
  have e1 (a b : TorusSite M.N) : M.smooth r a b = torusHeatKernel M.N (r ^ 2 / 2) (a - b) := rfl
  have e2 (a b : TorusSite M.N) : smoothMatrix M.N r a b = torusHeatKernel M.N (r ^ 2) (a - b) := rfl
  have hsq : 0 ≤ r ^ 2 := sq_nonneg r
  have p1 (a b : TorusSite M.N) : 0 ≤ M.smooth r a b := by rw [e1]; exact Kernels.torusHeatKernel_nonneg _ (by positivity) _
  have p2 (a b : TorusSite M.N) : 0 ≤ smoothMatrix M.N r a b := by rw [e2]; exact Kernels.torusHeatKernel_nonneg _ hsq _
  have b1 (a b : TorusSite M.N) : M.smooth r a b ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r (a - b) := by rw [e1]; exact hdecay _ le_rfl (by linarith) _
  have b2 : smoothMatrix M.N r x 0 ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x := by
    have h := hdecay _ (by linarith) le_rfl (x - 0)
    rwa [← e2, sub_zero] at h
  have b1' := b1 x 0
  rw [sub_zero] at b1'
  refine ⟨p1 x 0, p2 x 0, sum_nonneg fun y _ => mul_nonneg (p1 x y) (hG0 y), ?_⟩
  have hw : 0 < decayWeight (4 * c₁) r x := Real.exp_pos _
  -- the weight is submultiplicative
  have hsub (y : TorusSite M.N) : decayWeight (4 * c₁) r (x - y) ≤ decayWeight (4 * c₁) r x * Real.exp (8 * c₁ * torusNorm y / r) := by
    unfold decayWeight
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 := FiniteSet.torusNorm_add_le (x - y) y
    rw [sub_add_cancel] at h1
    have h2 := FiniteSet.torusNorm_nonneg y
    have h3 : 4 * c₁ * torusNorm x ≤ 4 * c₁ * torusNorm (x - y) + 8 * c₁ * torusNorm y := by nlinarith
    have h4 := div_le_div_of_nonneg_right h3 hr0.le
    rw [add_div] at h4
    linarith
  have b3 : (M.smooth r * M.cov (.ofReal r)) x 0 ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x * (C * r ^ M.α) := by
    rw [Matrix.mul_apply]
    calc ∑ y, M.smooth r x y * M.cov (.ofReal r) y 0
        ≤ ∑ y, A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x * (M.cov (.ofReal r) y 0 * Real.exp (8 * c₁ * torusNorm y / r)) := sum_le_sum fun y _ => by
          calc M.smooth r x y * M.cov (.ofReal r) y 0
              ≤ A * r ^ (-3 : ℝ) * (decayWeight (4 * c₁) r x * Real.exp (8 * c₁ * torusNorm y / r)) * M.cov (.ofReal r) y 0 :=
                mul_le_mul_of_nonneg_right ((b1 x y).trans (mul_le_mul_of_nonneg_left (hsub y) (by positivity))) (hG0 y)
            _ = _ := by ring
      _ = A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x * ∑ y, M.cov (.ofReal r) y 0 * Real.exp (8 * c₁ * torusNorm y / r) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hG (by positivity)
  have hα : 0 < r ^ (-M.α) := Real.rpow_pos_of_pos hr0 _
  have hα1 : r ^ (-M.α) * r ^ M.α = 1 := by rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  have b4 : r ^ (-M.α) * (M.smooth r * M.cov (.ofReal r)) x 0 ≤ A * C * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x := by
    calc _ ≤ r ^ (-M.α) * (A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x * (C * r ^ M.α)) := mul_le_mul_of_nonneg_left b3 hα.le
      _ = r ^ (-M.α) * r ^ M.α * (A * C * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x) := by ring
      _ = _ := by rw [hα1, one_mul]
  calc _ ≤ A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x + A * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x + A * C * r ^ (-3 : ℝ) * decayWeight (4 * c₁) r x :=
        add_le_add (add_le_add b1' b2) b4
    _ = _ := by ring

end Phi44Eps.Proofs
