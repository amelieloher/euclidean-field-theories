module

public import Phi44Eps.Statements.Foundations.P1a.Kernels
public import Phi44Eps.Statements.S5.KernelStatements
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Kernels.Cut
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.Foundations.Kernels.PowerIntegral
import Phi44Eps.Proofs.Foundations.Kernels.Subordination
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The kernels on the torus as sums over the periodic images

The target is `torusKernelPeriodisation` (`paper/phi44eps.tex`, lines 758, 5453). For the heat kernel the sum over the images is Poisson summation, already proved with the
sum over all sites `z` of `ℤ³` that project to the given site of the torus (`Kernels.hasSum_torusHeatKernel`). For `A` and `D_R` it is integrated in time. The sum over `z` and the
time integral are exchanged by dominated convergence:

* for `D_R` the sum of the dominating functions is `t^{-1-α/2}` on `(R²,∞)`;
* for `A` it is `∑ₓ |δ₀(x) - p_t(x)| t^{-1-α/2} = 2(1 - p_t(0)) t^{-1-α/2}`, integrable on `(0,∞)` by the subordination formula at `x = 0`.
-/

public section

open MeasureTheory Set

namespace Phi44Eps.Proofs

namespace Periodisation

/-! ### The images of a site of the torus -/

private theorem image_injective (N : ℕ) [NeZero N] (x : TorusSite N) :
    Function.Injective fun z : Site => torusRep x + (N : ℤ) • z := by
  intro z w h
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  funext k
  have hk := congrFun h k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_right_inj] at hk
  exact mul_left_cancel₀ hN hk

private theorem torusProj_image (N : ℕ) (x : TorusSite N) (z : Site) : torusProj N (torusRep x + (N : ℤ) • z) = x := by
  conv_rhs => rw [← torusProj_torusRep x]
  funext k
  simp [torusProj]

private theorem mem_range_image (N : ℕ) {x : TorusSite N} {z : Site} (h : torusProj N z = x) :
    z ∈ Set.range fun w : Site => torusRep x + (N : ℤ) • w := by
  have hk (k : Fin 3) : ∃ c : ℤ, z k = torusRep x k + N * c := by
    have h1 : ((torusRep x k : ℤ) : ZMod N) = (z k : ZMod N) := by
      have h2 := congrFun ((torusProj_torusRep x).trans h.symm) k
      exact h2
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
    exact ⟨c, by linarith⟩
  choose c hc using hk
  exact ⟨c, funext fun k => by simp [hc k]⟩

/-- The sum over the images is the sum over the sites with the given projection. -/
theorem hasSum_images_iff (N : ℕ) [NeZero N] (x : TorusSite N) (f : Site → ℝ) (a : ℝ) :
    HasSum (fun z : Site => f (torusRep x + (N : ℤ) • z)) a ↔ HasSum (fun z : Site => if torusProj N z = x then f z else 0) a := by
  rw [← (image_injective N x).hasSum_iff (f := fun z : Site => if torusProj N z = x then f z else 0)
    fun z hz => ite_eq_right fun h => hz (mem_range_image N h)]
  refine iff_of_eq (congrArg (fun g => HasSum g a) (funext fun z => ?_))
  exact (ite_eq_left (torusProj_image N x z)).symm

/-- The sums over the sites with a given projection add up to the sum over `ℤ³`. -/
theorem hasSum_of_fibres (N : ℕ) [NeZero N] {f : Site → ℝ} {F : TorusSite N → ℝ}
    (h : ∀ x, HasSum (fun z : Site => if torusProj N z = x then f z else 0) (F x)) : HasSum f (∑ x, F x) := by
  refine (hasSum_sum fun x (_ : x ∈ Finset.univ) => h x).congr_fun fun z => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-! ### The kernel of `D_R` -/

/-- `D_R` on the torus as a sum over the sites with a given projection. -/
theorem hasSum_torusCutKernel (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {R : ℝ} (hR : 0 < R) (x : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x then cutKernel ε R z else 0) (torusCutKernel N ε R x) := by
  have hint := (cutKernelMass ε hε hε1 R hR).1
  have hR2 : 0 < R ^ 2 := by positivity
  have hpow := integrableOn_Ioi_rpow_of_lt (a := -1 - alphaExp ε / 2) (by rw [alphaExp]; linarith) hR2
  have hsum : ∀ᵐ t ∂volume.restrict (Ioi (R ^ 2)),
      HasSum (fun z : Site => heatKernel t z * t ^ (-1 - alphaExp ε / 2)) (t ^ (-1 - alphaExp ε / 2)) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => by
      have h := (Kernels.hasSum_heatKernel (hR2.trans ht).le).mul_right (t ^ (-1 - alphaExp ε / 2))
      rwa [one_mul] at h)
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (R ^ 2)))
    (F := fun (z : Site) t => (if torusProj N z = x then heatKernel t z else 0) * t ^ (-1 - alphaExp ε / 2))
    (f := fun t => torusHeatKernel N t x * t ^ (-1 - alphaExp ε / 2))
    (fun z t => heatKernel t z * t ^ (-1 - alphaExp ε / 2))
    (fun z => by
      by_cases hz : torusProj N z = x
      · simpa only [hz, ite_true] using (hint z).aestronglyMeasurable
      · simpa only [hz, ite_false, zero_mul] using aestronglyMeasurable_const)
    (fun z => (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => by
      have ht0 : 0 < t := hR2.trans ht
      have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := by positivity
      have hk := Kernels.heatKernel_nonneg ht0.le z
      rw [norm_mul, Real.norm_of_nonneg hp]
      refine mul_le_mul_of_nonneg_right ?_ hp
      split_ifs
      · exact (Real.norm_of_nonneg hk).le
      · rwa [norm_zero]))
    (hsum.mono fun t ht => ht.summable) (Integrable.congr hpow (hsum.mono fun t ht => ht.tsum_eq.symm))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht =>
      (Kernels.hasSum_torusHeatKernel N (hR2.trans ht).le x).mul_right _))
  refine (h.mul_left (subordConst ε)).congr_fun fun z => ?_
  by_cases hz : torusProj N z = x
  · simp only [hz, ite_true]
    rfl
  · simp only [hz, ite_false, zero_mul, integral_zero, mul_zero]

/-! ### The kernel of `A` -/

/-- Subordination on the torus: a finite sum of the formula for one number. -/
private theorem torusKineticKernel_eq (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (x : TorusSite N) :
    torusKineticKernel N ε x = subordConst ε *
      ∫ t in Ioi (0 : ℝ), (torusHeatKernel N 0 x - torusHeatKernel N t x) * t ^ (-1 - alphaExp ε / 2) := by
  set β := alphaExp ε / 2 with hβdef
  have hβ : 0 < β := by rw [hβdef, alphaExp]; linarith
  have hβ1 : β < 1 := by rw [hβdef, alphaExp]; linarith
  have hG : Real.Gamma (1 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hinner (t : ℝ) : (torusHeatKernel N 0 x - torusHeatKernel N t x) * t ^ (-1 - β) = (N : ℝ)⁻¹ ^ 3 *
      ∑ k : TorusSite N, (1 - Real.exp (-t * lapSymbol (torusMomentum k))) * t ^ (-1 - β) *
        Real.cos (momentumDot (torusMomentum k) (torusRep x)) := by
    rw [torusHeatKernel, torusHeatKernel, torusLaplaceKernel, torusLaplaceKernel, ← mul_sub, ← Finset.sum_sub_distrib, mul_assoc,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [neg_zero, zero_mul, Real.exp_zero]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_finsetSum _ fun k _ =>
    (Kernels.integrableOn_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg (torusMomentum k))).mul_const _]
  simp_rw [integral_mul_const, Kernels.integral_one_sub_exp hβ hβ1 (Fourier.lapSymbol_nonneg _), mul_assoc]
  rw [← Finset.mul_sum, torusKineticKernel, torusLaplaceKernel, subordConst, ← hβdef]
  field_simp

/-- `A` on the torus as a sum over the sites with a given projection. -/
theorem hasSum_torusKineticKernel (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (x : TorusSite N) :
    HasSum (fun z : Site => if torusProj N z = x then kineticKernel ε z else 0) (torusKineticKernel N ε x) := by
  have hsub := kineticSubordination ε hε hε1
  have hb0 : IntegrableOn (fun t : ℝ => 2 * ((1 - heatKernel t 0) * t ^ (-1 - alphaExp ε / 2))) (Ioi 0) := by
    have h := (hsub 0).1
    simp only [ite_true] at h
    exact h.const_mul 2
  have hsum : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      HasSum (fun z : Site => (heatKernel t z - (if z = 0 then 1 else 0) + if z = 0 then 2 * (1 - heatKernel t 0) else 0) *
        t ^ (-1 - alphaExp ε / 2)) (2 * ((1 - heatKernel t 0) * t ^ (-1 - alphaExp ε / 2))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) => by
      have h := (((Kernels.hasSum_heatKernel ht.le).sub (hasSum_ite_eq (0 : Site) (1 : ℝ))).add
        (hasSum_ite_eq (0 : Site) (2 * (1 - heatKernel t 0)))).mul_right (t ^ (-1 - alphaExp ε / 2))
      rwa [sub_self, zero_add, mul_assoc] at h)
  have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : Site) t => (if torusProj N z = x then (if z = 0 then 1 else 0) - heatKernel t z else 0) * t ^ (-1 - alphaExp ε / 2))
    (f := fun t => (torusHeatKernel N 0 x - torusHeatKernel N t x) * t ^ (-1 - alphaExp ε / 2))
    (fun z t => (heatKernel t z - (if z = 0 then 1 else 0) + if z = 0 then 2 * (1 - heatKernel t 0) else 0) *
      t ^ (-1 - alphaExp ε / 2))
    (fun z => by
      by_cases hz : torusProj N z = x
      · simpa only [hz, ite_true] using (hsub z).1.aestronglyMeasurable
      · simpa only [hz, ite_false, zero_mul] using aestronglyMeasurable_const)
    (fun z => (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) => by
      have hp : 0 ≤ t ^ (-1 - alphaExp ε / 2) := by positivity
      have hk := Kernels.heatKernel_nonneg ht.le z
      have hk1 := Kernels.heatKernel_le_one ht.le z
      rw [norm_mul, Real.norm_of_nonneg hp]
      refine mul_le_mul_of_nonneg_right ?_ hp
      by_cases h0 : z = 0
      · subst h0
        simp only [ite_true]
        split_ifs
        · rw [Real.norm_of_nonneg (by linarith)]
          linarith
        · rw [norm_zero]
          linarith
      · simp only [h0, ite_false]
        split_ifs
        · rw [zero_sub, norm_neg, Real.norm_of_nonneg hk]
          linarith
        · rw [norm_zero]
          linarith))
    (hsum.mono fun t ht => ht.summable) (Integrable.congr hb0 (hsum.mono fun t ht => ht.tsum_eq.symm))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t (ht : 0 < t) => by
      refine (((Kernels.hasSum_torusHeatKernel N le_rfl x).sub
        (Kernels.hasSum_torusHeatKernel N ht.le x)).mul_right _).congr_fun fun z => ?_
      rw [Kernels.heatKernel_zero]
      split_ifs <;> simp))
  rw [torusKineticKernel_eq N hε hε1]
  refine (h.mul_left (subordConst ε)).congr_fun fun z => ?_
  by_cases hz : torusProj N z = x
  · simp only [hz, ite_true]
    exact (hsub z).2
  · simp only [hz, ite_false, zero_mul, integral_zero, mul_zero]

/-- The row sums of `D_R` on the torus. -/
theorem sum_torusCutKernel (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) {R : ℝ} (hR : 0 < R) :
    ∑ x, torusCutKernel N ε R x = cutMass ε R :=
  (hasSum_of_fibres N (hasSum_torusCutKernel N hε hε1 hR)).unique (cutKernelMass ε hε hε1 R hR).2.1

end Periodisation

open Periodisation

/-- **Kernels on the torus as sums over the periodic images** (`Phi44Eps.TorusKernelPeriodisation.Stmt`, lines 758, 5453). -/
theorem torusKernelPeriodisation : Phi44Eps.TorusKernelPeriodisation.Stmt := fun N _ x =>
  ⟨fun _ ht => (hasSum_images_iff N x _ _).mpr (Kernels.hasSum_torusHeatKernel N ht x), fun _ hε hε1 =>
    ⟨(hasSum_images_iff N x _ _).mpr (hasSum_torusKineticKernel N hε hε1 x), fun _ hR =>
      ⟨(hasSum_images_iff N x _ _).mpr (hasSum_torusCutKernel N hε hε1 hR x), sum_torusCutKernel N hε hε1 hR⟩⟩⟩

end Phi44Eps.Proofs
