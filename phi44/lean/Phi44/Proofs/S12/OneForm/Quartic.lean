module

public import Phi44.Defs.S7.FirstEnergy
public import Phi44.Defs.S7b.HelfferSjostrand
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

/-! Derivative estimates for the finite-torus energy of (e.gibbs), paper lines 76–79. -/

public section

open scoped ContDiff

namespace Phi44.Proofs.OneForm

variable {L : ℕ} [NeZero L]

private abbrev evalSite (i : TorusSite L) : TorusField L →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private abbrev bond (i : TorusSite L) (k : Fin 4) : TorusField L →L[ℝ] ℝ :=
  evalSite (i + unitSite k) - evalSite i

private noncomputable def linearDrift (mass : ℝ) (i : TorusSite L) :
    TorusField L →L[ℝ] ℝ :=
  (∑ x, ∑ k, bond x k (Pi.single i 1) • bond x k) + mass • evalSite i

theorem smoothGibbsEnergy (mass g : ℝ) : ContDiff ℝ ∞ (gibbsEnergy L mass g) := by
  unfold gibbsEnergy
  refine ContDiff.sum fun x _ => ?_
  have h₁ : ContDiff ℝ ∞ (fun z : TorusField L => ∑ k, torusGrad L z x k ^ 2) :=
    ContDiff.sum fun k _ => (bond x k).contDiff.pow 2
  exact ((contDiff_const.mul h₁).add (contDiff_const.mul ((evalSite x).contDiff.pow 2))).add
    (contDiff_const.mul ((evalSite x).contDiff.pow 4))

private theorem partialEnergy (mass g : ℝ) (i : TorusSite L) (z : TorusField L) :
    sitePartial i (gibbsEnergy L mass g) z = linearDrift mass i z + g * z i ^ 3 := by
  classical
  have hb (x : TorusSite L) (k : Fin 4) :=
    ((bond x k).hasFDerivAt (x := z)).pow 2
  have hd (x : TorusSite L) :=
    (((HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hb x k).const_mul (1 / 2 : ℝ)).add
      (((evalSite x).hasFDerivAt (x := z)).pow 2 |>.const_mul (mass / 2))).add
      (((evalSite x).hasFDerivAt (x := z)).pow 4 |>.const_mul (g / 4))
  have hf := (HasFDerivAt.fun_sum (u := Finset.univ) fun x _ => hd x).fderiv
  unfold sitePartial
  rw [show fderiv ℝ (gibbsEnergy L mass g) z = _ from hf]
  simp only [sum_apply, add_apply, smul_apply, smul_eq_mul, linearDrift,
    show ∀ (x : TorusSite L) (z : TorusField L), evalSite x z = z x from fun _ _ => rfl,
    Pi.single_apply, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]
  have hquad (x : TorusSite L) :
      1 / 2 * ∑ k : Fin 4, (2 * bond x k z) * bond x k (Pi.single i 1) =
        ∑ k : Fin 4, bond x k (Pi.single i 1) * bond x k z := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hquad, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

private theorem secondPartialEnergy (mass g : ℝ) (i j : TorusSite L) (z : TorusField L) :
    sitePartial j (sitePartial i (gibbsEnergy L mass g)) z =
      linearDrift mass i (Pi.single j 1) + if i = j then 3 * g * z i ^ 2 else 0 := by
  simp_rw [funext (partialEnergy mass g i)]
  have hd := ((linearDrift mass i).hasFDerivAt (x := z)).add
    (((evalSite i).hasFDerivAt (x := z)).pow 3 |>.const_mul g)
  unfold sitePartial
  rw [show fderiv ℝ (fun z => linearDrift mass i z + g * z i ^ 3) z = _ from hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply,
    Pi.single_apply, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul]
  split <;> ring

private theorem norm_coord_le (z : TorusField L) (i : TorusSite L) : |z i| ≤ ‖z‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm z i

private theorem exists_max_coord (z : TorusField L) : ∃ i : TorusSite L, |z i| = ‖z‖ := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : TorusSite L => |z i|)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (norm_coord_le z i) ?_⟩
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
    Real.norm_eq_abs _ ▸ hi j (Finset.mem_univ _)

private theorem quarticGradientGrowth (mass g : ℝ) (hg : 0 < g) :
    ∃ B ≥ 0, ∀ z : TorusField L, ‖z‖ ^ 6 ≤
      B * (1 + ∑ j, (sitePartial j (gibbsEnergy L mass g) z) ^ 2) := by
  classical
  let C := ∑ i : TorusSite L, ‖linearDrift mass i‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let R := 1 + 2 * C / g
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  refine ⟨R ^ 6 + (2 / g) ^ 2, by positivity, fun z => ?_⟩
  let q := ∑ i, sitePartial i (gibbsEnergy L mass g) z ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖z‖ ^ 6 ≤ (R ^ 6 + (2 / g) ^ 2) * (1 + q)
  by_cases hr : ‖z‖ ≤ R
  · have h₁ := pow_le_pow_left₀ (norm_nonneg z) hr 6
    nlinarith only [h₁, sq_nonneg (2 / g), mul_nonneg hq (show 0 ≤ R ^ 6 + (2 / g) ^ 2 by positivity)]
  · have hr' := le_of_lt (lt_of_not_ge hr)
    obtain ⟨i, hi⟩ := exists_max_coord z
    have hc : ‖linearDrift mass i‖ ≤ C :=
      Finset.single_le_sum (fun j : TorusSite L => fun _ => norm_nonneg (linearDrift mass j)) (Finset.mem_univ i)
    have hlin : |linearDrift mass i z| ≤ C * ‖z‖ := by
      rw [← Real.norm_eq_abs]
      exact ((linearDrift mass i).le_opNorm z).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    have hgrowth : g * ‖z‖ ^ 3 ≤ |sitePartial i (gibbsEnergy L mass g) z| + C * ‖z‖ := by
      calc
        _ = |g * z i ^ 3| := by rw [abs_mul, abs_of_pos hg, abs_pow, hi]
        _ ≤ _ := by
          rw [← show sitePartial i (gibbsEnergy L mass g) z - linearDrift mass i z = g * z i ^ 3 by
            rw [partialEnergy]; ring]
          exact (abs_sub _ _).trans (add_le_add_right hlin _)
    have hz : 1 ≤ ‖z‖ := hR.trans hr'
    have hcr : 2 * C / g ≤ ‖z‖ := (le_add_of_nonneg_left zero_le_one).trans hr'
    have hcr' : 2 * C ≤ ‖z‖ * g := (div_le_iff₀ hg).mp hcr
    have hsmall : 2 * C * ‖z‖ ≤ g * ‖z‖ ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hcr' (norm_nonneg z)
      have h₂ := mul_le_mul_of_nonneg_left hz (mul_nonneg hg.le (sq_nonneg ‖z‖))
      nlinarith only [h, h₂]
    have hfirst : ‖z‖ ^ 3 ≤ (2 / g) * |sitePartial i (gibbsEnergy L mass g) z| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hg]
      nlinarith only [hgrowth, hsmall]
    have hsecond := pow_le_pow_left₀ (show 0 ≤ ‖z‖ ^ 3 by positivity) hfirst 2
    have hq' : sitePartial i (gibbsEnergy L mass g) z ^ 2 ≤ q :=
      Finset.single_le_sum (fun j _ => sq_nonneg (sitePartial j (gibbsEnergy L mass g) z))
        (Finset.mem_univ i)
    rw [mul_pow, sq_abs] at hsecond
    nlinarith only [hsecond, mul_le_mul_of_nonneg_left hq' (sq_nonneg (2 / g)),
      mul_nonneg hq (show 0 ≤ R ^ 6 by positivity), show 0 ≤ R ^ 6 by positivity,
      sq_nonneg (2 / g)]

private theorem quadratic_le_sixth {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    r ^ 2 ≤ ε * r ^ 6 + (1 + ε⁻¹) ^ 2 := by
  by_cases h : r ≤ 1 + ε⁻¹
  · exact (pow_le_pow_left₀ hr h 2).trans (le_add_of_nonneg_left (by positivity))
  · have h₀ : 1 ≤ r := (le_add_of_nonneg_right (inv_nonneg.mpr hε.le)).trans
      (le_of_lt (lt_of_not_ge h))
    have h₁ : ε⁻¹ ≤ r :=
      (le_add_of_nonneg_left zero_le_one).trans (le_of_lt (lt_of_not_ge h))
    have h₂ : 1 ≤ ε * r := by
      have he := mul_le_mul_of_nonneg_left h₁ hε.le
      rwa [mul_inv_cancel₀ hε.ne'] at he
    have h₃ : r ^ 3 ≤ r ^ 6 := by
      simpa only [mul_one, ← pow_add] using
        mul_le_mul_of_nonneg_left (one_le_pow₀ h₀ (n := 3)) (show 0 ≤ r ^ 3 by positivity)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg r)
    have h₅ := mul_le_mul_of_nonneg_left h₃ hε.le
    nlinarith only [h₄, h₅, sq_nonneg (1 + ε⁻¹)]

/-- The sum of the absolute second partials is infinitesimally bounded by the squared drift. -/
theorem quarticSecondPartials (mass g ε : ℝ) (hg : 0 < g) (hε : 0 < ε) :
    ∃ C ≥ 0, ∀ z : TorusField L,
      (∑ i, ∑ j, |sitePartial j (sitePartial i (gibbsEnergy L mass g)) z|) ≤
        C + ε * ∑ j, (sitePartial j (gibbsEnergy L mass g) z) ^ 2 := by
  classical
  obtain ⟨B, hB, hgrad⟩ := quarticGradientGrowth (L := L) mass g hg
  let A := ∑ i : TorusSite L, ∑ j : TorusSite L, |linearDrift mass i (Pi.single j 1)|
  let K := ∑ _i : TorusSite L, ∑ _j : TorusSite L, 3 * g
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let δ := ε / (1 + K * B)
  have hδ : 0 < δ := by positivity
  have hcoef : K * δ * B ≤ ε := by
    change K * (ε / (1 + K * B)) * B ≤ ε
    have hr : 0 < 1 + K * B := by positivity
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr]
    nlinarith only [hε]
  refine ⟨A + K * (δ * B + (1 + δ⁻¹) ^ 2), by positivity, fun z => ?_⟩
  let q := ∑ j, sitePartial j (gibbsEnergy L mass g) z ^ 2
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : (∑ i, ∑ j, |sitePartial j (sitePartial i (gibbsEnergy L mass g)) z|) ≤
      A + K * ‖z‖ ^ 2 := by
    have he (i j : TorusSite L) :
        |sitePartial j (sitePartial i (gibbsEnergy L mass g)) z| ≤
          |linearDrift mass i (Pi.single j 1)| + 3 * g * ‖z‖ ^ 2 := by
      rw [secondPartialEnergy]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (by
          rw [← sq_abs (z i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_coord_le z i) 2) (by positivity)
      · rw [abs_zero]
        positivity
    calc
      _ ≤ ∑ i, ∑ j, (|linearDrift mass i (Pi.single j 1)| + 3 * g * ‖z‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp only [A, K, Finset.sum_add_distrib, Finset.sum_mul]
  have h₂ := mul_le_mul_of_nonneg_left (quadratic_le_sixth (norm_nonneg z) hδ) hK
  have h₃ := mul_le_mul_of_nonneg_left (hgrad z) (mul_nonneg hK hδ.le)
  change K * δ * ‖z‖ ^ 6 ≤ K * δ * (B * (1 + q)) at h₃
  have h₄ := mul_le_mul_of_nonneg_right hcoef hq
  change _ ≤ A + K * (δ * B + (1 + δ⁻¹) ^ 2) + ε * q
  nlinarith only [h₁, h₂, h₃, h₄]

end Phi44.Proofs.OneForm
