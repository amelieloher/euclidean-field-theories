module

public import Phi44Eps.Statements.S7.FlowStatements
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Differentiating in units of the length

In (e.flow.dot), paper lines 1791–1799, the weights and the locations of the
atoms both vary. The moment of degree one higher than the growth degree
controls the extra factor from differentiating the locations.
-/

namespace Phi44Eps.Proofs

open Set
open scoped BigOperators

private noncomputable def unitScaledFamily {m : ℕ} (r : ℝ) (x : Fin m → Site) :
    Fin m → Space := fun i => scaledSite r (x i)

private theorem hasDerivAt_unitScaledFamily {m : ℕ} {r : ℝ} (hr : r ≠ 0)
    (x : Fin m → Site) :
    HasDerivAt (fun t => unitScaledFamily t x) ((-r⁻¹) • unitScaledFamily r x) r := by
  let v : Fin m → Space := fun i => siteToSpace (x i)
  change HasDerivAt (fun t : ℝ => t⁻¹ • v) ((-r⁻¹) • (r⁻¹ • v)) r
  rw [smul_smul, neg_mul, ← pow_two, inv_pow]
  exact (hasDerivAt_inv hr).smul_const v

private theorem unitFamilyNorm_nonneg {m : ℕ} (x : Fin m → Site) : 0 ≤ familyNorm x :=
  Real.iSup_nonneg fun i => norm_nonneg (siteToSpace (x i))

private theorem unitScaledFamily_bounds {m : ℕ} {R₀ r : ℝ} (h₀ : 0 < R₀)
    (hr : R₀ < r) (x : Fin m → Site) :
    1 + ∑ i, ‖unitScaledFamily r x i‖ ≤
        (1 + (m : ℝ) * R₀⁻¹) * (1 + familyNorm x) ∧
      ‖unitScaledFamily r x‖ ≤ 1 + ∑ i, ‖unitScaledFamily r x i‖ := by
  have hn := unitFamilyNorm_nonneg x
  have hi (i : Fin m) : ‖unitScaledFamily r x i‖ ≤ R₀⁻¹ * familyNorm x := by
    have hs : siteNorm (x i) ≤ familyNorm x :=
      le_ciSup (Set.finite_range (fun j => siteNorm (x j))).bddAbove i
    change ‖r⁻¹ • siteToSpace (x i)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (h₀.trans hr).le)]
    exact mul_le_mul (inv_anti₀ h₀ hr.le) hs (norm_nonneg _) (inv_nonneg.mpr h₀.le)
  have hsum : ∑ i, ‖unitScaledFamily r x i‖ ≤ (m : ℝ) * (R₀⁻¹ * familyNorm x) := by
    calc
      _ ≤ ∑ _i : Fin m, R₀⁻¹ * familyNorm x := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · have hc : 0 ≤ (m : ℝ) * R₀⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr h₀.le)
    calc
      _ ≤ 1 + (m : ℝ) * (R₀⁻¹ * familyNorm x) := add_le_add_right hsum _
      _ ≤ _ := by
        rw [← mul_assoc, add_mul, one_mul, mul_add, mul_one]
        linarith only [hn, hc]
  · have hs : 0 ≤ ∑ i, ‖unitScaledFamily r x i‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg (add_nonneg zero_le_one hs)).2
    intro i
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (unitScaledFamily r x j))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

private theorem unitTest_bounds {m k : ℕ} {f : (Fin m → Space) → ℝ} {a B P : ℝ}
    (ha : 0 ≤ a)
    (hg : ∀ z, |f z| + ‖fderiv ℝ f z‖ ≤ a * (1 + ∑ i, ‖z i‖) ^ k)
    {z : Fin m → Space} (hz : 1 + ∑ i, ‖z i‖ ≤ B * P)
    (hn : ‖z‖ ≤ 1 + ∑ i, ‖z i‖) :
    |f z| ≤ (a * B ^ (k + 1)) * P ^ (k + 1) ∧
      |fderiv ℝ f z z| ≤ (a * B ^ (k + 1)) * P ^ (k + 1) := by
  let s : ℝ := 1 + ∑ i, ‖z i‖
  have hs : 1 ≤ s := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hpower : a * s ^ k * s ≤ (a * B ^ (k + 1)) * P ^ (k + 1) := by
    calc
      a * s ^ k * s = a * s ^ (k + 1) := by rw [pow_succ, mul_assoc]
      _ ≤ a * (B * P) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hs) hz _) ha
      _ = _ := by rw [mul_pow, mul_assoc]
  constructor
  · calc
      |f z| ≤ a * s ^ k := (le_add_of_nonneg_right (norm_nonneg _)).trans (hg z)
      _ ≤ a * s ^ k * s :=
        le_mul_of_one_le_right (mul_nonneg ha (pow_nonneg (zero_le_one.trans hs) _)) hs
      _ ≤ _ := hpower
  · rw [← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ f z z‖ ≤ ‖fderiv ℝ f z‖ * ‖z‖ := (fderiv ℝ f z).le_opNorm z
      _ ≤ a * s ^ k * s :=
        mul_le_mul ((le_add_of_nonneg_left (abs_nonneg _)).trans (hg z)) hn
          (norm_nonneg _) (mul_nonneg ha (pow_nonneg (zero_le_one.trans hs) _))
      _ ≤ _ := hpower

/-- The derivative of the weights at fixed lattice points, together with the
contribution of the moving atoms in (e.flow.dot), paper line 1798. -/
public theorem unitChange : Phi44Eps.UnitChange.Stmt := by
  intro m w w' R₀ R₁ h₀ hw hmoment f hf hgrowth R hR
  obtain ⟨a, k, hg⟩ := hgrowth
  obtain ⟨M, hM, hmoment⟩ := hmoment (k + 1)
  have ha : 0 ≤ a := by
    have h := hg 0
    simp only [Pi.zero_apply, norm_zero, Finset.sum_const_zero, add_zero, one_pow, mul_one] at h
    exact (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans h
  let B : ℝ := 1 + (m : ℝ) * R₀⁻¹
  let L : ℝ := a * B ^ (k + 1)
  let weightTerm (r : ℝ) (x : PinnedFamily Site m) :=
    w' r x.1 * f (unitScaledFamily r x.1)
  let motionTerm (r : ℝ) (x : PinnedFamily Site m) :=
    w r x.1 * fderiv ℝ f (unitScaledFamily r x.1) (unitScaledFamily r x.1)
  let summand (x : PinnedFamily Site m) (r : ℝ) := w r x.1 * f (unitScaledFamily r x.1)
  let summandDeriv (x : PinnedFamily Site m) (r : ℝ) := r⁻¹ * (weightTerm r x - motionTerm r x)
  have hB : 1 ≤ B :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr h₀.le))
  have hL : 0 ≤ L := mul_nonneg ha (pow_nonneg (zero_le_one.trans hB) _)
  have hbound (r : ℝ) (hr : r ∈ Ioo R₀ R₁) (x : PinnedFamily Site m)
      (q v : ℝ) (hq : |q| ≤ |w r x.1| + |w' r x.1|)
      (hv : |v| ≤ L * (1 + familyNorm x.1) ^ (k + 1)) :
      ‖q * v‖ ≤ L * M x := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |q| * (L * (1 + familyNorm x.1) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      _ = L * (|q| * (1 + familyNorm x.1) ^ (k + 1)) := by rw [mul_left_comm]
      _ ≤ L * M x := by
        apply mul_le_mul_of_nonneg_left _ hL
        have hp : 0 ≤ (1 + familyNorm x.1) ^ (k + 1) :=
          pow_nonneg (add_nonneg zero_le_one (unitFamilyNorm_nonneg x.1)) _
        exact (mul_le_mul_of_nonneg_right hq hp).trans (hmoment r hr x)
  have hterms (r : ℝ) (hr : r ∈ Ioo R₀ R₁) (x : PinnedFamily Site m) :
      ‖summand x r‖ ≤ L * M x ∧ ‖weightTerm r x‖ ≤ L * M x ∧ ‖motionTerm r x‖ ≤ L * M x := by
    obtain ⟨hz, hn⟩ := unitScaledFamily_bounds h₀ hr.1 x.1
    obtain ⟨hv, hv'⟩ := unitTest_bounds ha hg hz hn
    have hq : |w r x.1| ≤ |w r x.1| + |w' r x.1| :=
      le_add_of_nonneg_right (abs_nonneg _)
    have hq' : |w' r x.1| ≤ |w r x.1| + |w' r x.1| :=
      le_add_of_nonneg_left (abs_nonneg _)
    exact ⟨hbound r hr x _ _ hq hv, hbound r hr x _ _ hq' hv, hbound r hr x _ _ hq hv'⟩
  have hderiv (x : PinnedFamily Site m) (r : ℝ) (hr : r ∈ Ioo R₀ R₁) :
      HasDerivAt (summand x) (summandDeriv x r) r := by
    have hscale := hasDerivAt_unitScaledFamily (h₀.trans hr.1).ne' x.1
    let z := unitScaledFamily r x.1
    have htest := (hf.differentiable_one z).hasFDerivAt.comp_hasDerivAt r hscale
    rw [ContinuousLinearMap.map_smul, smul_eq_mul] at htest
    have hProduct : summandDeriv x r =
        (r⁻¹ * w' r x.1) * f z + w r x.1 * ((-r⁻¹) * fderiv ℝ f z z) := by
      dsimp only [summandDeriv, weightTerm, motionTerm, z]
      ring
    rw [hProduct]
    exact (hw r hr x).mul htest
  have hderivBound (x : PinnedFamily Site m) (r : ℝ) (hr : r ∈ Ioo R₀ R₁) :
      ‖summandDeriv x r‖ ≤ (R₀⁻¹ * (2 * L)) * M x := by
    obtain ⟨_, hWeight, hMotion⟩ := hterms r hr x
    have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr (h₀.trans hr.1).le
    change ‖r⁻¹ * (weightTerm r x - motionTerm r x)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs r⁻¹, abs_of_nonneg hi]
    calc
      _ ≤ r⁻¹ * (‖weightTerm r x‖ + ‖motionTerm r x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hi
      _ ≤ R₀⁻¹ * (L * M x + L * M x) :=
        mul_le_mul (inv_anti₀ h₀ hr.1.le) (add_le_add hWeight hMotion)
          (add_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr h₀.le)
      _ = _ := by ring
  have hsum : Summable (fun x => summand x R) :=
    (hM.mul_left L).of_norm_bounded fun x => (hterms R hR x).1
  have hWeight : Summable (weightTerm R) :=
    (hM.mul_left L).of_norm_bounded fun x => (hterms R hR x).2.1
  have hMotion : Summable (motionTerm R) :=
    (hM.mul_left L).of_norm_bounded fun x => (hterms R hR x).2.2
  have hseries := hasDerivAt_tsum_of_isPreconnected (hM.mul_left (R₀⁻¹ * (2 * L)))
    isOpen_Ioo (convex_Ioo R₀ R₁).isPreconnected hderiv hderivBound hR hsum hR
  change HasDerivAt (fun r => ∑' x, summand x r)
    (R⁻¹ * ((∑' x, weightTerm R x) - ∑' x, motionTerm R x)) R
  change HasDerivAt (fun r => ∑' x, summand x r) (∑' x, R⁻¹ * (weightTerm R x - motionTerm R x)) R at hseries
  rwa [(hWeight.sub hMotion).tsum_mul_left, hWeight.tsum_sub hMotion] at hseries

end Phi44Eps.Proofs
