module

public import Phi44.Statements.S7b.TransportedFormVariation
public import Phi44.Proofs.S7b.Shift.Kernel
import Phi44.Proofs.S7b.Shift.LinkMoments
import Phi44.Proofs.S7b.Shift.ModeHessian
import Phi44.Proofs.S7b.Shift.Old
import Phi44.Proofs.S7b.Shift.Transfer
import Phi44.Proofs.S7b.Shift.TransferColumn
import Phi44.Proofs.S7b.Gibbs.Moments

/-! The old transported difference at the shifted conditional law
(paper lines 1622–1631). -/

public section

open MeasureTheory
open scoped ENNReal ContDiff Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The factor on the error term, independent of the variation coefficient
and the exterior growth bound in Proposition 7.14. -/
@[expose] noncomputable def shiftErrorConst (b : ℕ) (a s C V D Cinv : ℝ) : ℝ :=
  let α := a / (b : ℝ)
  let r := α / 8
  let ρ := α / 2
  let M := max ((2 * Real.exp (C * 2 ^ 2)) ^ ((2 : ℝ)⁻¹))
    ((2 * Real.exp (C * 4 ^ 2)) ^ ((4 : ℝ)⁻¹)) * Real.exp (C + 4 * a)
  (Cinv * V * coerciveExpMass ρ ^ 2 * coerciveExpMass (s - α)) *
    (Cinv * (Real.exp (α * b) * b) + V) *
    (M ^ 2 * (Real.exp (4 * a) * coerciveExpMass (a / 2))) * 2 *
    (coerciveExpMass r ^ 4 * ((b : ℝ) ^ 2 * √D * Real.exp (r * (b : ℝ) / 3) ^ 3))

private theorem shift_link_kernel_mono {N : ℕ} {a s : ℝ} (h : a ≤ s) (x y : TorusSite N) :
    shiftKernel s x y ≤ shiftKernel a x y :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (coercive_dist_nonneg _ _))

/-- The lower-rate envelope extends the deterministic contraction to the
entire old difference, using one factor of the fine size in the error. -/
theorem shift_old_at_mode (hb : Odd b) (hclassical : HSInverse.OfClassical.Stmt)
    {H : TorusField (b * n) → ℝ} (hH : ContDiff ℝ ∞ H)
    {p : TorusField n} {q : TorusField (b * n)} (hq : IsMode b H p q)
    (z' : TorusField n)
    {a s t ε C V D Cinv L B β c : ℝ} (ha : 0 < a) (hs : a / (b : ℝ) < s)
    (ht : a / (b : ℝ) / 4 ≤ t) (ht' : t ≤ a / 48)
    (hc : 0 < c) (hε : 0 ≤ ε) (hV : 0 ≤ V) (hD : 0 ≤ D) (hI : 0 ≤ Cinv)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hsmall : β * (Real.exp (4 * a) * coerciveExpMass (a / 2)) ≤ 1 / 4)
    (hthird : ∀ φ xs, |derivEntry 3 H φ xs| ≤ ε * env s 1 xs)
    (w : TorusField (b * n)) (hw : ∀ x, 0 ≤ w x) (wbar : TorusField n)
    (hblock : ∀ y, ∑ x ∈ Finset.univ.filter (inBlock b y), w x ≤ D * wbar y)
    (J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (hJ : IsTransfer b (shiftedEnergy H q 1 1) z' J)
    (v : Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (hv_eq : v = columnMatrix b (hessian H 0) (hessian H q - hessian H 0))
    (hv_unit : IsUnit (hessian H 0 + (blockAvg b n)ᵀ * blockAvg b n +
      (hessian H q - hessian H 0)).det)
    (hv : ∀ x y, |v x y| ≤ V * shiftKernel (a / b) x (scaleSite b y))
    (F : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ)
    (W : TorusField (b * n) → ℝ)
    (hW_eq : W = conditionalPotential b (shiftedEnergy H q 1 1) z')
    (μ : Measure (TorusField (b * n))) (hμ_eq : μ = gibbsLaw W)
    (zbar : TorusField (b * n))
    (hW : HasPolyHigherDerivs W) (hess : HessianGE c W)
    (hF : ∀ x x', AEStronglyMeasurable (fun φ => F φ x x') μ)
    (hdom : ∀ φ x x', |F φ x x'| ≤ B * envGrowth t (fun u => √(w u)) ![x, x'] φ)
    (hmean : ∀ x, |zbar x| ≤ C + β * ∑ y, shiftKernel (a / b) x (scaleSite b y) * |z' y|)
    (hmgf : ∀ (x : TorusSite (b * n)) (u : ℝ),
      Integrable (fun z => Real.exp (u * (z x - zbar x))) μ ∧
        (∫ z, Real.exp (u * (z x - zbar x)) ∂μ) ≤ Real.exp (C * u ^ 2))
    (hinv : ∀ F₁ U : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun z => F₁ z I) 2 μ) →
      (∀ I, MemLp (fun z => F₁ z I) 4 μ) →
      IsHSInverse W F₁ U → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun z => U z I) 4 μ ≤ ENNReal.ofReal Cinv *
          ∑ I' : Fin 1 → TorusSite (b * n), ENNReal.ofReal
            (Real.exp (-(a / (b : ℝ)) * ∑ j, torusDist (I j) (I' j))) *
            eLpNorm (fun z => F₁ z I') 4 μ)
    (hcontract : ∀ f : (Fin 2 → TorusSite (b * n)) → ℝ,
      (∀ xs, |f xs| ≤ envGrowth t (fun u => √(w u)) xs zbar) → ∀ y : Fin 2 → TorusSite n,
        |contract (fun _ => v) f y| ≤ L * envGrowth (4 * t) (fun u => √(wbar u)) y z')
    (y z : TorusSite n) :
    |∫ φ, ((J φ)ᵀ * F φ * J φ) y z ∂μ| ≤
      B * ((2 * Real.exp C) * L + ε * shiftErrorConst b a s C V D Cinv) *
        envGrowth t (fun u => √(wbar u)) ![y, z] z' := by
  subst μ
  subst W
  let W := conditionalPotential b (shiftedEnergy H q 1 1) z'
  let μ := gibbsLaw W
  let α := a / (b : ℝ)
  let r := α / 8
  let ρ := α / 2
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
  have hα : 0 < α := div_pos ha hb'
  have hr : 0 < r := by unfold r; positivity
  have hρ : 0 < ρ := half_pos hα
  have hr' : r + r = α / 4 := by unfold r; ring
  have hρ' : ρ + ρ = α := by unfold ρ; ring
  have hrρ : r + r ≤ ρ := by rw [hr']; unfold ρ; linarith only [hα]
  have hrα : r + r ≤ α := hrρ.trans (by unfold ρ; linarith only [hα])
  have ht'' : t ≤ (r * (b : ℝ) / 3) / 2 := by
    convert ht' using 1
    unfold r α
    field_simp
    ring
  have hw_eq : W = conditionalPotential b (shiftedEnergy H q 1 1) z' := rfl
  let := (hclassical (TorusSite (b * n)) W c hc hW hess).1.isProbabilityMeasure
  obtain ⟨hU₀, hMean, hExp, hSite, hProduct⟩ := shift_link_moments ha hβ hsmall zbar z' hmean hmgf
  let M := max ((2 * Real.exp (C * 2 ^ 2)) ^ ((2 : ℝ)⁻¹))
    ((2 * Real.exp (C * 4 ^ 2)) ^ ((4 : ℝ)⁻¹)) * Real.exp (C + 4 * a)
  let U := fun x => M * ∑ y, shiftKernel α x (scaleSite b y) * Real.exp (|z' y| / 4)
  let K := M ^ 2 * (Real.exp (4 * a) * coerciveExpMass (a / 2))
  have hK : 0 ≤ K := by
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_nonneg _) (coerciveExpMass_pos (half_pos ha)).le)
  let Cj := Cinv * (Real.exp (α * b) * b)
  let A := Cinv * ε * V * coerciveExpMass ρ ^ 2 * coerciveExpMass (s - (ρ + ρ))
  have hA : 0 ≤ A := by
    have hh := coerciveExpMass_pos (sub_pos.mpr (show ρ + ρ < s by rwa [hρ']))
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hI hε) hV) (sq_nonneg _)) hh.le
  have hCj : 0 ≤ Cj := mul_nonneg hI (mul_nonneg (Real.exp_nonneg _) hb'.le)
  have hJ' (i j) := shift_transfer_column_lp hb hclassical hJ hc hW hess
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) hα.le hI hinv i j
  have hJnorm (i j) : lpNorm (fun φ => J φ i j) 4 μ ≤ Cj * shiftKernel (r + r) i (scaleSite b j) :=
    (hJ' i j).2.trans (mul_le_mul_of_nonneg_left (shift_link_kernel_mono hrα _ _) hCj)
  have hvnorm (i j) : |v i j| ≤ V * shiftKernel (r + r) i (scaleSite b j) :=
    (hv i j).trans (mul_le_mul_of_nonneg_left (shift_link_kernel_mono hrα _ _) hV)
  have hv0 (i j) : ∑ k, sitePartial i (sitePartial k W) 0 * v k j = (blockAvg b n)ᵀ i j := by
    rw [hw_eq, hv_eq]
    exact shift_mode_column (hH.of_le (by simp)) hq z' hv_unit i j
  have hv' (i j) : |v i j| ≤ V * shiftKernel (ρ + ρ) (scaleSite b j) i := by
    rw [hρ', shiftKernel, torusDist_comm]
    exact hv i j
  have hDmeas (i j) : AEStronglyMeasurable (fun z => sitePartial i (sitePartial j W) 0 -
      sitePartial i (sitePartial j W) z) μ := by
    have hW₂ : ContDiff ℝ 2 W := hW.contDiff.of_le (by simp)
    have he (z : TorusField (b * n)) : sitePartial i (sitePartial j W) z =
        iteratedFDeriv ℝ 2 W z ![Pi.single i 1, Pi.single j 1] := by
      rw [gibbs_secondPartial hW₂, iteratedFDeriv_two_apply]
      rfl
    simp_rw [he]
    have hh : Continuous (fun z => iteratedFDeriv ℝ 2 W z ![Pi.single i 1, Pi.single j 1]) :=
      hW₂.continuous_iteratedFDeriv'.eval continuous_const
    exact (continuous_const.sub hh).aestronglyMeasurable
  have hδ (i j) := shift_transfer_fluctuation_lp hclassical hJ hc hW hess hρ
    (show ρ + ρ < s by rwa [hρ']) hε hV hI i (scaleSite b j) (fun x => v x j) U j
    (fun x => hv0 x j) (fun x => hv' x j) (fun x => (hSite x).1) (fun x => (hSite x).2)
    hDmeas (hw_eq ▸ shift_mode_hessian_difference hH hq hthird z')
    (by simpa only [hρ'] using hinv)
  have hδnorm (i j) : lpNorm (fun φ => J φ i j - v i j) 4 μ ≤ A * ∑ k,
      shiftKernel (r + r) i k * shiftKernel (r + r) k (scaleSite b j) * U k := by
    apply (hδ i j).2.trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Finset.sum_le_sum
    intro k _
    have he : shiftKernel ρ (scaleSite b j) k = shiftKernel ρ k (scaleSite b j) := by
      unfold shiftKernel
      rw [torusDist_comm]
    rw [mul_comm (U k), he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (shift_link_kernel_mono hrρ _ _)
      (shift_link_kernel_mono hrρ k (scaleSite b j)) (Real.exp_nonneg _) (Real.exp_nonneg _)) (hU₀ k)
  have hUn (x u) : U x * U u ≤ K *
      ((∑ h, shiftKernel (r + r) x (scaleSite b h) * Real.exp |z' h|) +
       (∑ h, shiftKernel (r + r) u (scaleSite b h) * Real.exp |z' h|)) := by
    apply (hProduct x u).trans
    apply mul_le_mul_of_nonneg_left _ hK
    exact add_le_add (Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_right
      (shift_link_kernel_mono hrα _ _) (Real.exp_nonneg _)) (Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_right (shift_link_kernel_mono hrα _ _) (Real.exp_nonneg _))
  apply (shift_old_estimate hb hr (hr' ▸ ht) ht'' hD hCj hV (by positivity)
    hB hA hK hL w hw wbar hblock z' zbar J v F hF hdom U hU₀
    (fun i j => (hJ' i j).1) hJnorm hvnorm (fun i j => (hδ i j).1) hδnorm
    (fun x => (hExp x).1) (fun x => (hExp x).2) (fun x => (hMean x).2) hUn hcontract y z).trans_eq
  unfold shiftErrorConst A Cj K
  rw [hρ']
  ring

end Phi44.Proofs
