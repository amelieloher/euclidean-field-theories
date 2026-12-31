module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
public import Phi44.Defs.S8a.StepObjectsZ4
import Phi44.Proofs.S8a.Z4Kernels.PositiveMass
import Phi44.Proofs.S8a.Z4Kernels.PeriodizedProduct
import Phi44.Proofs.S7.RefZ4Kernels.Volume
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Resolvent differentiation on the lattice

The finite-volume resolvent identity passes to the lattice by periodising
the two conditioned covariance columns and the precision difference.
The exponential bounds dominate the difference quotients in the resulting
double sum, including as the mass tends to zero.
-/

open Filter Set
open scoped Topology Matrix

namespace Phi44.Proofs.Z4Kernels

open RefZ4Volume

private theorem gamma_symm {b : ℕ} [NeZero b] (m : ℕ) (ν t : ℝ) (x y : Site) :
    refGammaZ4 b m ν t x y = refGammaZ4 b m ν t y x := by
  classical
  unfold refGammaZ4
  congr 1
  apply MeasureTheory.setIntegral_congr_fun
  · exact (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact momentumBox).measurableSet
  intro q _
  dsimp only
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have h : gammaSymbol b m ν t q l k = gammaSymbol b m ν t q k l := by
    unfold gammaSymbol
    by_cases h : k = l
    · subst l
      rfl
    · simp only [h, Ne.symm h, ite_false]
      ring
  rw [h]
  congr 1
  rw [← Real.cos_neg]
  congr 1
  simp only [← Finset.sum_neg_distrib, neg_sub]

private theorem matrix_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ B, Matrix.mul_nonsing_inv B
    (Matrix.isUnit_iff_isUnit_det _ |>.mp hB.isUnit), Matrix.mul_one,
    Matrix.nonsing_inv_mul A (Matrix.isUnit_iff_isUnit_det _ |>.mp hA.isUnit), Matrix.one_mul]

private theorem gamma_posDef {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hC : (refCov b m (b * N) ν t).PosDef) :
    ((refCov b m (b * N) ν t)⁻¹ + (blockAvg b N)ᵀ * blockAvg b N).PosDef := by
  apply hC.inv.add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (blockAvg b N)

private theorem gamma_torus_symm {b N : ℕ} [NeZero b] [NeZero N] (m : ℕ) {ν t : ℝ}
    (hC : (refCov b m (b * N) ν t).PosDef) (x y : TorusSite (b * N)) :
    refGamma b m N ν t x y = refGamma b m N ν t y x := by
  have hh := (gamma_posDef m hC).inv.isHermitian
  have he := congrFun (congrFun hh.eq y) x
  simpa only [Matrix.conjTranspose_apply, star_trivial, refGamma] using he

private theorem even_side (b n : ℕ) : Even (b * side n) :=
  (refZ4_side_even n).mul_left b

private theorem gamma_resolvent_positive (h1 : ReferenceZ4.limit.Stmt)
    {b : ℕ} [NeZero b] (hb : 3 ≤ b) (ho : Odd b) (m : ℕ) {ν u t : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 2) (hu : u ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (hC : ∀ n : ℕ, (refCov b m (b * side n) ν u).PosDef ∧ (refCov b m (b * side n) ν t).PosDef)
    (x y : Site)
    (hf : Summable (fun z => refGammaZ4 b m ν u x z))
    (hg : Summable (fun z => refGammaZ4 b m ν t z y))
    (hk : Summable (fun z => refInvZ4 b m ν t z - refInvZ4 b m ν u z)) :
    refGammaZ4 b m ν u x y - refGammaZ4 b m ν t x y =
      ∑' z : Site × Site, refGammaZ4 b m ν u x z.1 *
        (refInvZ4 b m ν t (z.1 - z.2) - refInvZ4 b m ν u (z.1 - z.2)) * refGammaZ4 b m ν t z.2 y := by
  let L (n : ℕ) := b * side n
  let f (z : Site) := refGammaZ4 b m ν u x z
  let g (z : Site) := refGammaZ4 b m ν t z y
  let k (z : Site) := refInvZ4 b m ν t z - refInvZ4 b m ν u z
  have hL : Tendsto L atTop atTop := refZ4_tendsto_side b
  have hl := (gamma h1 hb ho m hν hu x y).sub (gamma h1 hb ho m hν ht x y)
  have hr := tendsto_periodized_sandwich f k g hf hk hg L hL
  apply tendsto_nhds_unique_of_eventuallyEq hl hr
  filter_upwards [refZ4_eventually_coord x hL, refZ4_eventually_coord y hL] with n hx hy
  let μ := side n
  let X := refZ4Reduce (L n) x
  let Y := refZ4Reduce (L n) y
  have hX : torusLift X = x := refZ4_torusLift_reduce x hx
  have hY : torusLift Y = y := refZ4_torusLift_reduce y hy
  have H (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) :=
    ((h1 b hb ho m ν hν).2.1 μ (refZ4_side_even n) v hv).2.2.1
  have HK (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) :=
    ((h1 b hb ho m ν hν).2.1 (L n) (even_side b n) v hv).2.1
  have hf' (a : TorusSite (L n)) :
      HasSum (fun v : Site => f (torusLift a + (L n : ℤ) • v)) (refGamma b m μ ν u X a) := by
    rw [gamma_torus_symm m (hC n).1 X a]
    simpa only [hX, ← gamma_symm m ν u x] using H u hu a X
  have hg' (a : TorusSite (L n)) :
      HasSum (fun v : Site => g (torusLift a + (L n : ℤ) • v)) (refGamma b m μ ν t a Y) := by
    simpa only [hY] using H t ht a Y
  have hk' (a d : TorusSite (L n)) :
      HasSum (fun v : Site => k (torusLift a - torusLift d + (L n : ℤ) • v))
        ((refCov b m (L n) ν t)⁻¹ a d - (refCov b m (L n) ν u)⁻¹ a d) :=
    (HK t ht a d).sub (HK u hu a d)
  let A (v : ℝ) := (refCov b m (L n) ν v)⁻¹ + (blockAvg b μ)ᵀ * blockAvg b μ
  have hm := matrix_resolvent (A u) (A t) (gamma_posDef m (hC n).1) (gamma_posDef m (hC n).2)
  have hsub : A t - A u = (refCov b m (L n) ν t)⁻¹ - (refCov b m (L n) ν u)⁻¹ := by
    unfold A
    abel
  rw [hsub] at hm
  have hrw := congrFun (congrFun hm X) Y
  change _ - _ = _
  rw [show refGamma b m μ ν u X Y - refGamma b m μ ν t X Y = _ from hrw]
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun d _ => by
    rw [(hf' d).tsum_eq, (hk' d a).tsum_eq, (hg' a).tsum_eq]
    rfl

private theorem lift_mass_derivative {f : ℝ → ℝ} {D t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivWithinAt f D (Icc 0 1) t) (hpos : 0 < t → DifferentiableAt ℝ f t) :
    HasDerivWithinAt f D (Ici 0) t := by
  by_cases hp : 0 < t
  · have H := hpos hp
    rw [← h.derivWithin (uniqueDiffOn_Icc_zero_one t ht),
      H.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact H.hasDerivAt.hasDerivWithinAt
  have ht0 : t = 0 := le_antisymm (le_of_not_gt hp) ht.1
  subst t
  exact h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)))

/-- The derivative of the conditioned covariance is the absolutely convergent
lattice resolvent product, with a bound depending only on the block width. -/
public theorem gammaDerivativeBound (h1 : ReferenceZ4.limit.Stmt)
    (h2 : ReferenceSymbols.Stmt) (h3 : GaussianReference.onZ4.Stmt)
    (b : ℕ) [NeZero b] (hb : 3 ≤ b) (ho : Odd b) :
    ∃ Cb > (0 : ℝ), ∀ m : ℕ, ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ x y : Site, ∃ D : ℝ, HasDerivWithinAt (fun u => refGammaZ4 b m ν u x y) D (Ici 0) t ∧
        |D| ≤ Cb ∧ HasSum (fun z : Site × Site =>
          -(refGammaZ4 b m ν t x z.1 * refInvDerivTZ4 b m ν t (z.1 - z.2) * refGammaZ4 b m ν t z.2 y)) D := by
  obtain ⟨_, _, _, _, hS⟩ := h2
  obtain ⟨c, hc, C, hC, hG⟩ := h3
  let a := c / (b : ℝ)
  let E (z : Site) := C * Real.exp (-a * siteNorm z)
  have he (z : Site) : 0 ≤ E z := by dsimp [E]; positivity
  have ha : 0 < a := div_pos hc (Nat.cast_pos.mpr (NeZero.pos b))
  have hsE (w : Site) : Summable (fun z => E (z - w)) :=
    (refZ4_exp_summable ha w).mul_left C
  let B := ∑' z, E z
  have hB : 0 ≤ B := tsum_nonneg he
  refine ⟨B * C * B + 1, by positivity, ?_⟩
  intro m ν hν t ht x y
  let P (v : ℝ) (z : Site) := refInvZ4 b m ν v z
  let Q (v : ℝ) (z : Site) := refInvDerivTZ4 b m ν v z
  let Γ (v : ℝ) (x y : Site) := refGammaZ4 b m ν v x y
  let M (z : Site × Site) := E (z.1 - x) * C * E (z.2 - y)
  let J (v : ℝ) (z : Site × Site) := -(Γ v x z.1 * Q v (z.1 - z.2) * Γ v z.2 y)
  have hm : Summable M :=
    ((hsE x).mul_right C).mul_of_nonneg (hsE y)
      (fun z => mul_nonneg (he _) hC.le) (fun _ => he _)
  have hm_sum : ∑' z, M z = B * C * B := by
    have hcE (w : Site) : ∑' z, E (z - w) = B := (Equiv.subRight w).tsum_eq E
    rw [Summable.tsum_prod hm]
    simp only [M, tsum_mul_left, hcE, tsum_mul_right]
  have hνpos : (0 : ℝ) < ν := lt_of_lt_of_le (by norm_num) hν.1
  have hp (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (z : Site) : ‖P v z‖ ≤ C * Real.exp (-c * siteNorm z) := by
    rw [Real.norm_eq_abs]
    exact (le_trans (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _))).trans
      ((hG b hb ho m ν hν v hv).2.2.2.2.1 z)
  have hq (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (z : Site) : ‖Q v z‖ ≤ C := by
    rw [Real.norm_eq_abs, show Q v z = refInvDerivTZ4 b m ν v z from rfl, refInvDerivTZ4]
    refine ((le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans
      ((hG b hb ho m ν hν v hv).2.2.2.2.1 z)).trans ?_
    exact mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (refZ4_siteNorm_nonneg z)))
  have hΓ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (z w : Site) : ‖Γ v z w‖ ≤ E (z - w) := by
    rw [Real.norm_eq_abs]
    have h := (hG b hb ho m ν hν v hv).2.2.2.2.2.2.1 z w
    simpa only [E, a, ← neg_div, div_mul_eq_mul_div] using h
  have hΓleft (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (z : Site) : ‖Γ v x z‖ ≤ E (z - x) := by
    rw [show Γ v x z = Γ v z x from gamma_symm (b := b) m ν v x z]
    exact hΓ v hv z x
  have hpd (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (z : Site) :
      HasDerivWithinAt (fun u => P u z) (Q v z) (Icc 0 1) v := by
    have h := ((hG b hb ho m ν hν v hv).2.2.2.2.2.2.2.2.2.1 z 0).2
    rw [sub_zero] at h
    change HasDerivWithinAt _ (refInvDerivTZ4 b m ν v z) _ _
    rw [refInvDerivTZ4, h.derivWithin (uniqueDiffOn_Ici (0 : ℝ) v hv.1)]
    exact h.mono Icc_subset_Ici_self
  have hΓc (z w : Site) : ContinuousOn (fun v => Γ v z w) (Icc (0 : ℝ) 1) := by
    intro v hv
    by_cases hz : 0 < v
    · exact (gammaDifferentiableAt ho m hνpos.le hz z w).continuousAt.continuousWithinAt
    have hv0 : v = 0 := le_antisymm (le_of_not_gt hz) hv.1
    subst v
    apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici]
    exact ((h1 b hb ho m ν hν).2.2 z w).2.2.1
  have hcur (u v : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
      Γ u x y - Γ v x y = ∑' z : Site × Site, Γ u x z.1 * (P v (z.1 - z.2) - P u (z.1 - z.2)) * Γ v z.2 y := by
    have hplus (v : ℝ) (hv : v ∈ Ioc (0 : ℝ) 1) :
        Γ u x y - Γ v x y = ∑' z : Site × Site, Γ u x z.1 *
          (P v (z.1 - z.2) - P u (z.1 - z.2)) * Γ v z.2 y := by
      have hsumP (w : ℝ) (hw : w ∈ Ioc (0 : ℝ) 1) : Summable (P w) := by
        refine ((refZ4_exp_summable hc 0).mul_left C).of_norm_bounded fun z => ?_
        simpa only [sub_zero] using hp w ⟨hw.1.le, hw.2⟩ z
      apply gamma_resolvent_positive h1 hb ho m hν hu hv _ x y _ _ ((hsumP v hv).sub (hsumP u hu))
      · intro n
        exact ⟨((hS b hb ho m ν hν).2.2.2.2 (b * side n) (even_side b n) u hu).1,
          ((hS b hb ho m ν hν).2.2.2.2 (b * side n) (even_side b n) v hv).1⟩
      · exact (hsE x).of_norm_bounded fun z => hΓleft u ⟨hu.1.le, hu.2⟩ z
      · exact (hsE y).of_norm_bounded fun z => hΓ v ⟨hv.1.le, hv.2⟩ z y
    by_cases hv' : 0 < v
    · exact hplus v ⟨hv', hv.2⟩
    have hv0 : v = 0 := le_antisymm (le_of_not_gt hv') hv.1
    subst v
    have hnear : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with w hw hw'
      exact ⟨hw, hw'.le⟩
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (hnear.mono fun _ hw => ⟨hw.1.le, hw.2⟩))
    apply tendsto_nhds_unique_of_eventuallyEq
      (((hΓc x y 0 ⟨le_rfl, zero_le_one⟩).mono_left hle).const_sub (Γ u x y)) _ (hnear.mono hplus)
    refine tendsto_tsum_of_dominated_convergence (hm.mul_right 2) (fun z => ?_) ?_
    · exact (((((hpd 0 ⟨le_rfl, zero_le_one⟩ (z.1 - z.2)).continuousWithinAt).mono_left hle).sub_const
        (P u (z.1 - z.2))).const_mul (Γ u x z.1)).mul ((hΓc z.2 y 0 ⟨le_rfl, zero_le_one⟩).mono_left hle)
    · filter_upwards [hnear] with w hw z
      have hb₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖P s (z.1 - z.2)‖ ≤ C :=
        (hp s hs _).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (refZ4_siteNorm_nonneg _))))
      have hs := (norm_sub_le (P w (z.1 - z.2)) (P u (z.1 - z.2))).trans
        (add_le_add (hb₀ w ⟨hw.1.le, hw.2⟩) (hb₀ u ⟨hu.1.le, hu.2⟩))
      have h₁ := hΓleft u ⟨hu.1.le, hu.2⟩ z.1
      have h₂ := hΓ w ⟨hw.1.le, hw.2⟩ z.2 y
      simp only [norm_mul]
      exact (mul_le_mul (mul_le_mul h₁ hs (norm_nonneg _) (he _)) h₂ (norm_nonneg _) (mul_nonneg (he _) (add_nonneg hC.le hC.le))).trans_eq (by
        unfold M
        ring)
  have hJ (z : Site × Site) : ‖J t z‖ ≤ M z := by
    simp only [J, norm_neg, norm_mul]
    exact mul_le_mul (mul_le_mul (hΓleft t ht z.1) (hq t ht _)
      (norm_nonneg _) (he _)) (hΓ t ht z.2 y) (norm_nonneg _) (mul_nonneg (he _) hC.le)
  have hsum := hm.of_norm_bounded hJ
  let D := ∑' z, J t z
  refine ⟨D, lift_mass_derivative ht ?_ (fun h => gammaDifferentiableAt ho m hνpos.le h x y), ?_, hsum.hasSum⟩
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    have hn : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1 \ {t}] t, u ∈ Ioc (0 : ℝ) 1 := by
      by_cases h : t = 0
      · subst t
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact ⟨lt_of_le_of_ne hu.1.1 (Ne.symm (fun e => hu.2 (mem_singleton_iff.mpr e))), hu.1.2⟩
      have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpos)] with u hu hu'
      exact ⟨hu', hu.1.2⟩
    have hle : 𝓝[Icc (0 : ℝ) 1 \ {t}] t ≤ 𝓝[Icc 0 1] t := nhdsWithin_mono _ sdiff_subset
    let W (u : ℝ) (z : Site × Site) :=
      -(Γ u x z.1 * slope (fun v => P v (z.1 - z.2)) t u * Γ t z.2 y)
    refine (tendsto_tsum_of_dominated_convergence (f := W) (g := J t) hm (fun z => ?_) ?_).congr' ?_
    · exact ((((hΓc x z.1 t ht).mono_left hle).mul
        (hasDerivWithinAt_iff_tendsto_slope.mp (hpd t ht (z.1 - z.2)))).mul_const _).neg
    · filter_upwards [self_mem_nhdsWithin] with u hu z
      have hut : u ≠ t := fun e => hu.2 (mem_singleton_iff.mpr e)
      have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun v hv => hpd v hv (z.1 - z.2)) (fun v hv => hq v hv (z.1 - z.2)) (convex_Icc 0 1) ht hu.1
      have hdiff : ‖slope (fun v => P v (z.1 - z.2)) t u‖ ≤ C := by
        rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
        exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hut))).mpr hh
      simp only [W, norm_neg, norm_mul]
      exact mul_le_mul (mul_le_mul (hΓleft u hu.1 z.1) hdiff
        (norm_nonneg _) (he _)) (hΓ t ht z.2 y) (norm_nonneg _) (mul_nonneg (he _) hC.le)
    · filter_upwards [hn] with u hu
      rw [slope_def_module, hcur u t hu ht, smul_eq_mul, ← tsum_mul_left]
      apply tsum_congr
      intro z
      simp only [W, slope_def_module, smul_eq_mul]
      ring
  · change ‖∑' z, J t z‖ ≤ B * C * B + 1
    calc
      _ ≤ ∑' z, ‖J t z‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ ∑' z, M z := hsum.norm.tsum_le_tsum hJ hm
      _ ≤ _ := by rw [hm_sum]; exact le_add_of_nonneg_right zero_le_one

end Phi44.Proofs.Z4Kernels
