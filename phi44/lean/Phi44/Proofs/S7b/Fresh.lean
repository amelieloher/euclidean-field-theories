module

public import Phi44.Statements.S7b.TransportedFormVariation
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.WeightRenewal
public import Phi44.Statements.Foundations.Fnd.Cumulants
import Phi44.Proofs.S7b.Fresh.Endpoint
import Phi44.Proofs.S7b.Fresh.Block
import Phi44.Proofs.S7b.Fresh.Increments
import Phi44.Proofs.S7b.Fresh.Growth
import Phi44.Proofs.S7b.Fresh.Mixture
import Phi44.Proofs.S7b.Fresh.TransferRegularity
import Phi44.Proofs.S7b.Fresh.ExpData
import Phi44.Proofs.S7b.Calc.Parameter
import Phi44.Proofs.S7b.Ord5.Taylor
import Phi44.Proofs.S7b.Shift.LinkPrep
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Proposition 7.14, fresh difference

Follow the two affine segments of paper lines 1597–1620. On each
segment the change of law is estimated with the initial observable
fixed. The change of transfer is estimated by subtracting the endpoint
transfer equations. At the end the block mean pushes the square-root
weight to the coarse torus.
-/

open Filter MeasureTheory Finset Set
open scoped ENNReal Matrix ContDiff Topology

namespace Phi44.Proofs

open Fresh

private theorem fresh_small_le {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ h => le_of_lt h

private theorem fresh_nat_ge (a : ℝ) : ∀ᶠ b : ℕ in atTop, a ≤ (b : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)

/-- The fresh difference in Steps 2 and 3 of Proposition 7.14,
paper lines 1588–1620. -/
public theorem transportedFormFreshDifference_of (h1 : Phi44.TransferBounds.Stmt)
    (h2 : Phi44.ConditionalLawBounds.Stmt) (h3 : Phi44.MixtureCoercivity.Stmt)
    (h4 : Phi44.ModeShift.Stmt) (h5 : Phi44.GibbsLaw.ExpMoments.Stmt)
    (h6 : Phi44.HSInverse.ExistsUnique.Stmt) (h7 : Phi44.HSInverse.OfClassical.Stmt)
    (h8 : Phi44.HelfferSjostrand.Covariance.Stmt) (h9 : Phi44.TransferMatrix.ExistsUnique.Stmt)
    (h10 : Phi44.TransferMatrix.SmoothInParameters.Stmt) (h11 : Phi44.TiltedMean.hasDerivWithinAt_family.Stmt)
    (_h12 : Phi44.BoundsAtEveryField.Stmt) (h13 : Phi44.WeightRenewal.Stmt) :
    Phi44.TransportedForm.FreshDifference.Stmt := by
  classical
  obtain ⟨c, hc, h3⟩ := h3
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  unfold TransportedForm.FreshDifference.Stmt
  filter_upwards [hpos, h1, h2, h3] with c₀ hc₀ h1 h2 h3
  filter_upwards [hpos, h1, h2, h3, h13] with ϱ hϱ h1 h2 h3 h13
  filter_upwards [h1, h2, h3, h13] with κ h1 h2 h3 h13
  filter_upwards [h1, h2, h3, h13] with δ h1 h2 h3 h13
  filter_upwards [eventually_ge_atTop 1, h1, h2, h3, h13] with Λ hΛ h1 h2 h3 h13
  obtain ⟨ζ, hζ, h1, h2, h3⟩ := (hpos.and (h1.and (h2.and h3))).exists
  have hρ' : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < ϱ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hϱ)
  filter_upwards [hpos, hρ', h1, h2, h3] with ϱ' hϱ' hϱ'ϱ h1 h2 h3
  obtain ⟨Cinv, hCinv, h1⟩ := h1
  obtain ⟨Ccond, hCcond, h2⟩ := h2
  obtain ⟨Cw, hCw, h13⟩ := h13 ϱ' ⟨hϱ', hϱ'ϱ⟩
  intro r hr r' hr' _ _ hr'c
  let q := min r (ϱ' / 16)
  have hq : 0 < q := lt_min hr.1 (by positivity)
  have hqr : q ≤ r := min_le_left _ _
  have hqρ : q ≤ ϱ' / 16 := min_le_right _ _
  let M₀ := Real.exp (2 * c₀) * coerciveExpMass c₀
  have hM₀ : 0 < M₀ := mul_pos (Real.exp_pos _) (coerciveExpMass_pos hc₀)
  let N₀ := max 1 M₀
  have hN₀ : 0 < N₀ := zero_lt_one.trans_le (le_max_left _ _)
  let E := 2 * Real.exp (200 * Ccond) * Real.exp 5 * (Real.exp (2 * c₀) + 1)
  have hE : 0 < E := by unfold E; positivity
  have hpow : ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ (-ζ) ≤ (1 / 20) / (Ccond * N₀) := by
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), x < (1 / 20) / (Ccond * N₀) := Iio_mem_nhds (by positivity)
    exact (((tendsto_rpow_neg_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually hh).mono
      (fun _ h => h.le)
  filter_upwards [eventually_ge_atTop 3, fresh_nat_ge (2 * c₀ / q + 1), hpow, h1, h2, h3, h13]
    with b hb hbq hpow h1 h2 h3 h13
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  let : NeZero b := ⟨by omega⟩
  let a := c₀ / (b : ℝ)
  let l := a / 24
  let coarseRate := c₀ / 24
  have ha : 0 < a := div_pos hc₀ hb'
  have hcoarseRate : 0 < coarseRate := by dsimp [coarseRate]; positivity
  have haq : 2 * a < q := by
    have hm := mul_le_mul_of_nonneg_right hbq hq.le
    have he : (2 * c₀ / q + 1) * q = 2 * c₀ + q := by rw [add_mul, div_mul_cancel₀ _ hq.ne', one_mul]
    rw [he] at hm
    have hh := (div_lt_iff₀ hb').mpr (show 2 * c₀ < q * (b : ℝ) by linarith only [hm, hq])
    simpa only [mul_div_assoc] using hh
  have harho : 2 * a ≤ ϱ' := haq.le.trans (hqρ.trans (by linarith))
  let Cmean := Ccond * (b : ℝ) ^ (-ζ)
  have hCmean : 0 ≤ Cmean := by unfold Cmean; positivity
  have hmean20 : Cmean * N₀ ≤ 1 / 20 := by
    have hh := (le_div_iff₀ (show 0 < Ccond * N₀ by positivity)).mp hpow
    unfold Cmean
    nlinarith only [hh]
  have hmean1 : 20 * Cmean ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_max_left 1 M₀) hCmean
    change Cmean * 1 ≤ Cmean * N₀ at h
    linarith only [h, hmean20]
  have hmeanM : Cmean * M₀ ≤ 1 / 20 :=
    (mul_le_mul_of_nonneg_left (le_max_right 1 M₀) hCmean).trans hmean20
  obtain ⟨θmax, hθmax, εmax, hεmax, h13⟩ := h13
  filter_upwards [hpos, fresh_small_le hθmax.1] with θ hθ hθle
  have hθI : θ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hθ, hθle.trans hθmax.2⟩
  filter_upwards [eventually_ge_atTop 1] with Λ' hΛ'
  filter_upwards with ς
  filter_upwards [hpos, fresh_small_le hεmax, h1, h2, h3] with ε₀ hε₀ hεmax' h1 h2 h3
  let K : AdmConstants := ⟨ϱ, ϱ', κ * δ, δ, Λ, Λ', ς, θ⟩
  let B := (Λ + Λ' + 1) * ordFiveLocalCost ϱ'
  let Jsize := oneLinkFirstConst b Cinv c₀
  let Dsize := Cinv * (b : ℝ) ^ 2 * Jsize * coerciveExpMass (a / 2) ^ 4
  let R := coerciveExpMass (q - l)
  have hR : 0 ≤ R := (coerciveExpMass_pos (show 0 < q - l by dsimp [l]; linarith)).le
  have hcost : 0 ≤ ordFiveLocalCost ϱ' := by unfold ordFiveLocalCost; positivity
  have hB : 0 ≤ B := mul_nonneg (by linarith) hcost
  have hJsize : 0 ≤ Jsize := by
    unfold Jsize oneLinkFirstConst
    have := (coerciveExpMass_pos (show 0 < 1 / (b : ℝ) by positivity)).le
    positivity
  have hDsize : 0 ≤ Dsize := by unfold Dsize; positivity
  let U := 1 + Jsize + Dsize + R + B * R
  have hU : 0 < U := by unfold U; positivity
  let S := Cinv * (b : ℝ) ^ 2 * U ^ 4 *
    (covarianceCost a q + 2 * responseCost a q * responseContractCost a q)
  have hS : 0 ≤ S := by
    have := covarianceCost_nonneg ha haq
    have := responseCost_nonneg ha haq
    have := responseContractCost_nonneg ha haq
    unfold S
    positivity
  let T := E ^ 2 * (2 * (Real.exp (4 * coarseRate) * coerciveExpMass (coarseRate / 2)))
  have hT : 0 ≤ T := by
    have := (coerciveExpMass_pos (half_pos hcoarseRate)).le
    unfold T
    positivity
  let D := Cw * (b : ℝ) ^ 4
  have hD : 0 ≤ D := by unfold D; positivity
  let L := (b : ℝ) ^ 2 * √D * Real.exp coarseRate ^ 3
  refine ⟨1 + 2 * S * T * L, by positivity, ?_⟩
  intro _ hbodd n _ hneven m ε H hε hH p φs w hmode hw hAt Cbar Q hCbar hQ hQ₀ hQ₁ z' J₀ J₁ hJ₀ hJ₁
  have hCbar₀ : 0 ≤ Cbar := zero_le_one.trans hCbar
  let c' := c * ((b : ℝ) ^ 2)⁻¹
  have hc' : 0 < c' := by unfold c'; positivity
  have hMix {V : TorusField (b * n) → ℝ} (hV : IsMixture K b m (b * n) ε₀ V) :
      HasBoundedHigherDerivs V ∧ ∀ z' : TorusField n, HessianGE c' (conditionalPotential b V z') := by
    have hh := h3 θ hθI Λ' ς hbodd n hneven m V hV
    exact ⟨hh.1, fun p => shift_mixture_hessianGE hc hc₀.le hζ.le hh.1 hh.2 p⟩
  have hDom : StepDomain b n H := by
    rw [stepDomain_iff_hasGibbsDensity]
    obtain ⟨hHbd, hHco⟩ := hMix (shift_mixture_self hε hH)
    intro z'
    have h := oneLink_cond_bounded hHbd z'
    exact (h5 (TorusSite (b * n)) _ c' hc' (h.contDiff.of_le (by decide)) (hHco z')).1
  have hPath := (h4 K b n m ε H hH hDom p φs hmode).2.2.1
  let V (s u : ℝ) := shiftedEnergy H φs s u
  have hV00 : V 0 0 = H := by funext φ; simp [V, shiftedEnergy]
  let M (x : TorusSite (b * n)) := E * coarseMoment (b := b) l z' x
  have hlaw (s u : ℝ) (hs : |s| ≤ u) (hu : u ≤ 1) : LawData (V s u) z' c' Cinv c₀ M := by
    have hm := shift_mixture_mono hε (hPath s u hs hu).1
    obtain ⟨hVb, hVc⟩ := hMix hm
    obtain ⟨hd, hp, hexp, _, hmom, hmean⟩ := h2 θ hθI Λ' ς hbodd n hneven m (V s u) hm z'
    have hInv := (h1 θ hθI Λ' ς hbodd n hneven m (V s u) hm z').2.2
    have hnorm (x : TorusSite (b * n)) :
        eLpNorm (fun φ => Real.exp (5 * |φ x|)) 2 (conditionalLaw b (V s u) z') ≤ ENNReal.ofReal (M x) := by
      let : IsProbabilityMeasure (conditionalLaw b (V s u) z') := hp
      have hh := growth_bound z' hc₀ hCmean hmean1 hmeanM hexp hmom (hmean (hPath s u hs hu).2) x
      refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 8)).trans
        (hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hE.le)))
      unfold coarseMoment
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
        (kernel_anti (show l ≤ a by dsimp [l]; linarith) _ _) (Real.exp_nonneg _)
    refine ⟨oneLink_cond_bounded hVb z', hVc z', hd, hexp, hnorm,
      classical_bound h7 hc' hVb (hVc z') hInv, ?_⟩
    intro F X hF hX I
    simpa only [Fin.sum_univ_one, kernel] using hInv 1 (Or.inl rfl) 2 (by norm_num) F X hF hF hX I
  have hlink (s u : ℝ) (hs : |s| ≤ u) (hu : u ≤ 1) {J} (hJ : IsTransfer b (V s u) z' J) :
      (∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y)) ∧
        ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
          U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y)) := by
    obtain ⟨hVb, hVc⟩ := hMix (shift_mixture_mono hε (hPath s u hs hu).1)
    have hthird := shifted_third_bound hH.1 φs hs hu
    obtain ⟨hJb, hJb'⟩ := transfer_bounds h9 h10 h5 hc' hCinv.le hc₀ harho hH.1.1.1.le hVb hVc hthird
      (hlaw s u hs hu).classicalInv hJ
    have hJU : Jsize ≤ U := by unfold U; linarith only [hDsize, hR, mul_nonneg hB hR]
    have hDU : Dsize ≤ U := by unfold U; linarith only [hJsize, hR, mul_nonneg hB hR]
    constructor
    · exact fun φ x y => (hJb φ x y).trans (mul_le_mul_of_nonneg_right hJU (kernel_nonneg _ _ _))
    · intro φ i x y
      have hD0 : Cinv * (b : ℝ) ^ 2 * (ε * Jsize) * coerciveExpMass (a / 2) ^ 4 ≤ Dsize := by
        unfold Dsize
        calc
          _ = ε * (Cinv * (b : ℝ) ^ 2 * Jsize * coerciveExpMass (a / 2) ^ 4) := by ring
          _ ≤ _ := mul_le_of_le_one_left (by positivity) hH.1.1.2
      exact (hJb' φ i x y).trans (mul_le_mul_of_nonneg_right
        (hD0.trans hDU)
        (mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _)))
  obtain ⟨ν, t, ht, hb0⟩ := hH.2
  have hHs := hH.1.2.1
  have hRenew := h13 θ ⟨hθ, hθle⟩ ε₀ ⟨hε₀, hεmax'⟩ hbodd n hneven m
    ν hb0.1 t ⟨hb0.2.1.1, ht⟩ (hessian H 0)
    (shift_hessian_symm hHs.1 0) (shift_hessian_convolution hHs)
    (fun x y => (hb0.2.2.1 x y).trans (mul_le_mul_of_nonneg_right hε
      (Finset.sum_nonneg fun i _ => mul_nonneg zero_le_one (Real.exp_nonneg _))))
    (hessian H φs - hessian H 0) w ((shift_hessian_symm hHs.1 φs).sub (shift_hessian_symm hHs.1 0)) hw hAt.1
  let wbar := capacityWeight b ϱ δ (hessian H φs - hessian H 0) w
  have hblock (x : TorusSite n) :
      ∑ i ∈ univ.filter (inBlock b x), w i ≤ D * wbar x := by
    have h := hRenew.2.2.2.2.2.1 x
    unfold D
    have hh := (inv_mul_le_iff₀ (show 0 < (b : ℝ) ^ 4 by positivity)).mp h
    exact hh.trans_eq (by unfold wbar; ring)
  have hD0 := hlaw 0 0 (by norm_num) (by norm_num)
  have hD1 := hlaw 1 1 (by norm_num) le_rfl
  have hRa : R ≤ U := by unfold U; linarith only [hJsize, hDsize, mul_nonneg hB hR]
  have hRb : B * R ≤ U := by unfold U; linarith only [hJsize, hDsize, hR]
  refine ⟨hV00 ▸ hD0.density, hD1.density, hRenew.2.2.1, ?_⟩
  exact mode_path_bound h6 h8 h9 h11 hH φs w hw hAt wbar z' hbodd hc' hCinv.le hc₀ haq hq hqr hqρ
    hϱ' hϱ'ϱ.le hΛ hΛ' hr'c hU.le hE.le hD hblock hRa hRb hCbar₀ Q hQ hQ₀ hQ₁ J₀ J₁ hJ₀ hJ₁ hlaw hlink

end Phi44.Proofs
