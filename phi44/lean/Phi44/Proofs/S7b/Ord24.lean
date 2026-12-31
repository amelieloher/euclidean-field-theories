module

public import Phi44.Statements.S7b.AdmissibilityPreserved
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.Fnd.Gaussian
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7.WeightRenewal
public import Phi44.Statements.Foundations.S7.CapacityNormalization
public import Phi44.Statements.S7b.ColumnContraction
public import Phi44.Statements.S7b.WeightedCumulants
public import Phi44.Statements.S7.BoundsAtEveryField
import Phi44.Proofs.S7b.Ord24.WeightedReady
import Phi44.Proofs.S7b.Ord24.CubicBound
import Phi44.Proofs.S7b.Ord24.CurvatureEstimate
import Phi44.Proofs.S7b.Ord24.CurvatureError
import Phi44.Proofs.S7b.Ord24.QuarticOut
import Phi44.Proofs.S7b.Ord24.QuarticAbsorption
import Phi44.Proofs.S7b.Ord24.Coefficients
import Phi44.Proofs.S7b.Ord24.Smallness
import Phi44.Proofs.S7b.Ord24.ColumnEstimate
import Phi44.Proofs.S7b.Ord24.ZeroFieldEnvelope
import Phi44.Proofs.S7b.Ord5.Setup
import Phi44.Proofs.S7b.Mix.Calculus
import Mathlib.Tactic.Ring

/-!
# Admissibility is preserved in orders two through four

Proposition 7.13, paper lines 1409–1505 and 1518. The thresholds are
chosen in the order of lines 1536–1538.
-/

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs

open Ord24

private theorem nearPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

/-- Proposition 7.13, Steps 1–5 and the preliminary cubic estimate, conditional on the stated cumulant,
mixture, and column estimates. -/
public theorem admissibilityPreservedOrdersTwoToFour_of (h1 : Phi44.ModeShift.Stmt)
    (h2 : Phi44.StepImage.Derivatives.Stmt) (h3 : Phi44.JointCumulant.DerivParameter.Stmt)
    (h4 : Phi44.JointCumulant.DerivCoarse.Stmt) (h5 : Phi44.JointCumulant.multilinear.Stmt)
    (h6 : Phi44.MixtureCoercivity.Stmt) (h7 : Phi44.GibbsLaw.ExpMoments.Stmt)
    (h8 : Phi44.GibbsLaw.quadratic.Stmt) (h9 : Phi44.GaussianCumulants.Stmt)
    (h10 : Phi44.LeonovShiryaev.Stmt) (h11 : Phi44.CoercivityWithMultiplier.Stmt)
    (h12 : Phi44.WeightRenewal.Stmt) (h13 : Phi44.CapacityNormalization.Stmt)
    (h14 : Phi44.ColumnContraction.Stmt) (h15 : Phi44.WeightedCumulantBounds.Stmt)
    (_h16 : Phi44.BoundsAtEveryField.Stmt) : Phi44.AdmissibilityPreserved.OrdersTwoToFour.Stmt := by
  obtain ⟨c, hc, hMix⟩ := h6
  obtain ⟨_, _, Ccol, hCcol, hCol⟩ := h11
  obtain ⟨B, _, hDiag⟩ := ordFive_inverse_diagonal hc
  obtain ⟨c₀, hc₀, hMix, hCol, hContract, hW⟩ :=
    (nearPos.and (hMix.and (hCol.and (h14.and (weightedReady h15))))).exists
  unfold AdmissibilityPreserved.OrdersTwoToFour.Stmt
  filter_upwards [nearPos, hMix, hCol, hContract, hW, h12] with ϱ hϱ hMix hCol hContract hW hRenew
  filter_upwards [nearPos, hMix, hCol, hContract, hW, hRenew] with κ hκ hMix hCol hContract hW hRenew
  filter_upwards [nearPos, hMix, hCol, hContract, hW, hRenew] with δ hδ hMix hCol hContract hW hRenew
  filter_upwards [eventually_ge_atTop (1 : ℝ), hMix, hCol, hContract, hW, hRenew]
    with Λ hΛ hMix hCol hContract hW hRenew
  obtain ⟨ζ, hζ, hMix, hCol, hContract⟩ :=
    (nearPos.and (hMix.and (hCol.and hContract))).exists
  filter_upwards [nearPos, nearLe (div_pos hϱ (by norm_num : (0 : ℝ) < 401)), hMix, hW]
    with r hr hs hMix hW
  have hrϱ : r < ϱ := hs.trans_lt (div_lt_self hϱ (by norm_num))
  have hrCol : 16 * (4 : ℝ) ^ 2 * r ≤ ϱ := by
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 401)).mp hs
    norm_num
    linarith only [hh, hr]
  obtain ⟨Ccontract, hCcontract, hContract⟩ :=
    hContract 4 (Or.inr (Or.inl rfl)) r hr hrCol (max 1 Ccol) (le_max_left _ _)
  obtain ⟨Crenew, hCrenew, hRenew⟩ := hRenew r ⟨hr, hrϱ⟩
  obtain ⟨εcut, hεcut, hW⟩ := hW
  let M := Real.exp (4 * (2 * c₀ / 3)) * coerciveExpMass ((2 * c₀ / 3) / 2)
  have hM : 0 ≤ M :=
    (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (columnExpMass (b := 1) (n := 1)
      (by positivity : 0 < 2 * c₀ / 3) (0 : TorusSite (1 * 1)))
  let W₄ := convexExpMass (4 * r)
  have hbGain := largeBlockGains hζ (C := Ccontract * W₄) (D := Ccol ^ 2 * M ^ 3 * Crenew)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hMix, hCol r ⟨hr, hrϱ⟩,
    hContract, hRenew, hW, hbGain] with b hb hMix hCol hContract hRenew hW hbGain
  obtain ⟨θmax, hθmax, εmax, hεmax, hRenew⟩ := hRenew
  obtain ⟨C, hC, hW⟩ := hW (max 1 Crenew) (le_max_left _ _)
  let L := ordFiveLocalCost r
  let W₁ := convexExpMass r
  let M₀ := baseQuarticCost r Λ C
  let M₁ := C * L ^ 2 * W₄ / 2 + M₀ + 1
  let Q := (Ccontract * W₄) * (b : ℝ) ^ (-2 * ζ)
  let A := Ccol * (b : ℝ) ^ (-ζ)
  have hL : 0 ≤ L := by unfold L ordFiveLocalCost; positivity
  have hW₄ : 0 ≤ W₄ := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans
    (convex_sum_exp _ (by positivity : 0 < 4 * r) (0 : TorusSite 1))
  have hW₁ : 0 ≤ W₁ := (sum_nonneg fun _ _ => Real.exp_nonneg _).trans
    (convex_sum_exp _ hr (0 : TorusSite 1))
  have hM₀ : 0 ≤ M₀ := by
    unfold M₀ baseQuarticCost
    exact mul_nonneg (mul_nonneg (mul_nonneg hC.le (zero_le_one.trans hΛ)) (sq_nonneg _)) hW₄
  have hM₁ : 0 < M₁ := by unfold M₁; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hAcol : A ^ 2 * M ^ 3 * Crenew ≤ 1 / 4 := by
    have he : A ^ 2 * M ^ 3 * Crenew = (Ccol ^ 2 * M ^ 3 * Crenew) * ((b : ℝ) ^ (-ζ)) ^ 2 := by
      unfold A
      ring
    rw [he]
    exact hbGain.2
  let Cb := max 1 (C * L * W₄)
  refine ⟨Cb, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [nearPos, nearLe hθmax.1, hContract] with θ hθ hθmax' hContract
  have hθI : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ, hθmax'.trans hθmax.2⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * M₁))] with Λ' hΛ'₀
  have hΛ' : 1 ≤ Λ' := (le_max_left _ _).trans hΛ'₀
  have hMΛ : M₁ ≤ Λ' / 2 := by
    have H := (le_max_right (1 : ℝ) (2 * M₁)).trans hΛ'₀
    linarith only [H]
  let qς := 1 / (4 * (M₀ * W₁ ^ 3 + 1))
  have hqς : 0 < qς := by unfold qς; positivity
  filter_upwards [nearPos, nearLe (by norm_num : (0 : ℝ) < 1), nearLe hqς] with ς hς hς₁ hς₀
  let K : AdmConstants := ⟨ϱ, r, κ * δ, δ, Λ, Λ', ς, θ⟩
  have hςI : ς ∈ Set.Icc (0 : ℝ) 1 := ⟨hς.le, hς₁⟩
  have hQ0 : quarticCost K C B Q 0 = M₀ * ς ^ 2 := quarticCost_zero K C B Q
  have hsmallOne : quarticCost K C B Q 0 * W₁ ^ 3 < ς / 2 := by
    rw [hQ0]
    have hh := (le_div_iff₀ (show 0 < 4 * (M₀ * W₁ ^ 3 + 1) by positivity)).mp hς₀
    have hn : 0 ≤ ς * (M₀ * W₁ ^ 3) := by positivity
    have hmul : ς * (M₀ * W₁ ^ 3) ≤ 1 / 4 := by linarith only [hh, hς]
    calc
      _ = ς * (ς * (M₀ * W₁ ^ 3)) := by ring
      _ ≤ ς * (1 / 4) := mul_le_mul_of_nonneg_left hmul hς.le
      _ < _ := by linarith only [hς]
  have hsmallEntry : quarticCost K C B Q 0 < M₀ + 1 := by
    rw [hQ0]
    exact (mul_le_of_le_one_right hM₀ (pow_le_one₀ hς.le hς₁)).trans_lt (by linarith)
  let Mρ := 2 * (max 1 (convexExpMass ϱ)) ^ 2
  have hCurvCont : Continuous (fun ε => curvatureCost K C ε * Mρ) :=
    (curvatureCost_continuous K C).mul continuous_const
  have hγ : 0 < κ * δ := mul_pos hκ hδ
  have hcurvγ := belowCutoff hCurvCont.continuousAt
    (show curvatureCost K C 0 * Mρ < κ * δ by simpa only [curvatureCost_zero, zero_mul] using hγ)
  have hcurvδ := belowCutoff hCurvCont.continuousAt
    (show curvatureCost K C 0 * Mρ < δ / 2 by simp only [curvatureCost_zero, zero_mul]; positivity)
  have hcurvΛ := belowCutoff (curvatureCost_continuous K C).continuousAt
    (show curvatureCost K C 0 < Λ / 2 by rw [curvatureCost_zero]; positivity)
  have hquarticOne := belowCutoff ((quarticCost_continuous K C B Q).mul continuous_const).continuousAt hsmallOne
  have hquarticEntry := belowCutoff (quarticCost_continuous K C B Q).continuousAt hsmallEntry
  filter_upwards [nearPos, nearLe hεmax, nearLe (hεcut b), hMix, hCol, hContract,
    hcurvγ, hcurvδ, hcurvΛ, hquarticOne, hquarticEntry]
    with ε₀ hε₀ hεmax' hcut hMix hCol hContract hcurvγ hcurvδ hcurvΛ hquarticOne hquarticEntry
  intro _ hbo n _ he m ε ε' H hε hrel _ hH p φ w hφ hw hAdm
  let S := hessian H 0
  let D := hessian H φ - S
  let wbar := capacityWeight b ϱ δ D w
  let T := blockAvg b n
  let A₀ := S + Tᵀ * T
  let A₁ := S + Tᵀ * T + D
  let J := columnMatrix b S D
  let V := ordFiveDeformation H φ
  have hεI : ε ∈ Set.Icc 0 ε₀ := ⟨hH.1.1.1.le, hε⟩
  have hS : S.IsSymm := mix_hessian_isSymm hH.1.2.1.1 0
  have hSc : IsConvolution S := mix_hessian_isConvolution hH.1.2.1
  have hD : D.IsSymm := (mix_hessian_isSymm hH.1.2.1.1 φ).sub hS
  have hCurv : CurvatureBounds (κ * δ) δ Λ ϱ D w := hAdm.1
  obtain ⟨ν, t, ht, hBase⟩ := hH.2
  have htI : t ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2) := ⟨hBase.2.1.1, ht⟩
  have htOne : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨htI.1, hBase.2.1.2.trans (hθI.2.trans (by norm_num))⟩
  have hmat (x y : TorusSite (b * n)) :
      |S x y - (refCov b m (b * n) ν t)⁻¹ x y| ≤ ε₀ * env r 1 ![x, y] :=
    (hBase.2.2.1 x y).trans
      (mul_le_mul_of_nonneg_right hε (sum_nonneg fun _ _ => mul_nonneg zero_le_one (Real.exp_nonneg _)))
  obtain ⟨hcap, hwbar⟩ := ordFive_capacity_normalize h13 hb hbo he hγ.le hw hCurv
  have hRen := hRenew θ ⟨hθ, hθmax'⟩ ε₀ ⟨hε₀, hεmax'⟩ hbo n he m ν hBase.1 t htI
    S hS hSc hmat D w hD hw hCurv
  have hblock (y : TorusSite n) : ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤
      max 1 Crenew * wbar y :=
    (hRen.2.2.2.2.2.1 y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwbar y).1)
  have hJ (x : TorusSite (b * n)) (y : TorusSite n) :
      (b : ℝ) ^ ζ * (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * |J x y|) ≤ Ccol :=
    (hCol hbo n he m ν hBase.1 t htOne S hS hSc hmat D w hD hw hCurv).2 y |>.2.2 x
  have hMix' (U : TorusField (b * n) → ℝ) (hU : IsMixture K b m (b * n) ε₀ U) :
      HasBoundedHigherDerivs U ∧ ∀ x f : TorusField (b * n), c * coerciveEnergy b f ≤
        f ⬝ᵥ ((hessian U x + Tᵀ * T) *ᵥ f) := by
    obtain ⟨hsm, hform⟩ := hMix θ hθI Λ' ς hbo n he m U hU
    exact ⟨hsm, ordFive_unweighted_coercivity hc₀.le hζ.le hform⟩
  let c' := c * ((b : ℝ) ^ 2)⁻¹
  have hc' : 0 < c' := by
    have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    unfold c'
    positivity
  have hReg (U : TorusField (b * n) → ℝ) (hU : IsMixture K b m (b * n) ε₀ U) :
      HasBoundedHigherDerivs U ∧ ∀ p', HessianGE c' (conditionalPotential b U p') :=
    ⟨(hMix' U hU).1, fun p' => (ordFive_coercive_potential (hMix' U hU).1.contDiff hc.le (hMix' U hU).2 p').2⟩
  have hHco := hReg H (ordFive_mixture_base hε hH)
  have hdom := (h2 b n H c' hc' hHco.1 hHco.2).1
  have hshift := (h1 K b n m ε H hH hdom p φ hφ).2.2.1
  have I₀ : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have I₁ : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hS' (s u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : |s| ≤ u) :
      IsMixture K b m (b * n) ε₀ (shiftedEnergy H φ s u) :=
    ordFive_mixture_mono hε (hshift s u ha hu.2).1
  have hV (τ u s : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) (ha : |s| ≤ u) :
      IsMixture K b m (b * n) ε₀ (V τ u s) ∧ fderiv ℝ (V τ u s) 0 = 0 :=
    ordFive_deformation_mixture hε hH φ ht hu (hS' s u hu ha)
      ((hReg _ (hS' s u hu ha)).1.contDiff.differentiable (by simp) 0)
      (hshift s u ha hu.2).2
  have hVreg (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (s : ℝ) (ha : |s| ≤ u) := hReg (V τ u s) (hV τ u s ht hu ha).1
  have hVW (τ : ℝ) (ht : τ ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1)
      (s : ℝ) (ha : |s| ≤ u) := by
    have H := hV τ u s ht hu ha
    exact hW ε₀ ⟨hε₀, hcut⟩ θ hθI Λ' ς hbo n he m (V τ u s) H.1 H.2 w wbar hw hwbar hblock
  have hzero (u s : ℝ) : V 0 u s = ordFiveQuadratic H φ u := by funext z; simp [V, ordFiveDeformation]
  have hone (u s : ℝ) : V 1 u s = shiftedEnergy H φ s u := by funext z; simp [V, ordFiveDeformation]
  have hQuad (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :=
    ordFive_gaussian_setup h8 hH.1.2.1.1 φ hc u
      (hMix' _ (ordFive_mixture_quadratic hε hH φ hu)).2
  have hA₀ := hQuad 0 I₀
  have hA₁ := hQuad 1 I₁
  simp only [zero_smul, add_zero] at hA₀
  simp only [one_smul] at hA₁
  have hLaw₀ : conditionalLaw b (V 0 0 0) 0 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) A₀⁻¹).map WithLp.ofLp := by
    rw [hzero]
    simpa only [Matrix.mulVec_zero, WithLp.toLp_zero] using hA₀.2.2 0
  have hLaw₁ (p' : TorusField n) : conditionalLaw b (V 0 1 0) p' =
      (multivariateGaussian (WithLp.toLp 2 (J *ᵥ p')) A₁⁻¹).map WithLp.ofLp := by
    rw [hzero]
    exact hA₁.2.2 p'
  have hcy (y : TorusSite n) : ∑ x, ∑ x', w x * Real.exp (-r * torusDist x x') * J x' y ^ 2 ≤
      Crenew * env (2 * ϱ) wbar ![y] := by
    refine (sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_).trans (hRen.2.2.2.2.2.2 y)
    have hExp : 1 ≤ Real.exp (8 * ϱ * torusDist x' (scaleSite b y) / b) := Real.one_le_exp (by positivity [Real.sqrt_nonneg (∑ i : Fin 4, ((cdist (x' i) (scaleSite b y i) : ℕ) : ℝ) ^ 2)])
    calc
      _ ≤ (w x * Real.exp (-r * torusDist x x') * J x' y ^ 2) *
          Real.exp (8 * ϱ * torusDist x' (scaleSite b y) / b) :=
        le_mul_of_one_le_right (by positivity [(hw x).1]) hExp
      _ = _ := by ring
  have hDecay (x : TorusSite (b * n)) (y : TorusSite n) :
      |J x y| ≤ A * Real.exp (-c₀ * torusDist x (scaleSite b y) / b) := by
    let r := c₀ * torusDist x (scaleSite b y) / b
    have bp : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos b)
    have hd0 : |J x y| * ((b : ℝ) ^ ζ * Real.exp r) ≤ Ccol := by
      calc
        _ = (b : ℝ) ^ ζ * (Real.exp r * |J x y|) := by ring
        _ ≤ _ := hJ x y
    have hd := (le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos bp ζ) (Real.exp_pos r))).mpr hd0
    unfold A
    rw [show -c₀ * torusDist x (scaleSite b y) / b = -r by unfold r; ring, Real.exp_neg,
      Real.rpow_neg bp.le]
    simpa only [div_eq_mul_inv, mul_inv, mul_assoc] using hd
  have hCont (ys : Fin 4 → TorusSite n) (F : (Fin 4 → TorusSite (b * n)) → ℝ)
      (hF : ∀ xs, |F xs| ≤ env r w xs) :
      |contract (fun _ => J) F ys| ≤ Q * env (4 * r) wbar ys := by
    obtain ⟨_, _, h⟩ := hContract hbo n he m ν hBase.1 t htI S hS hSc hmat D w hD hw hCurv
      (0 : TorusField n) 0 (fun _ => by simp)
    have hF' (xs : Fin 4 → TorusSite (b * n)) :
        |F xs| ≤ envGrowth r w xs 0 := by
      refine (hF xs).trans ?_
      unfold env envGrowth
      refine sum_le_sum fun x _ => ?_
      apply le_mul_of_one_le_right (mul_nonneg (hw x).1 (Real.exp_nonneg _))
      have he : Real.exp (-r * torusDist x x + |(0 : TorusField (b * n)) x|) = 1 := by
        simp [torusDist, cdist]
      rw [← he]
      exact single_le_sum (f := fun u => Real.exp (-r * torusDist x u + |(0 : TorusField (b * n)) u|))
        (fun _ _ => Real.exp_nonneg _) (mem_univ x)
    refine ((h F).1 (by decide) hF' ys).trans ?_
    have hmass := zeroFieldEnvelope (show 0 < 4 * r by positivity) le_rfl (fun x => (hwbar x).1) ys
    exact (mul_le_mul_of_nonneg_left hmass (mul_nonneg hCcontract.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq
      (by unfold Q W₄; ring)
  have hLaw₁zero : conditionalLaw b (V 0 1 0) 0 =
      (multivariateGaussian (0 : EuclideanSpace ℝ (TorusSite (b * n))) A₁⁻¹).map WithLp.ofLp := by
    simpa only [Matrix.mulVec_zero, WithLp.toLp_zero] using hLaw₁ 0
  have hDiff2 := fun x y => curvatureEstimate h1 h2 h3 h5 h7 h9 hH hBase hr hrϱ.le
    (zero_le_one.trans hΛ) hΛ' p φ w hφ hw hAdm hc' hC.le wbar hwbar hVreg
    (fun τ ht u hu s ha ys => hVW τ ht u hu s ha 2 (by decide) (by decide) 0 ys)
    A₀⁻¹ A₁⁻¹ hA₀.1.inv.posSemidef hA₁.1.inv.posSemidef hLaw₀ hLaw₁zero
    x y
  let E := hessian (rgStep b n H) p - hessian (rgStep b n H) 0 - renewedCurvature b S D
  have hE (x y : TorusSite n) : |E x y| ≤ curvatureCost K C ε * env ϱ wbar ![x, y] :=
    hDiff2 x y
  have hE₀ : 0 ≤ curvatureCost K C ε := by
    unfold curvatureCost K
    have hmass : 0 ≤ convexExpMass ϱ :=
      (sum_nonneg fun _ _ => Real.exp_nonneg _).trans (convex_sum_exp _ hϱ (0 : TorusSite n))
    positivity [hεI.1, zero_le_one.trans hΛ, zero_le_one.trans hΛ']
  have hcurv := curvatureOfRenewal hϱ hE₀ (zero_le_one.trans hΛ) (fun x => (hwbar x).1)
    hRen.2.2.2.1 hRen.2.2.2.2.1 hE (hcurvγ ε hεI) (hcurvδ ε hεI) (hcurvΛ ε hεI)
  have hcurv' : CurvatureBounds (κ * δ) δ Λ ϱ
      (hessian (rgStep b n H) p - hessian (rgStep b n H) 0) wbar := by
    simpa only [E, add_sub_cancel] using hcurv
  have hCubic (ys : Fin 3 → TorusSite n) := cubicBound h1 h2 h3 hH p φ hφ hc' hC.le hr hHco.1 hHco.2
    (fun s hs => hone 1 s ▸ hVreg 1 I₁ 1 I₁ s (by rw [abs_of_nonneg hs.1]; exact hs.2))
    hAdm (fun s hs ys => hone 1 s ▸ hVW 1 I₁ 1 I₁ s (by rw [abs_of_nonneg hs.1]; exact hs.2) 3 (by decide) (by decide) 0 ys) ys
  have hCubic' (ys : Fin 3 → TorusSite n) :
      |derivEntry 3 (rgStep b n H) p ys| ≤ Cb * ε * env (4 * r) (fun x => √(wbar x)) ys :=
    (hCubic ys).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (C * L * W₄)) hεI.1)
      (sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)))
  have hQuartic := quarticOut h1 h2 h3 h4 h5 h7 h9 h10 hH hBase hr hrϱ.le
    (zero_le_one.trans hΛ) hΛ' hςI p φ w hφ hw hAdm hc' hC.le hQ wbar hwbar hVreg
    (fun τ ht u hu s ha ys => hVW τ ht u hu s ha 4 (by decide) (by decide) 0 ys)
    A₀⁻¹ A₁⁻¹ hA₀.1.inv.posSemidef hA₁.1.inv.posSemidef (hDiag b n _ hA₁.1 hA₁.2.1)
    J hLaw₀ hLaw₁ hc₀ hA hCrenew.le hDecay hcy hCont
  dsimp only at hQuartic
  have hScale := quarticCost_scale K C B Q ε
  dsimp only at hScale
  rw [hScale] at hQuartic
  refine ⟨hdom, hcap, hwbar, hcurv', hCubic', ?_, ?_⟩
  · intro ys
    have hs : K.Λ' * ε ^ 2 * Q + C * (ε * L) ^ 2 * W₄ / 2 + quarticCost K C B Q ε * ε ^ 2 ≤ Λ' * ε' ^ 2 := by
      have ha : Λ' * Q ≤ Λ' / 4 := by
        calc
          _ ≤ Λ' * (1 / 4) := mul_le_mul_of_nonneg_left hbGain.1 (zero_le_one.trans hΛ')
          _ = _ := by ring
      have hc : C * L ^ 2 * W₄ / 2 + quarticCost K C B Q ε ≤ Λ' / 2 := by
        have h := hquarticEntry ε hεI
        unfold M₁ at hMΛ
        linarith only [h, hMΛ]
      have h := quarticEntryAbsorption hεI.1 hrel (zero_le_one.trans hΛ') ha hc (by positivity : (0 : ℝ) ≤ Λ' / 20)
      dsimp only [K]
      refine (le_of_eq ?_).trans h
      ring
    have henv : env (4 * r) wbar ys ≤ env r wbar ys := by
      unfold env
      exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hr]) (sum_nonneg fun _ _ => Real.sqrt_nonneg _))) (hwbar x).1
    exact (hQuartic.1 ys).trans (mul_le_mul hs henv
      (sum_nonneg fun x _ => mul_nonneg (hwbar x).1 (Real.exp_nonneg _))
      (mul_nonneg (zero_le_one.trans hΛ') (sq_nonneg _)))
  · intro f
    have hs : K.ς * ε ^ 2 * (A ^ 2 * M ^ 3 * Crenew) +
        quarticCost K C B Q ε * ε ^ 2 * W₁ ^ 3 ≤ ς * ε' ^ 2 := by
      have ha : ς * (A ^ 2 * M ^ 3 * Crenew) ≤ ς / 4 := by
        calc
          _ ≤ ς * (1 / 4) := mul_le_mul_of_nonneg_left hAcol hς.le
          _ = _ := by ring
      have hb : quarticCost K C B Q ε * W₁ ^ 3 ≤ ς / 2 := hquarticOne ε hεI
      have h := quarticEntryAbsorption hεI.1 hrel hς.le ha hb (by positivity : (0 : ℝ) ≤ ς / 20)
      dsimp only [K]
      refine (le_of_eq ?_).trans h
      ring
    exact (hQuartic.2 f).trans (mul_le_mul_of_nonneg_right hs
      (sum_nonneg fun x _ => sum_nonneg fun y _ => by positivity [(hwbar x).1]))

end Phi44.Proofs
