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
import Phi44.Proofs.S7b.Ord5.Absorption
import Phi44.Proofs.S7b.Ord5.Pointwise
import Phi44.Proofs.S7b.Ord5.Setup
import Phi44.Proofs.S7b.Ord5.Contraction
import Phi44.Proofs.S7b.Ord5.Taylor
import Phi44.Proofs.S7b.Mix.Calculus

/-!
# Fifth-order preservation of admissible energies

Proposition 7.13, Step 6, paper lines 1507–1516. The Gaussian term
contracts before the small-energy cutoff is chosen, and the cubic
errors are absorbed below that cutoff.
-/

open Filter MeasureTheory Finset
open scoped Matrix Topology

namespace Phi44.Proofs

private theorem nearPos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem nearLe {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ hv => hv.le

/-- Proposition 7.13, Step 6, conditional on the stated cumulant,
mixture, and column estimates. -/
public theorem admissibilityPreservedOrderFive_of (h1 : Phi44.ModeShift.Stmt)
    (h2 : Phi44.StepImage.Derivatives.Stmt) (h3 : Phi44.JointCumulant.DerivParameter.Stmt)
    (h4 : Phi44.JointCumulant.DerivCoarse.Stmt) (h5 : Phi44.JointCumulant.multilinear.Stmt)
    (h6 : Phi44.MixtureCoercivity.Stmt) (h7 : Phi44.GibbsLaw.ExpMoments.Stmt)
    (h8 : Phi44.GibbsLaw.quadratic.Stmt) (h9 : Phi44.GaussianCumulants.Stmt)
    (h10 : Phi44.LeonovShiryaev.Stmt) (h11 : Phi44.CoercivityWithMultiplier.Stmt)
    (h12 : Phi44.WeightRenewal.Stmt) (h13 : Phi44.CapacityNormalization.Stmt)
    (h14 : Phi44.ColumnContraction.Stmt) (h15 : Phi44.WeightedCumulantBounds.Stmt)
    (_h16 : Phi44.BoundsAtEveryField.Stmt) : Phi44.AdmissibilityPreserved.OrderFive.Stmt := by
  obtain ⟨c, hc, hMix⟩ := h6
  obtain ⟨_, _, Ccol, hCcol, hCol⟩ := h11
  obtain ⟨B, _, hDiag⟩ := ordFive_inverse_diagonal hc
  have hW := ordFive_weighted_ready h15
  obtain ⟨c₀, hc₀, hMix, hCol, hContract, hW⟩ :=
    (nearPos.and (hMix.and (hCol.and (h14.and hW)))).exists
  unfold AdmissibilityPreserved.OrderFive.Stmt
  filter_upwards [nearPos, hMix, hCol, hContract, hW, h12] with ϱ hϱ hMix hCol hContract hW hRenew
  filter_upwards [nearPos, hMix, hCol, hContract, hW, hRenew] with κ hκ hMix hCol hContract hW hRenew
  filter_upwards [nearPos, hMix, hCol, hContract, hW, hRenew] with δ hδ hMix hCol hContract hW hRenew
  filter_upwards [eventually_ge_atTop (0 : ℝ), hMix, hCol, hContract, hW, hRenew]
    with Λ hΛ hMix hCol hContract hW hRenew
  obtain ⟨ζ, hζ, hMix, hCol, hContract⟩ :=
    (nearPos.and (hMix.and (hCol.and hContract))).exists
  have hsmallRate : 0 < ϱ / 401 := div_pos hϱ (by norm_num)
  filter_upwards [nearPos, nearLe hsmallRate, hMix, hW] with r hr hs hMix hW
  have hrϱ : r < ϱ := hs.trans_lt (div_lt_self hϱ (by norm_num))
  have hrCol : 16 * (5 : ℝ) ^ 2 * r ≤ ϱ := by
    have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 401)).mp hs
    norm_num
    linarith only [hh, hr]
  obtain ⟨Ccontract, hCcontract, hContract⟩ :=
    hContract 5 (Or.inr (Or.inr rfl)) r hr hrCol (max 1 Ccol) (le_max_left _ _)
  obtain ⟨Crenew, _, hRenew⟩ := hRenew r ⟨hr, hrϱ⟩
  obtain ⟨εcut, hεcut, hW⟩ := hW
  let G := 2 * Real.exp (B / 2) * Ccontract
  have hAbs := ordFive_eventual_absorption hζ G
  filter_upwards [eventually_ge_atTop (3 : ℕ), hMix, hCol r ⟨hr, hrϱ⟩, hContract, hRenew, hW, hAbs]
    with b hb hMix hCol hContract hRenew hW hAbs
  obtain ⟨θmax, hθmax, εmax, hεmax, hRenew⟩ := hRenew
  obtain ⟨C, hC, hW⟩ := hW (max 1 Crenew) (le_max_left _ _)
  filter_upwards [nearPos, nearLe hθmax.1, hContract] with θ hθ hθmax' hContract
  have hθI : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ, hθmax'.trans hθmax.2⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ' hΛ'
  filter_upwards [nearPos, nearLe (show (0 : ℝ) < 1 by norm_num)] with ς hς hς'
  let M := ordFiveErrorCost C (ordFiveLocalCost r) Λ' Λ
  filter_upwards [nearPos, nearLe hεmax, nearLe (hεcut b), hMix, hCol, hContract, hAbs M]
    with ε₀ hε₀ hεmax' hcut hMix hCol hContract hAbs
  intro _ hbo n _ he m ε ε' H hε hrel _ hH p φ w hφ hw hAdm
  let K : AdmConstants := ⟨ϱ, r, κ * δ, δ, Λ, Λ', ς, θ⟩
  let S := hessian H 0
  let D := hessian H φ - S
  let wbar := capacityWeight b ϱ δ D w
  let J := columnMatrix b S D
  let Q := Ccontract * (b : ℝ) ^ (-2 * ζ)
  have hS : S.IsSymm := mix_hessian_isSymm hH.1.2.1.1 0
  have hSc : IsConvolution S := mix_hessian_isConvolution hH.1.2.1
  have hD : D.IsSymm := (mix_hessian_isSymm hH.1.2.1.1 φ).sub hS
  have hCurv : CurvatureBounds (κ * δ) δ Λ ϱ D w := hAdm.1
  obtain ⟨ν, t, ht, hBase⟩ := hH.2
  have htI : t ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2) := ⟨hBase.2.1.1, ht⟩
  have htOne : t ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨htI.1, hBase.2.1.2.trans (hθI.2.trans (by norm_num))⟩
  have hmat (x y : TorusSite (b * n)) :
      |S x y - (refCov b m (b * n) ν t)⁻¹ x y| ≤ ε₀ * env r 1 ![x, y] :=
    (hBase.2.2.1 x y).trans
      (mul_le_mul_of_nonneg_right hε (sum_nonneg fun _ _ => mul_nonneg zero_le_one (Real.exp_nonneg _)))
  obtain ⟨hcap, hwbar⟩ := ordFive_capacity_normalize h13 hb hbo he (mul_nonneg hκ.le hδ.le) hw hCurv
  have hRen := hRenew θ ⟨hθ, hθmax'⟩ ε₀ ⟨hε₀, hεmax'⟩ hbo n he m ν hBase.1 t htI
    S hS hSc hmat D w hD hw hCurv
  have hblock (y : TorusSite n) : ((b : ℝ) ^ 4)⁻¹ * ∑ x ∈ univ.filter (inBlock b y), w x ≤
      max 1 Crenew * wbar y :=
    (hRen.2.2.2.2.2.1 y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hwbar y).1)
  have hJ (x : TorusSite (b * n)) (y : TorusSite n) :
      (b : ℝ) ^ ζ * (Real.exp (c₀ * torusDist x (scaleSite b y) / b) * |J x y|) ≤ Ccol :=
    (hCol hbo n he m ν hBase.1 t htOne S hS hSc hmat D w hD hw hCurv).2 y |>.2.2 x
  have hMix' (V : TorusField (b * n) → ℝ) (hV : IsMixture K b m (b * n) ε₀ V) :
      HasBoundedHigherDerivs V ∧ ∀ x f : TorusField (b * n), c * coerciveEnergy b f ≤
        f ⬝ᵥ ((hessian V x + (blockAvg b n)ᵀ * blockAvg b n) *ᵥ f) := by
    obtain ⟨hsm, hform⟩ := hMix θ hθI Λ' ς hbo n he m V hV
    exact ⟨hsm, ordFive_unweighted_coercivity hc₀.le hζ.le hform⟩
  have hSmall : (2 * Real.exp (B / 2)) * Q + M * √ε ≤ 1 / 2 := by
    have h := hAbs ε ⟨hH.1.1.1, hε⟩
    simpa only [Q, G, mul_assoc] using h
  have hW' (V : TorusField (b * n) → ℝ) (hV : IsMixture K b m (b * n) ε₀ V) (hs : fderiv ℝ V 0 = 0)
      (z' : TorusField n) (ys : Fin 5 → TorusSite n) : OrdFiveScalarBound r C w wbar V z' ys :=
    fun l hl σ sz hσ hσsum F hF =>
      hW ε₀ ⟨hε₀, hcut⟩ θ hθI Λ' ς hbo n he m V hV hs w wbar hw hwbar hblock l hl σ sz hσ hσsum F hF z' ys
  have hCont (z' : TorusField n) (ys : Fin 5 → TorusSite n) (F : (Fin 5 → TorusSite (b * n)) → ℝ) :
      ((∀ xs, |F xs| ≤ envGrowth r (fun x => √(w x)) xs (J *ᵥ z')) →
        |contract (fun _ => J) F ys| ≤ Q * envGrowth r (fun x => √(wbar x)) ys z') ∧
      ((∀ xs, |F xs| ≤ envGrowth r w xs (J *ᵥ z')) →
        |contract (fun _ => J) F ys| ≤ Q * envGrowth r wbar ys z') := by
    obtain ⟨_, _, h⟩ := hContract hbo n he m ν hBase.1 t htI S hS hSc hmat D w hD hw hCurv
      z' (J *ᵥ z') (ordFive_mean_bound hCcol.le J hJ z')
    have hrate : r ≤ 4 * r := by linarith only [hr]
    have hQ : 0 ≤ Q := by
      unfold Q
      exact mul_nonneg hCcontract.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    exact ⟨fun hF => ((h F).2.1 rfl hF ys).trans
      (mul_le_mul_of_nonneg_left
        (ordFive_envGrowth_mono hrate (fun _ => Real.sqrt_nonneg _) ys (fun _ => le_rfl)) hQ),
      fun hF => ((h F).1 (by decide) hF ys).trans
        (mul_le_mul_of_nonneg_left
          (ordFive_envGrowth_mono hrate (fun x => (hwbar x).1) ys (fun _ => le_rfl)) hQ)⟩
  obtain ⟨hdom, hfinal⟩ := ordFive_pointwise h1 h2 h3 h4 h5 h7 h8 h9 h10 hH hBase hε hrel hr hrϱ.le
    hΛ hΛ' ⟨hς.le, hς'⟩ p φ w hφ hw hAdm hc hC.le hSmall wbar hwbar hMix' hW' (hDiag b n) hCont
  exact ⟨hdom, hcap, hfinal⟩

end Phi44.Proofs
