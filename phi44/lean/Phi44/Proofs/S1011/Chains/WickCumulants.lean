module

public import Phi44.Statements.S1011.TwoChains
public import Phi44.Proofs.S1011.Chains.Monomial
public import Phi44.Proofs.S1011.Chains.WickEnvelope
import Phi44.Proofs.S1011.Chains.Wick
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S1011.Chains.Factors
import Phi44.Proofs.S1011.Chains.Envelope
import Phi44.Proofs.S7b.Ord5.Geometry
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Calc.Parameter

/-! The derivative of the conditional Wick covariance and the integrated
third cumulant (paper lines 3515–3523). -/

open Finset MeasureTheory ProbabilityTheory Real
open scoped Matrix ContDiff

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- A common envelope mass for the Wick cumulants, before multiplying by the
sizes of the perturbations. -/
@[expose] public noncomputable def chainsWickCumulantMass (c C B : ℝ) : ℝ :=
  let R := coerciveExpMass (c / 144 / 4)
  let M := max 1 R
  let C' := max 1 (C * R)
  exp (4 * c) * (chainsPartitionCount * (C' ^ 4 * (4 * M ^ 4) * M) * chainsWickCoeffMass B)

private theorem chains_observation_exp_growth (y : TorusSite n) :
    HasExpGrowth (fun φ => (blockAvg b n *ᵥ φ) y) := by
  let A := blockAvg b n
  let L : TorusField (b * n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp A.mulVecLin.toContinuousLinearMap
  refine ⟨L.continuous, ‖L‖, 1, fun φ => ?_⟩
  rw [one_mul, ← Real.norm_eq_abs]
  calc
    ‖L φ‖ ≤ ‖L‖ * ‖φ‖ := L.le_opNorm φ
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
      (norm_nonneg _)

/-- The Wick conditional covariance and third cumulant are bounded with a
constant uniform in the torus size and in the Wick sites. -/
public theorem chains_wick_conditional_bounds
    (h9 : JointCumulant.DerivCoarse.Stmt) (hlin : JointCumulant.multilinear.Stmt)
    (hLS : LeonovShiryaev.Stmt)
    {V : TorusField (b * n) → ℝ} {c r C B α : ℝ} (hb : Odd b) (hb₃ : 3 ≤ b)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hC : 0 < C) (hB : 0 ≤ B) (hα : 0 < α)
    (hV : HasBoundedHigherDerivs V) (hH : ∀ p : TorusField n, HessianGE α (conditionalPotential b V p))
    (hDom : ∀ p, HasGibbsDensity (conditionalPotential b V p))
    (hProb : ∀ p : TorusField n, IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ (p : TorusField n) (a : ℝ),
      Integrable (fun φ => exp (a * ‖φ‖)) (conditionalLaw b V p))
    (hEst : ∀ l k : ℕ, 1 ≤ l → l ≤ 6 → 1 ≤ k → k ≤ 5 →
      ∀ (n' : Fin l → ℕ) (e : (Σ j, Fin (n' j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * n) → (Fin (n' j) → TorusSite (b * n)) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * n)) (TorusSite n) ℝ),
      (∀ j, IsLocalFactor r 1 (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ exp (-c * torusDist x (scaleSite b y) / b)) →
      ∀ (p : TorusField n) (y : Fin k → TorusSite n),
      |jointCumulant (conditionalLaw b V p) (contractedFactor e A y F)| ≤
        C * (∏ j, s j) * envGrowth (cumulantRate c l k) 1 y p)
    (Cv : TorusSite (b * n) → TorusSite (b * n) → ℝ) (hCv : ∀ x y, |Cv x y| ≤ B)
    {d : ℕ} (hd : d ≤ 4) (xs : Fin d → TorusSite (b * n))
    (H₁ : TorusField (b * n) → ℝ) {a₁ : ℝ} (ha₁ : 0 ≤ a₁)
    (hH₁ : Differentiable ℝ H₁) (hH₁' : Differentiable ℝ (fderiv ℝ H₁))
    (hD₁ : DerivBound r 1 H₁ a₁) (hD₁' : DerivBound r 2 H₁ a₁) :
    let F := wickProduct Cv d xs
    (∀ p, HasGibbsDensity (conditionalPotential b V p) ∧ HasJointMoments (conditionalLaw b V p) ![F, H₁]) ∧
    (∃ f : TorusSite n → TorusSite n → ℝ,
      IsStarBound (fun p => covariance F H₁ (conditionalLaw b V p)) f ∧
        starSum f ≤ chainsWickCumulantMass c C B * a₁) ∧
    ∀ (H₂ : TorusField (b * n) → ℝ) (a₂ : ℝ), 0 ≤ a₂ →
      Differentiable ℝ H₂ → Differentiable ℝ (fderiv ℝ H₂) →
      DerivBound r 1 H₂ a₂ → DerivBound r 2 H₂ a₂ →
      (∀ p, HasGibbsDensity (conditionalPotential b V p) ∧ HasJointMoments (conditionalLaw b V p) ![F, H₁, H₂]) ∧
      ∀ (μ : Measure (TorusField n)) (CH : ℝ), 0 ≤ CH →
        (∀ x, (∫⁻ p, ENNReal.ofReal (exp (8 * |p x|)) ∂μ) ≤ ENNReal.ofReal CH) →
        ∫⁻ p, ENNReal.ofReal |jointCumulant (conditionalLaw b V p) ![F, H₁, H₂]| ∂μ ≤
          ENNReal.ofReal ((CH * chainsWickCumulantMass c C B) * a₁ * a₂) := by
  classical
  let F := wickProduct Cv d xs
  let R := coerciveExpMass (c / 144 / 4)
  let M := max 1 R
  let C' := max 1 (C * R)
  let L := chainsPartitionCount * (C' ^ 4 * (4 * M ^ 4) * M)
  have hM : 1 ≤ M := le_max_left _ _
  have hL : 0 ≤ L := by
    have hcount : 0 ≤ chainsPartitionCount := by unfold chainsPartitionCount; positivity
    have hM₀ : 0 ≤ M := zero_le_one.trans hM
    unfold L
    positivity
  obtain ⟨_, _, hW⟩ := chains_wick_star_bound B hB
  obtain ⟨fW, hfW, _⟩ := hW (TorusSite (b * n)) Cv hCv d hd xs
  have hF := chains_star_exp_growth hfW
  have hHE₁ := chains_star_exp_growth
    (chains_derivBound_star ha₁ (contDiff_one_iff_fderiv.mpr ⟨hH₁, hH₁'.continuous⟩) hD₁)
  have hFac₁ := chains_scalar_factor ha₁ hH₁ hH₁' hD₁ hD₁'
  let J : Fin 2 → TorusField (b * n) → ℝ := ![F, H₁]
  have hJ (i : Fin 2) : HasExpGrowth (J i) := by
    fin_cases i
    · exact hF
    · exact hHE₁
  have hCov (p : TorusField n) :
      covariance F H₁ (conditionalLaw b V p) = jointCumulant (conditionalLaw b V p) J := by
    have := hProb p
    have he := jointCumulant_fin_two (μ := conditionalLaw b V p) (F := J)
    rw [he, covariance_eq_sub (ordFive_memLp (hExp p) hF 2) (ordFive_memLp (hExp p) hHE₁ 2)]
    rfl
  have hCov' : (fun p => covariance F H₁ (conditionalLaw b V p)) =
      fun p => jointCumulant (conditionalLaw b V p) J := funext hCov
  have hGrad := h9 b n V α hα hV hH 2 (by decide) J hJ
  obtain ⟨g, hg, hmass, hgb⟩ := chains_wick_envelope hlin hL
    (show 0 ≤ exp (4 * c) * a₁ * 1 by positivity) hB hProb hExp Cv hCv hd xs
    H₁ (fun (y : TorusSite n) φ => (blockAvg b n *ᵥ φ) y) hHE₁
    chains_observation_exp_growth chains_coordinate_exp_growth
    (fun d' hd' xs' => chains_monomial_envelope hLS hb hc hC (zero_le_one.trans hM) hProb hExp hEst
      hd' xs' H₁ (fun y φ => (blockAvg b n *ᵥ φ) y) hHE₁ chains_observation_exp_growth
      ha₁ zero_le_one hFac₁ true (blockAvg b n)ᵀ id
      (fun _ x y => ordFive_block_bound hb₃ hc₁ x y)
      (fun _ y φ => by simp only [one_mul, id_eq, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm])
      (fun h => (h rfl).elim) ⟨fun h => (h rfl).elim, fun _ x =>
        (coercive_sum_exp (c / 144 / 4) (by positivity) x).trans (le_max_right _ _)⟩)
  let w (y u : TorusSite n) := (exp (4 * c) * a₁) * g y u
  refine ⟨fun p => ⟨hDom p, fun Q => calcExpGrowth_integrable (hExp p) (calcExpGrowth_prod J hJ Q)⟩,
    ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [hCov']
    exact hGrad.2.1.of_le (by simp)
  · exact fun y u => mul_nonneg (mul_nonneg (exp_nonneg _) ha₁) (hg y u)
  · intro y p
    rw [hCov']
    have hh := (hGrad.2.2 1 p (fun _ => y)).2
    rw [chains_derivEntry_one] at hh
    have he : Fin.append J (fun (_ : Fin 1) φ => (blockAvg b n *ᵥ φ) y) =
        ![F, H₁, fun φ => (blockAvg b n *ᵥ φ) y] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hh
    rw [hh]
    simpa only [w, one_mul, mul_one, Finset.mul_sum, mul_assoc] using hgb y p
  · unfold starSum
    simp only [w, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left hmass (mul_nonneg (exp_nonneg _) ha₁)).trans_eq ?_
    unfold chainsWickCumulantMass L M C' R
    ring
  · intro H₂ a₂ ha₂ hH₂ hH₂' hD₂ hD₂'
    have hHE₂ := chains_star_exp_growth
      (chains_derivBound_star ha₂ (contDiff_one_iff_fderiv.mpr ⟨hH₂, hH₂'.continuous⟩) hD₂)
    have hFac₂ := chains_scalar_factor ha₂ hH₂ hH₂' hD₂ hD₂'
    let J' : Fin 3 → TorusField (b * n) → ℝ := ![F, H₁, H₂]
    have hJ' (i : Fin 3) : HasExpGrowth (J' i) := by
      fin_cases i
      · exact hF
      · exact hHE₁
      · exact hHE₂
    refine ⟨fun p => ⟨hDom p, fun Q => calcExpGrowth_integrable (hExp p) (calcExpGrowth_prod J' hJ' Q)⟩, ?_⟩
    intro μ CH hCH hMμ
    obtain ⟨g₂, hg₂, hmass₂, hgb₂⟩ := chains_wick_envelope hlin hL
      (show 0 ≤ exp (4 * c) * a₁ * a₂ by positivity) hB hProb hExp Cv hCv hd xs
      H₁ (fun _ : Unit => H₂) hHE₁ (fun _ => hHE₂) chains_coordinate_exp_growth
      (fun d' hd' xs' => chains_monomial_envelope hLS hb hc hC (zero_le_one.trans hM) hProb hExp hEst
        hd' xs' H₁ (fun _ : Unit => H₂) hHE₁ (fun _ => hHE₂)
        ha₁ ha₂ hFac₁ false 0 (fun _ => 0)
        (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) (fun _ _ => hFac₂)
        ⟨fun _ => by simpa only [Fintype.card_unit, Nat.cast_one] using hM,
          fun h => Bool.noConfusion h⟩)
    rw [Fintype.sum_unique] at hmass₂
    obtain ⟨hi, hI⟩ := chains_integral_coarse_weight hCH hMμ (hg₂ ())
    let T := exp (4 * c) * a₁ * a₂
    have hT : 0 ≤ T := by dsimp [T]; positivity
    refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hgb₂ () p)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul T) (ae_of_all _ fun p =>
      mul_nonneg hT (sum_nonneg fun u _ => mul_nonneg (hg₂ () u) (exp_nonneg _)))]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left ((hI.trans (mul_le_mul_of_nonneg_left hmass₂ hCH))) hT).trans_eq ?_
    unfold chainsWickCumulantMass T L M C' R
    ring

end Phi44.Proofs
