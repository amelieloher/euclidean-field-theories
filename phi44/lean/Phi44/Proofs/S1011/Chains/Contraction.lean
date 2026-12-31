module

public import Phi44.Defs.S1011.Chains
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S1011.Chains.Star
import Phi44.Proofs.S1011.Chains.Pair
import Phi44.Proofs.S7b.Shift.CoarseMoment
import Phi44.Proofs.S7b.Shift.Coercive
import Phi44.Proofs.S12.Metric.ConditionalMoments

/-! Conditional exponential moments and the one-step contraction in the star norm
(paper lines 3480–3494). -/

open Filter Finset MeasureTheory Real
open scoped ENNReal Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

@[expose] public noncomputable def chainsCoarseMass (c : ℝ) :=
  exp (4 * c) * coerciveExpMass (c / 2)

private theorem chains_coarse_mass_pos {c : ℝ} (hc : 0 < c) : 0 < chainsCoarseMass c :=
  mul_pos (exp_pos _) (coerciveExpMass_pos (half_pos hc))

private theorem chains_coarse_kernel_mass {c : ℝ} (hc : 0 < c) (x : TorusSite (b * n)) :
    ∑ y : TorusSite n, exp (-c * torusDist x (scaleSite b y) / b) ≤ chainsCoarseMass c := by
  unfold chainsCoarseMass
  convert (shift_coarse_mass hc x).2 using 1
  apply sum_congr rfl
  intro y _
  unfold shiftKernel
  congr 1
  ring

private theorem chains_sum_kernel_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → X → ℝ) (P : X → Y → ℝ) (Q : X → Y → ℝ) :
    (∑ y, ∑ u, ∑ x, ∑ z, f x z * (P x y * Q z u)) =
      ∑ x, ∑ z, f x z * ((∑ y, P x y) * (∑ u, Q z u)) := by
  calc
    _ = ∑ y, ∑ x, ∑ u, ∑ z, f x z * (P x y * Q z u) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ y, ∑ u, ∑ z, f x z * (P x y * Q z u) := sum_comm
    _ = ∑ x, ∑ y, ∑ z, ∑ u, f x z * (P x y * Q z u) :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ x, ∑ z, ∑ y, ∑ u, f x z * (P x y * Q z u) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp_rw [Finset.sum_mul, Finset.mul_sum]

/-- A coarse exponential envelope for the fine exponential in the second norm. -/
public theorem chains_conditional_exp_four {c ζ C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hsmall : (32 * C + 8) * (b : ℝ) ^ (-ζ) * chainsCoarseMass c ≤ 1)
    (μ : Measure (TorusField (b * n))) (p : TorusField n)
    (hMean : ∀ x : TorusSite (b * n), |∫ φ, φ x ∂μ| ≤
        1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c * torusDist x (scaleSite b y) / b) * |p y|)
    (hSub : ∀ (x : TorusSite (b * n)) (s : ℝ),
      Integrable (fun φ => exp (s * (φ x - ∫ ψ, ψ x ∂μ))) μ ∧
      ∫ φ, exp (s * (φ x - ∫ ψ, ψ x ∂μ)) ∂μ ≤ exp (C * s ^ 2))
    (z : TorusSite (b * n)) :
    MemLp (fun φ => exp (4 * |φ z|)) 2 μ ∧ lpNorm (fun φ => exp (4 * |φ z|)) 2 μ ≤
      √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c)) *
        ∑ u, exp (-(c / 2) * torusDist z (scaleSite b u) / b) * exp |p u / 4| := by
  have hh := metric_conditional_exp_abs_two (b := b) (N := n) (ζ := ζ)
    (C := C) (A := 32 * C + 8) (a := 4) hc (by norm_num)
    (by linarith only [hC]) (by linarith only [hC]) hsmall μ p hMean hSub z
  simpa only [Real.exp_add, show (2 : ℝ) * 4 = 8 by norm_num] using hh

/-- At sufficiently large block width, the gradient estimate contracts the star
weight by a factor of two. The two thresholds are fixed before the observable. -/
public theorem chains_contract_step
    (hGrad : ConditionalExpectation.Gradient.Stmt) (hJ : TransferMatrix.ExistsUnique.Stmt)
    {V : TorusField (b * n) → ℝ} {c ζ C D a : ℝ} (hc : 0 < c) (hC : 0 < C) (hD : 0 ≤ D) (ha : 0 < a)
    (hV : HasBoundedHigherDerivs V)
    (hH : ∀ p : TorusField n, HessianGE a (conditionalPotential b V p))
    (hMean : ∀ (p : TorusField n) (x : TorusSite (b * n)),
      |∫ φ, φ x ∂conditionalLaw b V p| ≤
        1 + C * (b : ℝ) ^ (-ζ) * ∑ y, exp (-c * torusDist x (scaleSite b y) / b) * |p y|)
    (hSub : ∀ (p : TorusField n) (x : TorusSite (b * n)) (s : ℝ),
      Integrable (fun φ => exp (s * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V p))) (conditionalLaw b V p) ∧
      ∫ φ, exp (s * (φ x - ∫ ψ, ψ x ∂conditionalLaw b V p)) ∂conditionalLaw b V p ≤ exp (C * s ^ 2))
    (hTransfer : ∀ (p : TorusField n) J, IsTransfer b V p J →
      ∀ (x : TorusSite (b * n)) (y : TorusSite n),
      eLpNorm (fun φ => J φ x y) 2 (conditionalLaw b V p) ≤
        ENNReal.ofReal (D * (b : ℝ) ^ (-ζ) * exp (-c * torusDist x (scaleSite b y) / b)))
    (hsmall : (32 * C + 8) * (b : ℝ) ^ (-ζ) * chainsCoarseMass c ≤ 1)
    (hhalf : (D * (b : ℝ) ^ (-ζ) * √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c))) *
       (chainsCoarseMass c * chainsCoarseMass (c / 2)) ≤ 1 / 2)
    {F : TorusField (b * n) → ℝ} {f : TorusSite (b * n) → TorusSite (b * n) → ℝ}
    (hf : IsStarBound F f) :
    StepDomain b n V ∧ (∀ p, Integrable F (conditionalLaw b V p)) ∧
      ∃ f' : TorusSite n → TorusSite n → ℝ, IsStarBound (condExp b V F) f' ∧
        starSum f' ≤ starSum f / 2 := by
  classical
  have hData (p : TorusField n) :=
    hJ (TorusSite (b * n)) (TorusSite n) (conditionalPotential b V p) a ha
      (shift_conditional_bounded hV p).hasPolyHigherDerivs (hH p) (blockAvg b n)ᵀ
  choose J hJs using fun p => (hData p).2.exists
  have hJT (p) : IsTransfer b V p (J p) := hJs p
  let L := D * (b : ℝ) ^ (-ζ)
  let K := √(2 * exp (C * 8 ^ 2 + (32 * C + 8) + 4 * c))
  let P (x : TorusSite (b * n)) (y : TorusSite n) := exp (-c * torusDist x (scaleSite b y) / b)
  let Q (z : TorusSite (b * n)) (u : TorusSite n) := exp (-(c / 2) * torusDist z (scaleSite b u) / b)
  let E (z : TorusSite (b * n)) (φ : TorusField (b * n)) := exp (4 * |φ z|)
  let g (y u : TorusSite n) := (L * K) * ∑ x, ∑ z, f x z * (P x y * Q z u)
  have hL : 0 ≤ L := mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hK : 0 ≤ K := sqrt_nonneg _
  have hP (x y) : 0 ≤ P x y := exp_nonneg _
  have hQ (z u) : 0 ≤ Q z u := exp_nonneg _
  have hE (p z) : MemLp (E z) 2 (conditionalLaw b V p) ∧
      lpNorm (E z) 2 (conditionalLaw b V p) ≤ K * ∑ u, Q z u * exp |p u / 4| := by
    exact chains_conditional_exp_four hc hC hsmall (conditionalLaw b V p) p (hMean p) (hSub p) z
  have hJn (p x y) : lpNorm (fun φ => J p φ x y) 2 (conditionalLaw b V p) ≤ L * P x y := by
    simpa only [L, P, toReal_eLpNorm, ENNReal.toReal_ofReal (mul_nonneg hL (hP x y))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTransfer p (J p) (hJT p) x y)
  obtain ⟨hDom, hI, hSmooth, hFormula⟩ :=
    hGrad b n V a ha hV hH J hJT F (chains_star_exp_gradient hf)
  refine ⟨(stepDomain_iff_hasGibbsDensity b V).2 hDom, hI,
    ⟨g, ⟨hSmooth, fun y u => mul_nonneg (mul_nonneg hL hK)
      (sum_nonneg fun x _ => sum_nonneg fun z _ => mul_nonneg (hf.2.1 x z) (mul_nonneg (hP x y) (hQ z u))),
      ?_⟩, ?_⟩⟩
  · intro y p
    change |sitePartial y (fun p => ∫ φ, F φ ∂conditionalLaw b V p) p| ≤ _
    rw [(hFormula p y).2]
    have hPair := chains_star_pair hf (fun x => (hJT p).memLp x y)
      (fun z => (hE p z).1) (hFormula p y).1
    refine hPair.trans ?_
    calc
      _ ≤ ∑ x, ∑ z, f x z * ((L * P x y) * (K * ∑ u, Q z u * exp |p u / 4|)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hf.2.1 x z)
        exact mul_le_mul (hJn p x y) (hE p z).2 lpNorm_nonneg (mul_nonneg hL (hP x y))
      _ = ∑ u, g y u * exp |p u / 4| := by
        dsimp only [g]
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring
      _ ≤ _ := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (by
          unfold g
          exact mul_nonneg (mul_nonneg hL hK) (sum_nonneg fun x _ => sum_nonneg fun z _ =>
            mul_nonneg (hf.2.1 x z) (mul_nonneg (hP x y) (hQ z u))))
        apply exp_le_exp.mpr
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        linarith only [abs_nonneg (p u)]
  · unfold starSum
    simp only [g, ← mul_sum]
    rw [chains_sum_kernel_product]
    calc
      _ ≤ (L * K) * ∑ x, ∑ z, f x z * (chainsCoarseMass c * chainsCoarseMass (c / 2)) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left ?_ (hf.2.1 x z)) (mul_nonneg hL hK)
        exact mul_le_mul (chains_coarse_kernel_mass hc x) (chains_coarse_kernel_mass (half_pos hc) z)
          (sum_nonneg fun u _ => hQ z u) (chains_coarse_mass_pos hc).le
      _ = ((L * K) * (chainsCoarseMass c * chainsCoarseMass (c / 2))) * ∑ x, ∑ z, f x z := by
        simp only [← sum_mul]
        ring
      _ ≤ (1 / 2) * ∑ x, ∑ z, f x z :=
        mul_le_mul_of_nonneg_right hhalf (sum_nonneg fun x _ => sum_nonneg fun z _ => hf.2.1 x z)
      _ = _ := by ring

end Phi44.Proofs
