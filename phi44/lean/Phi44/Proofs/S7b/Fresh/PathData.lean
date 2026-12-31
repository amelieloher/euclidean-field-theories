module

public import Phi44.Proofs.S7b.Fresh.Segment
public import Phi44.Proofs.S7b.Fresh.EnvelopeMoment
public import Phi44.Defs.S7b.LocalFactor
import Phi44.Proofs.S7b.Fresh.MomentData
import Phi44.Proofs.S7b.Ord5.Taylor
import Phi44.Proofs.S7b.Ord5.Convolution
import Phi44.Proofs.S7b.Fresh.ExpData
import Phi44.Proofs.S7b.Fresh.Observable
import Phi44.Proofs.S7b.Calc.Parameter

/-!
# Applying the segment bound to local Taylor data

The coefficient of each mode increment is one on its affine segment.
A common bound for the coordinate moments and the column sizes is
used for both paths.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Law data that are independent of the observable and the path speed. -/
public structure LawData (V : TorusField (b * n) → ℝ) (p : TorusField n)
    (c C c₀ : ℝ) (M : TorusSite (b * n) → ℝ) : Prop where
  bounded : HasBoundedHigherDerivs (conditionalPotential b V p)
  hessianGE : HessianGE c (conditionalPotential b V p)
  density : HasGibbsDensity (conditionalPotential b V p)
  expMoments : ∀ a : ℝ, Integrable (fun φ => Real.exp (a * ‖φ‖)) (conditionalLaw b V p)
  lpMoment : ∀ i, eLpNorm (fun φ => Real.exp (5 * |φ i|)) 2 (conditionalLaw b V p) ≤ ENNReal.ofReal (M i)
  classicalInv : OneLinkInv V p C c₀
  weakInv : ∀ F u : TorusField (b * n) → (Fin 1 → TorusSite (b * n)) → ℝ,
      (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V p)) →
      IsHSInverse (conditionalPotential b V p) F u → ∀ I : Fin 1 → TorusSite (b * n),
        eLpNorm (fun φ => u φ I) 2 (conditionalLaw b V p) ≤
          ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin 1 → TorusSite (b * n),
            ENNReal.ofReal (kernel (c₀ / b) (I 0) (I' 0)) * eLpNorm (fun φ => F φ I') 2 (conditionalLaw b V p)

/-- Weakening the rate and increasing the field weight and size
preserves the bounds on the increment. -/
public theorem localFactor_mono {N : ℕ} [NeZero N] {w v : TorusField N}
    {r t d B D : ℝ} (hrt : t ≤ r) (hB : B ≤ D)
    (hw : ∀ x, 0 ≤ w x) (hWV : ∀ x, w x ≤ v x)
    {G : TorusField N → ℝ}
    (h : IsLocalFactor r d B w (fun z (_ : Fin 0 → TorusSite N) => G z)) :
    IsLocalFactor t d D v (fun z (_ : Fin 0 → TorusSite N) => G z) := by
  have hD := h.nonneg.trans hB
  refine ⟨h.differentiable, h.differentiable_fderiv, hD, ?_⟩
  intro i hi z us X
  have henv : envGrowth r w (Fin.append us X) (d • z) ≤ envGrowth t v (Fin.append us X) (d • z) := by
    refine (ordFive_envGrowth_mono hrt hw _ (fun _ => le_rfl)).trans (sum_le_sum fun x _ => ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hWV x) (Real.exp_nonneg _))
      (sum_nonneg fun _ _ => Real.exp_nonneg _)
  exact (h.bound i hi z us X).trans
    (mul_le_mul hB henv (sum_nonneg fun x _ =>
      mul_nonneg (mul_nonneg (hw x) (Real.exp_nonneg _)) (sum_nonneg fun _ _ => Real.exp_nonneg _)) hD)

private theorem expGrowth_sub {X : Type} [Fintype X] {F G : (X → ℝ) → ℝ}
    (hF : HasExpGrowth F) (hG : HasExpGrowth G) : HasExpGrowth (fun x => F x - G x) := by
  obtain ⟨hFc, C, a, hC⟩ := hF
  obtain ⟨hGc, D, d, hD⟩ := hG
  have hC₀ : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  have hD₀ : 0 ≤ D := by simpa using (abs_nonneg _).trans (hD 0)
  refine ⟨hFc.sub hGc, C + D, max a d, fun x => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add
    ((hC x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) hC₀))
    ((hD x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) hD₀)))

private theorem exp_norm_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Ω → ℝ) (hf : AEStronglyMeasurable (fun x => Real.exp |f x|) μ) :
    eLpNorm (fun x => Real.exp |f x|) 2 μ ≤ eLpNorm (fun x => Real.exp (5 * |f x|)) 2 μ := by
  apply eLpNorm_mono hf
  intro x
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (by linarith only [abs_nonneg (f x)])

private theorem law_to_segment {V : TorusField (b * n) → ℝ} {p : TorusField n}
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {G : TorusField (b * n) → ℝ} (hG : ContDiff ℝ ∞ G)
    {c C c₀ r U Cbar B : ℝ} (hCbar : 0 ≤ Cbar) (hrt : c₀ / (b : ℝ) / 24 < r)
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hQ₀ : ∀ φ x u, |Q φ x u| ≤ Cbar * envGrowth r 1 ![x, u] φ)
    (hQ₁ : ∀ φ i x u, |sitePartial i (fun ψ => Q ψ x u) φ| ≤ Cbar * envGrowth r 1 ![i, x, u] φ)
    (w M : TorusSite (b * n) → ℝ) (hw : IsWeight w) (hM : ∀ i, 0 ≤ M i)
    (hmove : ∀ e h, M e ≤ Real.exp ((c₀ / (b : ℝ) / 24) * torusDist h e) * M h)
    (hl : LawData V p c C c₀ M)
    (hA : coerciveExpMass (r - c₀ / (b : ℝ) / 24) ≤ U)
    (hB : B * coerciveExpMass (r - c₀ / (b : ℝ) / 24) ≤ U)
    (hLocal : IsLocalFactor r 5 B w (fun φ (_ : Fin 0 → TorusSite (b * n)) => G φ)) :
    SegmentData V p Q G c C c₀ r U Cbar M (fun x => w x * M x) := by
  let W := fun x => w x * M x
  have hW (x : TorusSite (b * n)) : 0 ≤ W x := mul_nonneg (hw x).1 (hM x)
  have hm (i : TorusSite (b * n)) :
      eLpNorm (fun φ => Real.exp |φ i|) 2 (conditionalLaw b V p) ≤ ENNReal.ofReal (M i) := by
    exact (exp_norm_mono (fun φ : TorusField (b * n) => φ i)
      (Real.continuous_exp.comp (continuous_apply i).abs).aestronglyMeasurable).trans (hl.lpMoment i)
  obtain ⟨hF, hF'⟩ := form_moments hrt hCbar hQ hQ₀ hQ₁ M hM hmove hm
  obtain ⟨hG₁, hG₂⟩ := increment_moments hG (by norm_num) hrt (fun x => (hw x).1) hLocal M hM hmove hl.lpMoment
  refine ⟨hl.bounded, hl.hessianGE, hl.density, hl.expMoments, hl.classicalInv, hl.weakInv, ?_, ?_, ?_, ?_⟩
  · exact fun x u => (hF x u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hCbar) (localTwo_nonneg _ hM _ _)))
  · exact fun i x u => (hF' i x u).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA hCbar) (localThree_nonneg _ hM _ _ _)))
  · exact fun i => (hG₁ i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB (localOne_nonneg _ hW _)))
  · exact fun i j => (hG₂ i j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB (localTwo_nonneg _ hW _ _)))

/-- Apply the segment estimate to the envelopes of a mode increment and
the input form. -/
public theorem segment_from_envelopes (hExist : HSInverse.ExistsUnique.Stmt)
    (hCov : HelfferSjostrand.Covariance.Stmt)
    (hMean : TiltedMean.hasDerivWithinAt_family.Stmt)
    {V : ℝ → TorusField (b * n) → ℝ} {G : TorusField (b * n) → ℝ} {p : TorusField n}
    (hV : ∀ t, V t = fun φ => V 0 φ + t * G φ)
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {J₀ J₁ : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hQ : ∀ x u, ContDiff ℝ 1 fun φ => Q φ x u)
    (hJ₀ : IsTransfer b (V 0) p J₀) (hJ₁ : IsTransfer b (V 1) p J₁)
    {c C c₀ r U Cbar B : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < c₀ / (b : ℝ)) (hr : 2 * (c₀ / (b : ℝ)) < r)
    (hU : 0 ≤ U) (hCbar : 0 ≤ Cbar)
    (hQ₀ : ∀ φ x u, |Q φ x u| ≤ Cbar * envGrowth r 1 ![x, u] φ)
    (hQ₁ : ∀ φ i x u, |sitePartial i (fun ψ => Q ψ x u) φ| ≤ Cbar * envGrowth r 1 ![i, x, u] φ)
    (w M : TorusSite (b * n) → ℝ) (hw : IsWeight w) (hM : ∀ i, 0 ≤ M i)
    (hmove : ∀ e h, M e ≤ Real.exp ((c₀ / (b : ℝ) / 24) * torusDist h e) * M h)
    (hLaw : ∀ t ∈ Icc (0 : ℝ) 1, LawData (V t) p c C c₀ M)
    (hA : coerciveExpMass (r - c₀ / (b : ℝ) / 24) ≤ U)
    (hB : B * coerciveExpMass (r - c₀ / (b : ℝ) / 24) ≤ U)
    (hLocal : IsLocalFactor r 5 B w (fun φ (_ : Fin 0 → TorusSite (b * n)) => G φ))
    (hJb₀ : ∀ φ x y, |J₀ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb₁ : ∀ φ x y, |J₁ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb₀' : ∀ φ i x y, |sitePartial i (fun ψ => J₀ ψ x y) φ| ≤
      U * (kernel ((c₀ / b) / 2) i (scaleSite b y) * kernel ((c₀ / b) / 2) x (scaleSite b y)))
    (hJb₁' : ∀ φ i x y, |sitePartial i (fun ψ => J₁ ψ x y) φ| ≤
      U * (kernel ((c₀ / b) / 2) i (scaleSite b y) * kernel ((c₀ / b) / 2) x (scaleSite b y)))
    (y z : TorusSite n) :
    let a := c₀ / (b : ℝ)
    |(∫ φ, ((J₁ φ)ᵀ * Q φ * J₁ φ) y z ∂conditionalLaw b (V 1) p) -
      ∫ φ, ((J₀ φ)ᵀ * Q φ * J₀ φ) y z ∂conditionalLaw b (V 0) p| ≤
      Cbar * (C * (b : ℝ) ^ 2 * U ^ 4 *
        (covarianceCost a r + 2 * responseCost a r * responseContractCost a r)) *
        localTwo (a / 24) (fun h => (w h * M h) * M h) (scaleSite b y) (scaleSite b z) := by
  let a := c₀ / (b : ℝ)
  let W := fun x => w x * M x
  have hW (x : TorusSite (b * n)) : 0 ≤ W x := mul_nonneg (hw x).1 (hM x)
  have hr₀ : 0 ≤ r := by linarith
  have hrt : a / 24 < r := by dsimp [a]; linarith
  have h₀ := hLaw 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := hLaw 1 (right_mem_Icc.mpr zero_le_one)
  have he : G = fun φ => conditionalPotential b (V 1) p φ - conditionalPotential b (V 0) p φ := by
    funext φ
    simp only [conditionalPotential]
    rw [hV 1]
    ring
  have hG : ContDiff ℝ ∞ G := he ▸ h₁.bounded.contDiff.sub h₀.bounded.contDiff
  have hGe : HasExpGrowth G := he ▸ expGrowth_sub (ordFive_hasExpGrowth h₁.bounded) (ordFive_hasExpGrowth h₀.bounded)
  have hGg := increment_expGradient hr₀ (by norm_num : (0 : ℝ) ≤ 5) hw hLocal
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SegmentData (V t) p Q G c C c₀ r U Cbar M W :=
    law_to_segment hG hCbar hrt hQ hQ₀ hQ₁ w M hw hM hmove (hLaw t ht) hA hB hLocal
  have hb (x : TorusSite (b * n)) (y : TorusSite n) :
      kernel a x (scaleSite b y) ≤ 1 := by
    unfold kernel
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (coercive_dist_nonneg _ _))
  have hb' (i x : TorusSite (b * n)) (y : TorusSite n) :
      kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y) ≤ 1 := by
    have h (x : TorusSite (b * n)) : kernel (a / 2) x (scaleSite b y) ≤ 1 := by
      unfold kernel
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos ha).le) (coercive_dist_nonneg _ _))
    exact (mul_le_mul (h i) (h x) (kernel_nonneg _ _ _) zero_le_one).trans_eq (one_mul _)
  have obs (J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
      (hs : ∀ x y, ContDiff ℝ ∞ fun φ => J φ x y)
      (h0 : ∀ φ x y, |J φ x y| ≤ U * kernel a x (scaleSite b y))
      (h1 : ∀ φ i x y, |sitePartial i (fun ψ => J ψ x y) φ| ≤
        U * (kernel (a / 2) i (scaleSite b y) * kernel (a / 2) x (scaleSite b y))) :=
    observable_expGrowth hCbar hU hU hr₀ hQ hQ₀ hQ₁ hs
      (fun φ x y => (h0 φ x y).trans ((mul_le_mul_of_nonneg_left (hb x y) hU).trans_eq (mul_one _)))
      (fun φ i x y => (h1 φ i x y).trans ((mul_le_mul_of_nonneg_left (hb' i x y) hU).trans_eq (mul_one _))) y z
  have P₀ := obs J₀ hJ₀.contDiff hJb₀ hJb₀'
  have P₁ := obs J₁ hJ₁.contDiff hJb₁ hJb₁'
  exact segment_bound hExist hCov hMean hV hG hGe hGg hQ hJ₀ hJ₁ hc hC ha hr hU hCbar M W hM hW hmove hd
    hJb₀ hJb₁ hJb₀' y z P₀.1 P₀.2
    (calcExpGrowth_integrable h₁.expMoments P₀.1) (calcExpGrowth_integrable h₁.expMoments P₁.1)

end Phi44.Proofs.Fresh
