module

public import Phi44.Proofs.S7b.Fresh.Transfer
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Verifying the classical inverse hypotheses for differentiated columns

The fine-field derivative has exponential growth by smooth parameter dependence
(paper lines 1588–1590). This supplies the (L^2) hypothesis for the differentiated
column in the classical-to-weak inverse.
-/

open MeasureTheory
open scoped Matrix ContDiff ENNReal

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- Every weak inverse estimate in (e.inverse) also applies to a classical
solution with (L^2) entries. -/
public theorem classical_bound (hclassical : HSInverse.OfClassical.Stmt)
    {V : TorusField (b * n) → ℝ} {p : TorusField n} {c C c₀ : ℝ} (hc : 0 < c)
    (hV : HasBoundedHigherDerivs V) (hconv : HessianGE c (conditionalPotential b V p))
    (hInv : ∀ k : ℕ, (k = 1 ∨ k = 2) → ∀ q : ℝ≥0∞, 1 ≤ q →
      ∀ F u : TorusField (b * n) → (Fin k → TorusSite (b * n)) → ℝ,
        (∀ I, MemLp (fun φ => F φ I) 2 (conditionalLaw b V p)) →
        (∀ I, MemLp (fun φ => F φ I) q (conditionalLaw b V p)) →
        IsHSInverse (conditionalPotential b V p) F u → ∀ I : Fin k → TorusSite (b * n),
          eLpNorm (fun φ => u φ I) q (conditionalLaw b V p) ≤
            ENNReal.ofReal (C * (b : ℝ) ^ 2) * ∑ I' : Fin k → TorusSite (b * n),
              ENNReal.ofReal (Real.exp (-(c₀ / b) * ∑ j, torusDist (I j) (I' j))) *
                eLpNorm (fun φ => F φ I') q (conditionalLaw b V p)) :
    OneLinkInv V p C c₀ := by
  intro k hk q hq F u hu hu₂ hF₂ hFq he I
  exact hInv k hk q hq F u hF₂ hFq
    ((hclassical _ _ c hc (oneLink_cond_bounded hV p).hasPolyHigherDerivs hconv).2
      k F u hu hu₂ hF₂ he) I

/-- At each coarse field the unique transfer matrix and its first
fine-field derivative satisfy the pointwise versions of the Step 2 bounds. -/
public theorem transfer_bounds (hexists : TransferMatrix.ExistsUnique.Stmt)
    (hsmooth : TransferMatrix.SmoothInParameters.Stmt)
    (hmom : GibbsLaw.ExpMoments.Stmt)
    {V : TorusField (b * n) → ℝ} {p : TorusField n}
    {J : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    {c C c₀ r ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hc₀ : 0 < c₀)
    (hr : 2 * (c₀ / b) ≤ r) (hε : 0 ≤ ε)
    (hV : HasBoundedHigherDerivs V)
    (hconv : ∀ q : TorusField n, HessianGE c (conditionalPotential b V q))
    (hS2 : ∀ φ I, |derivEntry 3 V φ I| ≤ ε * env r 1 I)
    (hInv : OneLinkInv V p C c₀) (hJ : IsTransfer b V p J) :
    let B := oneLinkFirstConst b C c₀
    (∀ φ x y, |J φ x y| ≤ B * kernel (c₀ / b) x (scaleSite b y)) ∧
    ∀ φ x u y, |sitePartial x (fun ψ => J ψ u y) φ| ≤
      C * (b : ℝ) ^ 2 * (ε * B) * coerciveExpMass ((c₀ / b) / 2) ^ 4 *
        (kernel ((c₀ / b) / 2) x (scaleSite b y) * kernel ((c₀ / b) / 2) u (scaleSite b y)) := by
  classical
  have hb : (0 : ℝ) < b := by exact_mod_cast NeZero.pos b
  have hpoly (q : TorusField n) : HasPolyHigherDerivs (conditionalPotential b V q) :=
    (oneLink_cond_bounded hV q).hasPolyHigherDerivs
  have he (q : TorusField n) := hexists (TorusSite (b * n)) (TorusSite n)
    (conditionalPotential b V q) c hc (hpoly q) (hconv q) (blockAvg b n)ᵀ
  choose L hL hU using fun q => (he q).2
  have hLink : IsLink b V L := hL
  have hp : J = L p := hU p J hJ
  subst J
  have hD (q : TorusField n) := (he q).1
  have hexp := (hmom (TorusSite (b * n)) _ c hc ((hpoly p).contDiff.of_le (by decide)) (hconv p)).2.2
  have hG (x : TorusSite (b * n)) (y : TorusSite n) := oneLink_joint_smooth hsmooth hV hc hconv hD hLink x y
  have hJp (φ : TorusField (b * n)) (x : TorusSite (b * n)) (y : TorusSite n) :=
    transferColumn_bound hC hc₀ hLink (hD p) hInv x y φ
  have hB : 0 ≤ oneLinkFirstConst b C c₀ := by
    unfold oneLinkFirstConst
    have := coerciveExpMass_pos (show 0 < 1 / (b : ℝ) by positivity)
    positivity
  have hLp (y : TorusSite n) (i j : TorusSite (b * n)) :
      MemLp (sitePartial i fun φ => L p φ j y) 2 (conditionalLaw b V p) := by
    obtain ⟨K, a, hK⟩ := (hG j y).2 p
    have hs := (hG j y).1
    have heq : sitePartial i (fun ψ => L p ψ j y) =
        fun φ => oneLinkDir (oneLinkCol L y j) (oneLinkFieldDir i) (p, φ) :=
      sitePartial_slice_fun (hs.differentiable (by simp)) p i
    have hd : ‖oneLinkFieldDir (Y := TorusSite n) i‖ ≤ 1 := by
      rw [oneLinkFieldDir, Prod.norm_def, norm_zero, max_le_iff]
      refine ⟨zero_le_one, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun v => ?_⟩
      by_cases hv : v = i
      · subst v; simp
      · simp [Pi.single_eq_of_ne hv]
    rw [heq]
    refine oneLink_memLp_exp (K := K) (a := a) hexp
      ((oneLinkDir_contDiff hs _).continuous.comp (continuous_const.prodMk continuous_id)) ?_ 2 (by decide)
    intro φ
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (oneLinkCol L y j) (p, φ)).le_opNorm _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hd).trans (hK φ))
  refine ⟨hJp, fun φ x u y => ?_⟩
  exact transferFieldDerivative_bound hC hc₀ hr hε hB (hLink p) (hD p) hInv hV.contDiff hS2 hJp y (hLp y)
    (fun z I => oneLink_phi_eq hV.contDiff (fun i j => (hG i j).1) hLink y p z I) x u φ

end Phi44.Proofs.Fresh
