module

public import Phi44.Proofs.S7b.Fresh.LocalKernel
public import Phi44.Proofs.S7b.Fresh.Response
import Phi44.Proofs.S7b.Fresh.ObservableChange
import Phi44.Proofs.S7b.Fresh.TerminalKernel
import Mathlib.Tactic.Linarith

/-!
# Changing the transfer in the fresh difference

The finite-difference inverse bound supplies one localized response
column. Contract it against the form and the unchanged column, using
the same conditional law for the two factors with (L^2) bounds.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs.Fresh

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- The factor on the response column after the two inverse sums. -/
@[expose] public noncomputable def responseCost (a r : ℝ) :=
  coerciveExpMass (a / 2) * coerciveExpMass (r - a / 2) + coerciveExpMass (r - a) ^ 2

/-- The factor for the contraction of the response with the form. -/
@[expose] public noncomputable def responseContractCost (a r : ℝ) :=
  coerciveExpMass (r - a / 4) * coerciveExpMass (r - a) *
    coerciveExpMass (a / 4 - (a / 24 + a / 24))

public theorem responseCost_nonneg {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r) : 0 ≤ responseCost a r := by
  unfold responseCost
  have := (coerciveExpMass_pos (show 0 < a / 2 by positivity)).le
  have := (coerciveExpMass_pos (show 0 < r - a / 2 by linarith)).le
  positivity

public theorem responseContractCost_nonneg {a r : ℝ} (ha : 0 < a) (hr : 2 * a < r) :
    0 ≤ responseContractCost a r := by
  unfold responseContractCost
  have := (coerciveExpMass_pos (show 0 < r - a / 4 by linarith)).le
  have := (coerciveExpMass_pos (show 0 < r - a by linarith)).le
  have := (coerciveExpMass_pos (show 0 < a / 4 - (a / 24 + a / 24) by linarith)).le
  positivity

/-- Localized form of the transfer change under the law at the final
point of one affine segment. -/
public theorem transfer_change_local {V₀ V₁ G : TorusField (b * n) → ℝ} {p : TorusField n}
    (hG : ContDiff ℝ ∞ G) (hV₀ : ContDiff ℝ ∞ (conditionalPotential b V₀ p))
    (hV : V₁ = fun φ => V₀ φ + G φ)
    {Q : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite (b * n)) ℝ}
    {J₀ J₁ : TorusField (b * n) → Matrix (TorusSite (b * n)) (TorusSite n) ℝ}
    (hJ₀ : IsTransfer b V₀ p J₀) (hJ₁ : IsTransfer b V₁ p J₁)
    (hp : IsProbabilityMeasure (conditionalLaw b V₁ p))
    {C c₀ r U Cbar : ℝ} (hC : 0 ≤ C) (ha : 0 < c₀ / (b : ℝ))
    (hr : 2 * (c₀ / (b : ℝ)) < r) (hU : 0 ≤ U) (hCbar : 0 ≤ Cbar)
    (hInv : OneLinkInv V₁ p C c₀)
    (M W : TorusSite (b * n) → ℝ) (hM : ∀ i, 0 ≤ M i) (hW : ∀ i, 0 ≤ W i)
    (hmove : ∀ e h, M e ≤ Real.exp ((c₀ / (b : ℝ) / 24) * torusDist h e) * M h)
    (hQ : ∀ x u, eLpNorm (fun φ => Q φ x u) 2 (conditionalLaw b V₁ p) ≤
      ENNReal.ofReal (Cbar * U * localTwo r M x u))
    (hGrad : ∀ j, eLpNorm (sitePartial j G) 2 (conditionalLaw b V₁ p) ≤
      ENNReal.ofReal (U * localOne r W j))
    (hHess : ∀ i j, eLpNorm (sitePartial i (sitePartial j G)) 2 (conditionalLaw b V₁ p) ≤
      ENNReal.ofReal (U * localTwo r W i j))
    (hJb₀ : ∀ φ x y, |J₀ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb₁ : ∀ φ x y, |J₁ φ x y| ≤ U * kernel (c₀ / b) x (scaleSite b y))
    (hJb' : ∀ φ i x y, |sitePartial i (fun ψ => J₀ ψ x y) φ| ≤
      U * (kernel ((c₀ / b) / 2) i (scaleSite b y) * kernel ((c₀ / b) / 2) x (scaleSite b y)))
    (y z : TorusSite n) :
    let a := c₀ / (b : ℝ)
    |∫ φ, ((J₁ φ)ᵀ * Q φ * J₁ φ) y z - ((J₀ φ)ᵀ * Q φ * J₀ φ) y z ∂conditionalLaw b V₁ p| ≤
      Cbar * (2 * C * (b : ℝ) ^ 2 * U ^ 4 * responseCost a r * responseContractCost a r) *
        localTwo (a / 24) (fun h => W h * M h) (scaleSite b y) (scaleSite b z) := by
  let a := c₀ / (b : ℝ)
  let A := C * (b : ℝ) ^ 2 * U ^ 2 * responseCost a r
  let μ := conditionalLaw b V₁ p
  let E := localTwo (a / 24) (fun h => W h * M h) (scaleSite b y) (scaleSite b z)
  have hA : 0 ≤ A := by
    have := responseCost_nonneg ha hr
    unfold A
    positivity
  have hd (x : TorusSite (b * n)) (y₀ : TorusSite n) :
      MemLp (fun φ => J₁ φ x y₀ - J₀ φ x y₀) 2 μ ∧
        eLpNorm (fun φ => J₁ φ x y₀ - J₀ φ x y₀) 2 μ ≤
          ENNReal.ofReal (A * localTwo (a / 4) W x (scaleSite b y₀)) := by
    let P := scaleSite b y₀
    obtain ⟨hl, hn⟩ := transfer_response_lp hG hV₀ hV hJ₀ hJ₁ hp hC hInv y₀
      (fun i => U * kernel a i P)
      (fun j i => U * (kernel (a / 2) j P * kernel (a / 2) i P))
      (fun j => U * localOne r W j) (fun i j => U * localTwo r W i j)
      (fun _ => mul_nonneg hU (kernel_nonneg _ _ _))
      (fun _ _ => mul_nonneg hU (mul_nonneg (kernel_nonneg _ _ _) (kernel_nonneg _ _ _)))
      (fun _ => mul_nonneg hU (localOne_nonneg _ hW _))
      (fun _ _ => mul_nonneg hU (localTwo_nonneg _ hW _ _))
      (fun φ i => hJb₀ φ i y₀) (fun φ j i => hJb' φ j i y₀) hGrad hHess x
    refine ⟨hl, hn.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h := response_localized ha (show a < r by linarith) zero_le_one zero_le_one W hW x P
    have he :=
      mul_le_mul_of_nonneg_left h (show 0 ≤ C * (b : ℝ) ^ 2 * U ^ 2 by positivity)
    simp only [one_mul] at he
    convert he using 1
    · simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    · unfold A responseCost a P
      ring
  have hQ₂ (x u : TorusSite (b * n)) : MemLp (fun φ => Q φ x u) 2 μ :=
    memLp_iff.mpr ((hQ x u).trans_lt ENNReal.ofReal_lt_top)
  have hc := transported_change_same_law hQ₂
    (fun x y => (hJ₀.contDiff x y).continuous.aestronglyMeasurable)
    (fun x y => (hJ₁.contDiff x y).continuous.aestronglyMeasurable)
    (fun x y => (hd x y).1)
    (fun x u => Cbar * U * localTwo r M x u)
    (fun x y => U * kernel a x (scaleSite b y))
    (fun x y => A * localTwo (a / 4) W x (scaleSite b y))
    (fun x u => mul_nonneg (mul_nonneg hCbar hU) (localTwo_nonneg _ hM _ _))
    (fun x y => mul_nonneg hU (kernel_nonneg _ _ _))
    (fun x y => mul_nonneg hA (localTwo_nonneg _ hW _ _))
    hQ hJb₀ hJb₁ (fun x y => (hd x y).2) y z
  refine hc.trans ?_
  have h₁ := response_terminal ha hr M W hM hW hmove (scaleSite b y) (scaleSite b z)
  have h₂ := response_terminal ha hr M W hM hW hmove (scaleSite b z) (scaleSite b y)
  let L (x u : TorusSite (b * n)) := localTwo (a / 4) W x (scaleSite b y) * localTwo r M x u * kernel a u (scaleSite b z)
  let R (x u : TorusSite (b * n)) := kernel a x (scaleSite b y) * localTwo r M x u * localTwo (a / 4) W u (scaleSite b z)
  have hsym (s : ℝ) (v : TorusSite (b * n) → ℝ) (x u : TorusSite (b * n)) :
      localTwo s v x u = localTwo s v u x := sum_congr rfl fun i _ => by ring
  have hL : ∑ x, ∑ u, L x u ≤ responseContractCost a r * E := h₁
  have hR : ∑ x, ∑ u, R x u ≤ responseContractCost a r * E := by
    rw [sum_comm]
    refine le_trans (le_of_eq ?_) (h₂.trans_eq ?_)
    · refine sum_congr rfl fun u _ => sum_congr rfl fun x _ => ?_
      unfold R
      rw [hsym r M x u]
      ring
    · unfold E
      rw [hsym _ _ (scaleSite b z)]
      rfl
  calc
    _ = (Cbar * U ^ 2 * A) * ((∑ x, ∑ u, L x u) + ∑ x, ∑ u, R x u) := by
      simp only [mul_add, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u _ => by unfold L R; ring
    _ ≤ (Cbar * U ^ 2 * A) * (responseContractCost a r * E + responseContractCost a r * E) :=
      mul_le_mul_of_nonneg_left (add_le_add hL hR) (by positivity)
    _ = _ := by unfold A E a; ring

end Phi44.Proofs.Fresh
