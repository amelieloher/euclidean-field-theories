module

public import SigmaModel.Proofs.Del.RefinementEstimates.PhysicalCurvature
public import SigmaModel.Proofs.Del.RefinementEstimates.Reference
public import SigmaModel.Proofs.Del.RefinementEstimates.Tower
import SigmaModel.Proofs.Pred.Poincare.StripSparsity

/-!
# DelRefinementEstimates: curvature of one sample from a valid chain
The reference on each layer and its sparse strip correction supply P2:L4446–4459.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del Stiff SigmaModel.Pred
open scoped Matrix

/-- The coefficient of the strip volume, uniform over all layers of the chain. -/
@[expose] noncomputable def stripCoefficient (L : ℕ) (A E C : ℝ) : ℝ :=
  C*A^2*(L+E^2)/(L : ℝ)^2

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- At a nonterminal observation, the local residual and chord estimates control curvature. -/
theorem chain_curvature_at {rate A c M C h d : ℝ} (hr : r.Valid)
    (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (ha : 0 < rate) (hA : 0 ≤ A) (hc : 0 < c) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hh : 0 < h) (hh₁ : h ≤ 1)
    (hSparse : ∀ (g : Grid), g.Legal → ∀ (A D csp rate : ℝ),
      0 ≤ A → 0 ≤ D → 0 < csp → csp ≤ rate →
      ∀ K Kbar : Matrix g.X g.X ℝ, StripBound g.L r.α A D rate K Kbar →
      ∀ x l, 1 ≤ l → 4*l ≤ g.fine →
        (∑ z ∈ ball x l, (⨆ y, Real.exp (2*csp*siteDist z y)*|K z y-Kbar z y|^2)) ≤
          C*A^2*(g.L+D^2)*l/(g.L : ℝ)^2)
    (l : Fin ((r.schedule H β R).J)) (u : SpinTower (r.schedule H β R))
    (o : (r.schedule H β R).LevelSite false l.castSucc) (p m : ℕ) (hp : (p : ℝ)*h ≤ d) :
    let s := r.schedule H β R
    let K := D.K false l.castSucc
    letI := s.levelNeZero hs false l.castSucc
    let J := planeFold (s.sideAt false l.castSucc) (convKer (D.κ l.castSucc))
    (4*(2*(p+2)+1+m)+1 ≤ s.sideAt false l.castSucc) →
    (∀ x y, |K x y| ≤ A*Real.exp (-rate*siteDist x y)) →
    (∀ x y, |J x y| ≤ A*Real.exp (-rate*siteDist x y)) →
    (∀ x, ∑ y, J x y = 0) → J.transpose = J → (∀ f, c*dirichlet f ≤ quadratic J f) →
    (∀ e : Bond (s.sideAt false l.castSucc), e.1 ∈ ball o (2*(p+2)+1+m) →
      chord (u l.castSucc) e ≤ r.τzero*h^(9/10 : ℝ)) →
    (∀ x ∈ ball o (2*(p+2)+1), ∀ a : Fin 3,
      |levelResidual D u l.castSucc a x| ≤ M*h^(9/5 : ℝ)) →
    2*A*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*m) ≤ h^(9/5 : ℝ) →
    secondDifferenceSq o p (u l.castSucc) ≤
      physicalCurvature rate r.cK A c r.τzero M (stripCoefficient L r.A r.E C) d*h^(4/5 : ℝ) := by
  intro s K J hR hK hJ hj hsym hquad hch hres htail
  let := s.levelNeZero hs false l.castSucc
  let g := s.grid hs false l
  have hG : g.Legal := (hD.2.2.1 false l).1
  have hk : ∀ x, ∑ y, K x y = 0 := (hD.2.2.1 false l).2.1.2.1
  have hstrip : StripBound g.L r.α r.A r.E r.cK K J := (hD.2.1 l.castSucc).2.2.2.2.1
  obtain ⟨hK₀, hA₀, hE, hτ⟩ : 0 < r.cK ∧ 0 < r.A ∧ 0 < r.E ∧ 0 < r.τzero := by
    unfold Rules.Valid at hr
    tauto
  have hS : 0 ≤ stripCoefficient L r.A r.E C := by unfold stripCoefficient; positivity
  have hsp := hSparse g hG r.A r.E r.cK r.cK hA₀.le hE.le hK₀ le_rfl K J hstrip o
    (2*(p+2)+1) (by omega) (show 4*(2*(p+2)+1) ≤ g.fine from by
      change 4*(2*(p+2)+1) ≤ s.sideAt false l.castSucc
      omega)
  refine physical_second_difference ha hK₀ hA hc hτ.le hM hS hh hh₁ K (D.κ l.castSucc)
    o p m (u l.castSucc) hp hR hK hJ hk hj hsym hquad hch hres ?_ htail
  have hg : g.L = L := rfl
  exact hsp.trans_eq (by rw [hg]; unfold stripCoefficient; ring)

end SigmaModel.DelRefinementEstimates
