module

public import SigmaModel.Proofs.Del.RefinementEstimates.ChainCurvature
public import SigmaModel.Proofs.Del.RefinementEstimates.TowerSamples
import SigmaModel.Proofs.Del.PairedReverse.Tools

/-!
# DelRefinementEstimates: curvature across the actual tower
A larger tracked square contains the translated interior squares used in P2:L4446–4459.
-/

public section

namespace SigmaModel.DelRefinementEstimates

open Compact Del Stiff SigmaModel.Pred

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- Uniform reference data on the levels actually visited by a chain. -/
abbrev ReferenceRows (D : Chain (r.schedule H β R) hs) (rate A c : ℝ) :=
  ∀ l : Fin ((r.schedule H β R).J+1),
    letI := (r.schedule H β R).levelNeZero hs false l
    let J := planeFold ((r.schedule H β R).sideAt false l) (convKer (D.κ l))
    (∀ x y, |D.K false l x y| ≤ A*Real.exp (-rate*siteDist x y)) ∧
    (∀ x y, |J x y| ≤ A*Real.exp (-rate*siteDist x y)) ∧
    (∀ x, ∑ y, J x y = 0) ∧ J.transpose = J ∧ (∀ f, c*dirichlet f ≤ quadratic J f)

/-- The estimate of strip volume on a translated square. -/
abbrev StripVolume (α C : ℝ) :=
  ∀ (g : Grid), g.Legal → ∀ (A D csp rate : ℝ),
    0 ≤ A → 0 ≤ D → 0 < csp → csp ≤ rate →
    ∀ K Kbar : Matrix g.X g.X ℝ, StripBound g.L α A D rate K Kbar →
    ∀ x l, 1 ≤ l → 4*l ≤ g.fine →
      (∑ z ∈ ball x l, (⨆ y, Real.exp (2*csp*siteDist z y)*|K z y-Kbar z y|^2)) ≤
        C*A^2*(g.L+D^2)*l/(g.L : ℝ)^2

/-- Chord and scalar residual control at each depth, in physical mesh powers. -/
abbrev TrackedBounds (D : Chain (r.schedule H β R) hs) (i : Fin ((r.schedule H β R).J+1))
    (k s m : ℕ) (o : SiteTower (r.schedule H β R)) (u : SpinTower (r.schedule H β R)) (M : ℝ) :=
  ∀ j ≤ k,
    let l := depthLevel i j
    (∀ e : Bond ((r.schedule H β R).sideAt false l), e.1 ∈ ball (o l) (windowRadius L k s m j) →
      chord (u l) e ≤ r.τzero*meshSpacing L j^(9/10 : ℝ)) ∧
    ∀ x ∈ ball (o l) (windowRadius L k s m j), ∀ a : Fin 3,
      |levelResidual D u l a x| ≤ M*meshSpacing L j^(9/5 : ℝ)

/-- Local curvature at any positive depth and any centre in the physical disk. -/
theorem chain_sample_curvature {k s m b : ℕ} {rate A c M C rad : ℝ}
    (hr : r.Valid) (D : Chain (r.schedule H β R) hs) (hD : r.ChainValid D)
    (harg : 0 < rate ∧ 0 ≤ A ∧ 0 < c ∧ 0 ≤ M ∧ 0 ≤ C)
    (href : ReferenceRows D rate A c) (hSparse : StripVolume r.α C)
    (i : Fin ((r.schedule H β R).J+1)) (hki : k ≤ i.val)
    (o : SiteTower (r.schedule H β R)) (u : SpinTower (r.schedule H β R))
    (hrad : 0 ≤ rad) (hs₀ : 1000*(rad+10)+(b : ℝ) ≤ s)
    (hsize : ∀ j ≤ k,
      4*(L^k*(s+k*(2*m+2)))+1 ≤ (r.schedule H β R).sideAt false (depthLevel i j))
    (htail : ∀ j ≤ k, 2*A*CompactMargins.expMass (rate/2)*Real.exp (-(rate/2)*b) ≤
      meshSpacing L j^(9/5 : ℝ)) (hb : TrackedBounds D i k s m o u M) :
    ∀ j, 1 ≤ j → j ≤ k → ∀ z ∈ joinContDisk (rad+1), ∀ (p : ℕ) (d : ℝ),
      (p : ℝ)*meshSpacing L j ≤ d → d ≤ 100*(rad+10)+1 →
      (chainSamples hs i o u).curvature L j z p ≤
        physicalCurvature rate r.cK A c r.τzero M (stripCoefficient L r.A r.E C) d*
          meshSpacing L j^(4/5 : ℝ) := by
  obtain ⟨ha, hA, hc, hM, hC⟩ := harg
  have hL : 1 ≤ L := by have := hr.2.1; omega
  intro j hj hjk z hz p d hp hd
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let l := depthStep i j (by omega)
  let := (r.schedule H β R).levelNeZero hs false l.castSucc
  let h := meshSpacing L (j+1)
  let O := meshSite (o l.castSucc) (meshIndex h z)
  have hInterior := interior_ball (k := k) (m := m) hL hrad hs₀ (o l.castSucc) z hz (hp.trans hd)
  have hp' : 2*(p+2)+1+b ≤ windowRadius L k s m (j+1) := by
    apply interior_radius (by omega : 0 < L)
    change ((2*(p+2)+1+b : ℕ) : ℝ)*h ≤ s
    push_cast
    have hh₁ := meshSpacing_le_one hL (j+1)
    have hb' := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) b) hh₁
    nlinarith only [hs₀, hp.trans hd, hh₁, hb', hrad]
  have hR : 4*(2*(p+2)+1+b)+1 ≤ (r.schedule H β R).sideAt false l.castSucc :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hp'.trans
      (radius_le_max hL k s m (j+1) hjk))) _).trans (hsize (j+1) hjk)
  obtain ⟨hK, hJ, hj₀, hsym, hquad⟩ := href l.castSucc
  obtain ⟨hch, hres⟩ := hb (j+1) hjk
  change secondDifferenceSq O p (u l.castSucc) ≤ _
  refine chain_curvature_at hr D hD ha hA hc hM hC (meshSpacing_pos (by omega : 0 < L) _)
    (meshSpacing_le_one hL _) hSparse l u O p b hp hR hK hJ hj₀ hsym hquad ?_ ?_ (htail _ hjk)
  · exact fun e he => hch e (hInterior he)
  · exact fun x hx a => hres x (hInterior (DelPairedReverse.ball_mono (Nat.le_add_right _ _) hx)) a

end SigmaModel.DelRefinementEstimates
