module

public import SigmaModel.Proofs.Obs.EdgeMap.CoarseCorrection
public import SigmaModel.Proofs.Obs.EdgeMap.PathAlgebra
public import SigmaModel.Proofs.Obs.EdgeMap.Correction
public import SigmaModel.Proofs.Obs.EdgeMap.Inverse

/-! The coarse path equation and the corrected, unsymmetrized map, L975–L980. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

/-- The pair sum defining the path kernel is absolutely convergent. -/
theorem Input.J_summable (H : Input A F c B) {a b d : ℝ} (ha : 0 < a)
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hP : ∀ x Y, |H.g.pred H.C x Y| ≤ b*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (hG : ∀ x Y, |H.Γ x Y| ≤ d*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (x : Lattice) (f : EdgeOf Lattice) :
    Summable (fun p : Lattice × Lattice =>
      H.g.pred H.C x p.1*H.Γ x p.2*pathCharge p.1 p.2 f) := by
  have hw (Z Y : Lattice) : |H.g.pred H.C x Z*H.Γ x Y| ≤
      (b*d)*Real.exp (-a*(H.g.centreDist x Z/H.g.side+H.g.centreDist x Y/H.g.side)) := by
    rw [abs_mul]
    refine (mul_le_mul (hP x Z) (hG x Y) (abs_nonneg _) (by positivity)).trans_eq ?_
    calc
      _ = b*d*(Real.exp (-a*(H.g.centreDist x Z/H.g.side)) *
        Real.exp (-a*(H.g.centreDist x Y/H.g.side))) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  exact (pathSum_bound H.grid.lawful ha (mul_nonneg hb hd)
    x (fun Z Y => H.g.pred H.C x Z*H.Γ x Y) hw f).1.of_norm

/-- The coarse path equation follows from the zero mass of the stream and the
normalization of the prediction. -/
theorem Input.J_grad (H : Input A F c B)
    (hP : ∀ x, HasSum (H.g.pred H.C x) 1) (hG : ∀ x, HasSum (H.Γ x) 0)
    (hs : ∀ x f, Summable (fun p : Lattice × Lattice =>
      H.g.pred H.C x p.1*H.Γ x p.2*pathCharge p.1 p.2 f)) :
    kerMul H.J (gradKer unitStep) = H.Γ := by
  funext x Y
  rw [kerMul_grad_right]
  exact pathSum_route (H.g.pred H.C x) (H.Γ x) (hP x) (hG x) (hs x) Y

/-- The edge correction using any inverse of the output lift. -/
noncomputable def Input.rawMap (H : Input A F c B) (ι : EdgeCoef)
    (e f : EdgeOf Lattice) : ℝ :=
  preMap H.g e f + kerMul (curlAdj H.J) (edgeKer ι) e f

end SigmaModel.ObsEdgeMap
