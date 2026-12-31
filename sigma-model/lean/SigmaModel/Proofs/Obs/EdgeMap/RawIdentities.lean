module

public import SigmaModel.Proofs.Obs.EdgeMap.RawEstimates
public import SigmaModel.Proofs.Obs.EdgeMap.StreamNormalization

/-! Both identities of the edge map, L952–L955, L978–L980. -/

public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

theorem Input.raw_identities (H : Input A F c B) (hc : 0 ≤ c)
    {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hR : ∀ x i Y, |H.residual (x,i) Y| ≤
      M/H.g.side*Real.exp (-a*(H.g.centreDist x Y/H.g.side)))
    (hP : ∀ x, HasSum (H.g.pred H.C x) 1) (hG : ∀ x, HasSum (H.Γ x) 0)
    (hs : ∀ x f, Summable (fun p : Lattice × Lattice =>
      H.g.pred H.C x p.1*H.Γ x p.2*pathCharge p.1 p.2 f))
    (hJ : AbsBound (curlAdj H.J)) {ι : EdgeCoef} (hi : ι.DistLe 0 c B)
    (hinv : kerMul (edgeKer H.β') (edgeKer ι) = kerOne) :
    kerMul (kerT (H.rawMap ι)) (gradKer unitStep) = kerMul (gradKer unitStep) H.g.avg ∧
    kerMul (kerMul (H.rawMap ι) (edgeKer H.β')) (gradKer unitStep) =
      kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C) := by
  have hβ := lift_abs hc H.lift'.bound
  have hι := lift_abs hc hi
  have hleft := inverse_left_of_symmetric hβ hι (lift_symmetric H.lift') hinv
  have hr : curlAdj (kerMul H.J (gradKer unitStep)) = H.residual := by
    rw [H.J_grad hP hG hs]
    funext e Y
    rcases e with ⟨x,i⟩
    have h := H.Γ_spec hc ha hM hR Y
    fin_cases i
    · exact h.1 x
    · exact h.2.1 x
  have h := correction_identities (preMap H.g) (edgeKer H.β') (edgeKer ι) H.J
    H.g.avg H.fine (preMap_abs H.grid) hβ hι hJ hleft
    (preMap_identity H.g) hr
  have hh := h
  rw [H.fine_assoc hc] at hh
  exact hh

end SigmaModel.ObsEdgeMap
