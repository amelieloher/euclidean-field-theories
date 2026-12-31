module

public import SigmaModel.Proofs.Obs.EdgeMap.SignedKernels
public import SigmaModel.Proofs.Obs.EdgeMap.InputAlgebra

/-! Linearity of the equalities and bounds under averages, L980–L984. -/

@[expose] public section

namespace SigmaModel.ObsEdgeMap

open ObsFold

variable {A : ℕ → ℝ} {F : FormClass} {c B : ℝ}

noncomputable def mean {X Y : Type} (K L : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  (K x y+L x y)/2

theorem mean_abs {X Y : Type} {K L : X → Y → ℝ} (hK : AbsBound K) (hL : AbsBound L) :
    AbsBound (mean K L) := by
  obtain ⟨r,s,hr,hs,h⟩ := hK.add hL
  have hbound {I : Type} {f : I → ℝ} {R : ℝ}
      (h : Summable (fun i => ‖f i‖) ∧ (∑' i, ‖f i‖) ≤ R) :
      Summable (fun i => ‖f i/2‖) ∧ (∑' i, ‖f i/2‖) ≤ R := by
    have hh (i : I) : ‖f i/2‖ ≤ ‖f i‖ := by
      rw [norm_div]
      norm_num
    have hs := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hh
    exact ⟨hs,(hs.tsum_le_tsum hh h.1).trans h.2⟩
  simp only [Bg.KernelBound,zero_mul,Real.exp_zero,one_mul] at h
  refine ⟨r,s,hr,hs,?_,?_⟩
  · simpa only [mean,zero_mul,Real.exp_zero,one_mul] using fun x => hbound (h.1 x)
  · simpa only [mean,zero_mul,Real.exp_zero,one_mul] using fun y => hbound (h.2 y)

theorem mean_mul_left {X Y Z : Type} {K L : X → Y → ℝ} {P : Y → Z → ℝ}
    (hK : AbsBound K) (hL : AbsBound L) (hP : AbsBound P) :
    kerMul (mean K L) P = mean (kerMul K P) (kerMul L P) := by
  funext x z
  change (∑' y, ((K x y+L x y)/2)*P y z) = _
  have he (y : Y) : (K x y+L x y)/2*P y z = (K x y*P y z+L x y*P y z)/2 := by ring
  simp only [he,tsum_div_const,((hK.mul hP).1 x z).of_norm.tsum_add
    ((hL.mul hP).1 x z).of_norm,mean,kerMul]

theorem mean_transpose {X Y : Type} (K L : X → Y → ℝ) :
    kerT (mean K L) = mean (kerT K) (kerT L) := rfl

theorem signedPull_mean {X Y X' Y' : Type} (e : SignedEquiv X X') (f : SignedEquiv Y Y')
    (K L : X' → Y' → ℝ) :
    signedPull e f (mean K L) = mean (signedPull e f K) (signedPull e f L) := by
  funext x y
  simp only [signedPull,mean]
  ring

theorem mean_self {X Y : Type} (K : X → Y → ℝ) : mean K K = K := by
  funext x y
  simp only [mean]
  ring

/-- Algebraic properties needed for averaging an edge map. -/
structure MapEquations (H : Input A F c B) (K : EdgeOf Lattice → EdgeOf Lattice → ℝ) : Prop where
  absBound : AbsBound K
  first : kerMul (kerT K) (gradKer unitStep) = kerMul (gradKer unitStep) H.g.avg
  second : kerMul (kerMul K (edgeKer H.β')) (gradKer unitStep) =
    kerMul (kerMul (edgeKer H.β) (gradKer unitStep)) (H.g.pred H.C)

theorem MapEquations.mean {H : Input A F c B} (hc : 0 ≤ c)
    {K L : EdgeOf Lattice → EdgeOf Lattice → ℝ}
    (hK : MapEquations H K) (hL : MapEquations H L) : MapEquations H (mean K L) := by
  have hB := lift_abs hc H.lift'.bound
  have hD := ObsTorus.grad_abs
  refine ⟨mean_abs hK.absBound hL.absBound,?_,?_⟩
  · rw [mean_transpose,mean_mul_left hK.absBound.transpose hL.absBound.transpose hD,
      hK.first,hL.first,mean_self]
  · rw [mean_mul_left hK.absBound hL.absBound hB,
      mean_mul_left (hK.absBound.mul hB).2 (hL.absBound.mul hB).2 hD,
      hK.second,hL.second,mean_self]

end SigmaModel.ObsEdgeMap
