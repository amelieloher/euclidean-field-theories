module

public import SigmaModel.Proofs.Step.WindowRetained.FormalBounds
public import SigmaModel.Proofs.Step.WindowRetained.PlaneRange
public import SigmaModel.Proofs.Step.LowExpansion.UniformInputs
public import SigmaModel.Proofs.Step.LowExpansion.CoefficientBounds
public import SigmaModel.Proofs.Exp.LargeStep.Closed.Margins

/-! Uniform short kernels and exponent coefficients at the same thresholds,
LowWindowRetainedBound, L2036–L2060. -/

public section

namespace SigmaModel.WindowRetained

open Classical LowExpansionAux LowKernelEstimates FormalBoundsEstimates FormalContraction

theorem exponent_coefficient_mono {n : ℕ} {X : StepData} {K K' : ℝ}
    (h : ExponentCoefficientBounds n X K) (hK : 1 ≤ K) (hle : K ≤ K') :
    ExponentCoefficientBounds n X K' := by
  refine ⟨fun Y j hj => norm_mono (h.norm Y j hj) hle,fun Y j hj => ?_⟩
  apply norm_mono (h.small Y j hj)
  exact mul_le_mul hle (Real.exp_le_exp.mpr (by
    have hi := inv_anti₀ (zero_lt_one.trans_le hK) hle
    nlinarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) X.M)]))
    (Real.exp_nonneg _) (zero_le_one.trans (hK.trans hle))

structure RetainedBasic (n : ℕ) (X₀ : StepData) (K : ℝ) : Prop where
  plane : PlaneInputs n X₀ K
  coefficient : ExponentCoefficientBounds n X₀ K
  formal : RetainedFormalData n K X₀
  short : X₀.shortO.SmallOn X₀.g Periods.plane Periods.plane K⁻¹ (2*K)
  range : ∀ x y, X₀.range < Periods.plane.dist x y →
    (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).prec x y = 0
  side : 1000 ≤ X₀.g.side
  chart : 1 ≤ X₀.Kc
  kinetic : |Real.sqrt X₀.S.c₀| ≤ 1
  symmetry : X₀.sym = Finset.univ ∨ X₀.sym = turnCodes

theorem RetainedBasic.mono {n : ℕ} {X : StepData} {K K' : ℝ}
    (h : RetainedBasic n X K) (hK : 1 ≤ K) (hle : K ≤ K') :
    RetainedBasic n X K' := by
  refine ⟨h.plane.mono hK hle,exponent_coefficient_mono h.coefficient hK hle,h.formal.mono hK
      hle,?_,
    h.range,h.side,h.chart,h.kinetic,h.symmetry⟩
  exact smallOn_bound_mono (smallOn_rate_mono h.short (inv_anti₀
    (zero_lt_one.trans_le hK) hle)) (by linarith)

theorem uniform_basic (n : ℕ) (Cl : StepClass) (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun _ K X => RetainedBasic n X K := by
  have hn' : 2 ≤ n := by omega
  have h₁ := Uniformly.and hn' (uniform_plane_inputs Margins.proof n Cl hn hCl)
    (uniform_exponent_coefficients n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h => h.mono hK hle)
    (fun _ _ _ _ _ _ _ hK hle h => exponent_coefficient_mono h hK hle)
  have h₂ := Uniformly.and hn' h₁ (uniform_retained_formal n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h => ⟨h.1.mono hK hle,exponent_coefficient_mono h.2 hK hle⟩)
    (fun _ _ _ _ _ _ _ hK hle h => h.mono hK hle)
  have h₃ := Uniformly.and hn' h₂ (short_bounds LowKernelRows.proof n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hle h =>
      ⟨⟨h.1.1.mono hK hle,exponent_coefficient_mono h.1.2 hK hle⟩,h.2.mono hK hle⟩)
    (fun _ _ _ _ _ _ _ hK hle h => ⟨h.1,smallOn_bound_mono
      (smallOn_rate_mono h.2 (inv_anti₀ (zero_lt_one.trans_le hK) hle)) (by linarith)⟩)
  have hprec : Uniformly n Cl fun _ _ X => ∀ x y, X.range < Periods.plane.dist x y →
      (X.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).prec x y = 0 :=
    Uniformly.mono hn' (PrecisionAt.proof n Cl hn hCl) fun _ K X _ _ h =>
      plane_precision_range X K (h Lattice Lattice Periods.plane Periods.plane
        (FormalContraction.plane_coarse X.g))
  have h₄ := Uniformly.and hn' h₃ hprec (fun _ _ _ _ _ _ _ hK hle h =>
    ⟨⟨⟨h.1.1.1.mono hK hle,exponent_coefficient_mono h.1.1.2 hK hle⟩,h.1.2.mono hK hle⟩,
      ⟨h.2.1,smallOn_bound_mono (smallOn_rate_mono h.2.2
        (inv_anti₀ (zero_lt_one.trans_le hK) hle)) (by linarith)⟩⟩)
    (by unfold IsMonotoneBound; intros; assumption)
  obtain ⟨m,L₀,P₀,h⟩ := h₄
  refine ⟨m,max L₀ 1000,P₀,fun L hL σ a => ?_⟩
  obtain ⟨W₀,hW₀,h⟩ := h L ((le_max_left _ _).trans hL) σ a
  refine ⟨W₀,hW₀,fun W hW => ?_⟩
  obtain ⟨K₀,hK₀,h⟩ := h W hW
  refine ⟨K₀,hK₀,fun Kc hKc => ?_⟩
  obtain ⟨K,hK,h⟩ := h Kc hKc
  refine ⟨K,hK,fun P hP => ?_⟩
  obtain ⟨H₀,h⟩ := h P hP
  refine ⟨H₀,fun H hH k hk X₀ hX => ?_⟩
  obtain ⟨⟨⟨⟨hP,hcoef⟩,hformal⟩,hshort⟩,hrange⟩ := h H hH k hk X₀ hX
  have hL' := (le_max_right L₀ 1000).trans hL
  have hside : 1000 ≤ X₀.g.side := by rcases hX.side with hs | hs <;> omega
  obtain ⟨ε,κ,V,hS,hreg,_⟩ := hX.kernels
  have hc₀ : X₀.S.c₀ = Cl.c₀ := by rw [hS]; rfl
  refine ⟨hP,hcoef,hformal,hshort.2,hrange,hside,?_,?_,hX.sym⟩
  · rw [hX.scaleK]
    exact hK₀.trans hKc
  · rw [hc₀,abs_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt hCl.c₀_lt.le

end SigmaModel.WindowRetained
