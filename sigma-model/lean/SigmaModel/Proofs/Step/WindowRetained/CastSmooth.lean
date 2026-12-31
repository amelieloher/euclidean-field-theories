module

public import SigmaModel.Proofs.Step.Contraction.JetSums

/-! Real embedding preserves all tested rotation jets, L2008–L2048. -/

public section

namespace SigmaModel.WindowRetained

/-- A real-valued smooth jet estimate has exactly the same budget in any
real or complex scalar field. -/
theorem smoothLe_ofReal {𝕜 G : Type} [RCLike 𝕜] [AddCommGroup G]
    {n r : ℕ} {T : Periods G} {u : ℝ} {o : G} {E : Finset (EdgeOf G)}
    {f : Config G n → ℝ} {N : ℝ} (h : T.SmoothLe r u o E f N) :
    T.SmoothLe r u o E (fun V => (f V : 𝕜)) N := by
  let L : ℝ →ₗᵢ[ℝ] 𝕜 := RCLike.ofRealLI
  refine ⟨fun V hV m A => L.toContinuousLinearMap.contDiff.contDiffAt.comp 0
    (h.1 V hV m A),?_⟩
  obtain ⟨b,hb,hj⟩ := h.2
  refine ⟨b,hb,?_⟩
  intro j hj' V hV A hA
  change ‖iteratedFDeriv ℝ j (L.toContinuousLinearMap ∘
    fun t => f (rotateSpins A t V)) 0 (fun i => Pi.single i 1)‖ ≤ b j
  rw [L.toContinuousLinearMap.iteratedFDeriv_comp_left (h.1 V hV j A)
    (by exact_mod_cast hj')]
  change ‖L (iteratedFDeriv ℝ j (fun t => f (rotateSpins A t V)) 0
    (fun i => Pi.single i 1))‖ ≤ b j
  rw [L.norm_map]
  exact hj j hj' V hV A hA

end SigmaModel.WindowRetained
