module

public import SigmaModel.Proofs.Stiff.Taylor.Geometry

/-! # The fine chart margin for RegularPotentialDifference (P2:L2681–2683). -/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor

namespace SigmaModel.RegularPotentialDifference

/-- The cutoff puts the fine spins inside the domain of the incoming energy, uniformly in the
fine coordinates and in the torus size. -/
theorem chart_threshold (d : ℕ) {B a : ℝ} (hB : 0 < B) (ha : 0 < a)
    (χ : PassProfile (1/32) (1/16)) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧
      ∀ (g : Grid), L₀ ≤ g.L → g.Legal → ∀ (D : ConditionalData g d), IsBump D.φ → D.trunc = χ →
        0 < D.tests.τ → D.tests.τ ≤ τ₀ → ∀ c : ℝ, D.Precision c B a →
        ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
        ∀ z : EuclidCoords g.X d, ∃ q : Config g.X (d+1), q ∈ chart D.tests.τ ∧
          ∀ x, (q x : Amb (d+1)) = D.q V E z x := by
  obtain ⟨S, _, hmom⟩ := CompactForce.radial_moment (a/2) (by positivity) 2
  let K : Consts :=
    { B := B
      a := a
      S := max 1 S
      r := 0
      χ := χ
      B_pos := hB
      a_pos := ha
      S_pos := le_max_left _ _
      r_nonneg := le_rfl
      r_le := by positivity
      r_le' := by norm_num
      moment := fun R _ x => (hmom R x).trans (le_max_right _ _) }
  let L₀ := max 10 ⌈48 * B * K.S⌉₊
  let A : ℝ := 16 + 128 * (B * K.S) + 128 * (B * K.S)^2
  have hS : 0 < K.S := zero_lt_one.trans_le K.S_pos
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨L₀, le_max_left _ _, A⁻¹, inv_pos.mpr hA, ?_⟩
  intro g hL hg D hφ hχ hτ hτ₀ c hprec V hV E hE z
  have hgrad : 48 * B * K.S ≤ g.L := by
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hL)
  have hsmall : D.tests.τ * A ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hτ₀ hA.le
    rwa [inv_mul_cancel₀ hA.ne'] at hm
  let G : Geo K d :=
    { g := g
      D := D
      V := V
      E := E
      legal := hg
      L10 := (le_max_left 10 _).trans hL
      grad := hgrad
      bump := hφ
      trunc := hχ
      τ_pos := hτ
      τ_small := hsmall
      sum_one := hprec.2.2.2.2.1
      pred := hprec.2.2.2.2.2
      chartV := hV
      frame := hE }
  let q : Config g.X (d+1) := fun x => ⟨D.q V E z x, by simpa using G.norm_q z x⟩
  have he : ∀ x, (q x : Amb (d+1)) = G.D.q G.V G.E z x := fun _ => rfl
  exact ⟨q, fun e => ((G.chart_and_means z q he).1 e).trans_le (by linarith), he⟩

end SigmaModel.RegularPotentialDifference
