module

public import SigmaModel.Proofs.Pin.ZeroSums.Bracket
public import SigmaModel.Proofs.Pin.ZeroSums.CoherentRead

/-! Physical source cancellation on the cut and uncut observation, L4528–L4531. -/

public section

namespace SigmaModel.PinZeroSums

open Bg Filter
open scoped Topology Matrix RealInnerProductSpace Matrix.Norms.Elementwise

noncomputable section

variable {G H : Type} [Fintype G] [Fintype H] {n : ℕ}

theorem cut_sums (hB : PinBracketConstants.Stmt) (U : LiftKernel G H n)
    (hU : LiftSmoothKernel U)
    (hE : ∀ q V,
      (∀ (a : Bg.RotPlane n → ℝ) x, (U q V *ᵥ fun y => a y.2) x = a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) B,
        U (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B = liftConj r (U q V *ᵥ B))
    (q : Config G n) (V : Config H n) (a b : Bg.RotPlane n) (Y Z : H)
    (x : LiftLabel G n) :
    (∑ u, pinSource U q V (.inr ((u,a),(Z,b))) x) = 0 ∧
    (∑ v, pinSource U q V (.inr ((Y,a),(v,b))) x) = 0 := by
  apply bracket_site_sums hB U q V
  · exact Eventually.of_forall fun p =>
      ⟨fun a => funext ((hE (p ∘ Sum.inl) (p ∘ Sum.inr)).1 a),
        (hE (p ∘ Sum.inl) (p ∘ Sum.inr)).2⟩
  · intro x a
    obtain ⟨F, hF, he⟩ := hU
    let R : (G ⊕ H → Amb n) → (G → Amb n) × (H → Amb n) :=
      fun v => (v ∘ Sum.inl, v ∘ Sum.inr)
    have hR : ContDiff ℝ (⊤ : ENat) R := by
      apply ContDiff.prodMk <;> apply contDiff_pi.mpr <;> intro j <;> exact contDiff_apply ℝ _ _
    let f := fun v => F (R v) x a
    have hf : ContDiff ℝ (⊤ : ENat) f := by
      exact ((contDiff_apply ℝ _ a).comp ((contDiff_apply ℝ _ x).comp hF)).comp hR
    exact ⟨f, hf.contDiffAt, Eventually.of_forall fun p =>
      congrArg (fun M => M x a) (he (p ∘ Sum.inl) (p ∘ Sum.inr))⟩

variable {L : ℕ} [NeZero L] (D : LiftStepData n L)

local notation "Fine" => TorusChain.Grp (liftAux L D.strength) 0
local notation "Coarse" => TorusChain.Grp (liftAux L D.strength) 1

/-- The uncut bracket has two zero marginals throughout the clipped chart. -/
theorem uncut_read_sums (hB : PinBracketConstants.Stmt)
    (hs : 1 ≤ Real.log D.strength) (hg : 0 < spinNoise D.strength)
    (hsmall : spinNoise D.strength * (2 * (Real.log D.strength ^ 3) ^ 20) < 1)
    (hE : ∀ (q : Config Fine n) (V : Config Coarse n),
      (∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n)) →
      (∀ a : Bg.RotPlane n → ℝ, D.uncut q V *ᵥ (fun Y => a Y.2) = fun x => a x.2) ∧
      ∀ (r : Amb n ≃ₗᵢ[ℝ] Amb n) B,
        D.uncut (rotConfig r q) (rotConfig r V) *ᵥ liftConj r B =
          liftConj r (D.uncut q V *ᵥ B))
    (hS : ∀ e x a (p : Config (Fine ⊕ Coarse) n),
      LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
      ∃ F : (Fine ⊕ Coarse → Amb n) → ℝ,
        ContDiffAt ℝ (⊤ : ENat) F (ambientConfig p) ∧
        ∀ᶠ v in 𝓝 p, F (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x a)
    (e : Sph n) (V : Config Coarse n) (hV : D.chart.IsCoherent e V)
    (z : LiftChart.Coord Fine n → ℝ)
    (a b : Bg.RotPlane n) (Y Z : Coarse) (x : LiftLabel Fine n) :
    (∑ u, pinSource D.uncut (D.chart.read V z) V (.inr ((u,a),(Z,b))) x) = 0 ∧
    (∑ v, pinSource D.uncut (D.chart.read V z) V (.inr ((Y,a),(v,b))) x) = 0 := by
  let q := D.chart.read V z
  let p := Sum.elim q V
  have hc := read_coherent D hs hg hsmall e V hV z
  have hh (x : Fine) : ∀ᶠ v in 𝓝 p,
      0 < inner ℝ (v (Sum.inr (D.chart.parent x)) : Amb n) (v (Sum.inl x) : Amb n) := by
    have h₁ (j : Fine ⊕ Coarse) : Continuous (fun v : Config (Fine ⊕ Coarse) n =>
        (v j : Amb n)) := continuous_subtype_val.comp (continuous_apply j)
    exact ((h₁ _).inner (h₁ _)).continuousAt.eventually (lt_mem_nhds (hc.2.1 x))
  apply bracket_site_sums hB D.uncut q V
  · filter_upwards [Filter.eventually_all.mpr hh] with v hv
    exact hE (v ∘ Sum.inl) (v ∘ Sum.inr) hv
  · intro x j
    apply hS e x j p
    simpa only [p, Sum.elim_comp_inl, Sum.elim_comp_inr] using hc

end

end SigmaModel.PinZeroSums
