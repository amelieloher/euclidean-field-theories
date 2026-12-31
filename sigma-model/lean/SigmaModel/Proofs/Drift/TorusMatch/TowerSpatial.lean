module

public import SigmaModel.Proofs.Drift.TorusMatch.SpatialDerivative
import SigmaModel.Proofs.Step.Orders.Proof
import SigmaModel.Proofs.Step.LowKernels.Orders
import all SigmaModel.Proofs.Step.LowKernels.Orders
import SigmaModel.Proofs.Step.FormalContraction.ScaleBounds
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Spatial estimate for the two exact regular-step cumulants of the tower,
L2238–L2240
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical FormalContraction LowKernelEstimates

private theorem pad_norm {d : ℕ} (v : Amb d) :
    ‖(WithLp.toLp 2 (Fin.cons 0 (fun i => v i)) : Amb (d+1))‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (_root_.norm_nonneg _) (_root_.norm_nonneg _)]
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp

private theorem pad_tangent {d : ℕ} (v : Amb d) :
    inner ℝ (EuclideanSpace.single 0 1 : Amb (d+1))
      (WithLp.toLp 2 (Fin.cons 0 (fun i => v i))) = 0 := by
  simp [PiLp.inner_apply]

/-- The full spatial value estimate in the ordinary common chart. -/
theorem tower_spatial_match (d : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (hL : 8 ≤ L) (𝒞 : StepClass) (h : ℝ) (hh : 0 < h)
    (σ : ℕ → ℕ → ℝ) (K : ℝ) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (hv : 𝒞.IsValid) (hg : (ordinaryGrid φ L).IsRegular 𝒞.A) :
    ∃ E a : ℝ, 0 < E ∧ 0 < a ∧
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ)
        (C₀ : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
      𝒯.n = d+1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C₀ ε → (∀ i, CoefBound (𝒯.poly i) σ K) →
      ∀ i (s : ℕ) [NeZero s], 3 ≤ s → ∀ y : Lattice,
      let P := Periods.square s s
      let I := 𝒯.input i (𝒯.poly i) Periods.plane Periods.plane
      let J := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
      ∀ v : Site s s → Amb d, ‖v‖ ≤ 1 →
        |driftEvalFormalOuter (I.second y) (v ∘ P.proj) -
          driftEvalFormalOuter (J.second (P.proj y)) v| ≤ E*Real.exp (-a*s) ∧
        |driftEvalFormalOuter (I.fourth y) (v ∘ P.proj) -
          driftEvalFormalOuter (J.fourth (P.proj y)) v| ≤ E*Real.exp (-a*s) := by
  let N := max K 0
  have hN : 0 ≤ N := le_max_right _ _
  have hσ' (p : ℕ × ℕ) (hp : p ∈ polyOrders) : 2*h ≤ positiveRates σ p := by
    simpa [positiveRates,show 0 < σ p.1 p.2 by linarith [hσ p hp]] using hσ p hp
  obtain ⟨E,a,hE,ha,hcmp⟩ := spatial_cumulant_match 𝒞 hv φ L hL hg (d+1)
    Finset.univ Finset.univ_nonempty h N hh hN (positiveRates σ) hσ'
  refine ⟨E,a,hE,ha,?_⟩
  intro 𝒯 κ C₀ ε hn hg' hs' hreg hbox i s _ hs y
  dsimp only
  intro v hV
  let P := Periods.square s s
  let T := Periods.square (L*s) (L*s)
  let e : Amb (d+1) := EuclideanSpace.single 0 1
  let w (x : Site s s) : Amb (d+1) := WithLp.toLp 2 (Fin.cons 0 (fun j => v x j))
  have hw (x : Site s s) : ‖w x‖ ≤ 1 := by
    rw [pad_norm]
    exact (norm_le_pi_norm v x).trans hV
  have he : ‖e‖ = 1 := by simp [e]
  have hO := hreg.adapted i
  rw [hg',hs'] at hO
  have hB := box_mono (coef_inBox (hbox i)) (fun _ _ => le_max_left K 0)
  have hcmp' := hcmp (𝒯.ops i) (κ i) (C₀ i) (ε i) (ε (i+1)) hO (𝒯.poly i) hB
    s hs y e he w (fun x => pad_tangent (v x)) hw
  have hOrd := FormalOrders.proof 𝒞 (ordinaryGrid φ L) (𝒯.ops i) Finset.univ (κ i)
    (C₀ i) (ε i) (ε (i+1)) hO (d+1) (𝒯.poly i) (positiveRates σ) N
    (positiveRates_pos σ) hB
  have hi := hOrd Lattice Lattice Periods.plane Periods.plane
    (plane_coarse (ordinaryGrid φ L)) y
  have hj := hOrd _ _ T P (ObsFold.square_coarse φ L s) (P.proj y)
  have hb₂ := hcmp' 2 (by decide)
  have hb₄ := hcmp' 4 (by decide)
  rw [hi.2.2.2.2.2.1,hj.2.2.2.2.2.1] at hb₂
  rw [hi.2.2.2.2.2.2.1,hj.2.2.2.2.2.2.1] at hb₄
  simp only [FormalTower.input,hn,hg',hs',hreg.c₀_eq,driftEvalFormalOuter]
  exact ⟨hb₂,hb₄⟩

end SigmaModel.DriftTorusMatch
