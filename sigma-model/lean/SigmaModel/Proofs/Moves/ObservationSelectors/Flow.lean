module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Transport
public import SigmaModel.Proofs.Moves.InitialSelectors.Candidate

/-!
# The flow maps of CompactObservationSelectors
P2:L1541–1547, L1710–1714, L1722.

A projected flow acts sitewise on fine spins. The observation map over each block transports
the block mean and reverses when the fine flow is reversed.
-/

public section

namespace SigmaModel.CompactObservationSelectors

open SigmaModel.Compact SigmaModel.MovesInitialSelectors

noncomputable section

/-- A projected flow with one fixed cutoff on the fine lattice. -/
@[expose] def fineFlow {X : Type*} {n : ℕ} (hn : 3 ≤ n) (η : X → ℝ) (z : Sph n) (t : ℝ) :
    Config X n ≃ Config X n :=
  Equiv.piCongrRight fun x => flowSphere hn (η x * t) z

theorem fineFlow_apply {X : Type*} {n : ℕ} (hn : 3 ≤ n) (η : X → ℝ) (z : Sph n) (t : ℝ)
    (q : Config X n) (x : X) :
    fineFlow hn η z t q x = flowSphere hn (η x * t) z (q x) := rfl

theorem fineFlow_isProjected {X : Type*} {n : ℕ} (hn : 3 ≤ n) (η : X → ℝ) (z : Sph n)
    (q : Config X n) : IsProjectedPath η z q (fun t => fineFlow hn η z t q) := by
  intro t x
  change (fineFlow hn η z t q x : Amb n) = projectedFlow (η x) t z (q x)
  rw [fineFlow_apply, flowSphere_coe]
  exact (projectedFlow_scale (η x) t z (q x)).symm

theorem fineFlow_zero {X : Type*} {n : ℕ} (hn : 3 ≤ n) (η : X → ℝ) (z : Sph n) :
    fineFlow hn η z 0 = Equiv.refl _ := by
  ext1 q
  funext x
  rw [fineFlow_apply, mul_zero, flowSphere_zero]
  rfl

theorem fineFlow_neg {X : Type*} {n : ℕ} (hn : 3 ≤ n) (η : X → ℝ) (z : Sph n) (t : ℝ) :
    fineFlow hn η z (-t) = (fineFlow hn η z t).symm := by
  ext1 q
  funext x
  change flowSphere hn (η x * -t) z (q x) = (flowSphere hn (η x * t) z).symm (q x)
  rw [mul_neg, flowSphere_symm]

theorem fineFlow_fixed {X : Type*} {n : ℕ} (hn : 3 ≤ n) {η : X → ℝ} (z : Sph n) (t : ℝ)
    (q : Config X n) {x : X} (hx : η x = 0) : fineFlow hn η z t q x = q x := by
  rw [fineFlow_apply, hx, zero_mul, flowSphere_zero]
  rfl

variable {g : Grid} {n : ℕ}

/-- The simultaneous spin and observation flow of a fixed candidate. -/
@[expose] def observedFlow (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (z : Sph n) (t : ℝ) :
    (Config g.X n × Config g.Y n) ≃ (Config g.X n × Config g.Y n) :=
  M.lift φ (fineFlow hn η z t)

theorem observedFlow_zero (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (z : Sph n) :
    observedFlow M φ hn η z 0 = Equiv.refl _ := by
  rw [observedFlow, fineFlow_zero, M.lift_refl]

theorem observedFlow_neg (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (z : Sph n) (t : ℝ) :
    observedFlow M φ hn η z (-t) = (observedFlow M φ hn η z t).symm := by
  simp only [observedFlow, fineFlow_neg, M.lift_symm]

theorem observedFlow_blockwise (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (z : Sph n) (t : ℝ) :
    Blockwise g.index id (observedFlow M φ hn η z t) := by
  apply M.lift_blockwise
  intro q q' x h
  simp only [fineFlow_apply, h]

theorem observedFlow_rot (M : MeanTransport n) (φ : ℝ → ℝ) (hn : 3 ≤ n)
    (η : g.X → ℝ) (z : Sph n) (t : ℝ) (o : Amb n ≃ₗᵢ[ℝ] Amb n)
    (r : Config g.X n × Config g.Y n) :
    observedFlow M φ hn η (rotSpin o z) t (rotConfig o r.1, rotConfig o r.2) =
      let r' := observedFlow M φ hn η z t r
      (rotConfig o r'.1, rotConfig o r'.2) := by
  simp only [observedFlow, M.lift_apply]
  have hf : fineFlow hn η (rotSpin o z) t (rotConfig o r.1) =
      rotConfig o (fineFlow hn η z t r.1) := by
    funext x
    simp only [fineFlow_apply, rotConfig, flowSphere_rot]
  rw [hf, M.carry_rot]

theorem continuous_fineFlow {X : Type*} {α : Type*} [TopologicalSpace α] (hn : 3 ≤ n)
    (η : X → ℝ) {s : α → ℝ} {z : α → Sph n} {q : α → Config X n}
    (hs : Continuous s) (hz : Continuous z) (hq : Continuous q) :
    Continuous fun a => fineFlow hn η (z a) (s a) (q a) := by
  refine continuous_pi fun x => ?_
  simpa only [fineFlow_apply, Pi.mul_apply, Function.comp_apply] using
    continuous_flowSphere hn (continuous_const.mul hs : Continuous fun a => η x * s a) hz
      ((continuous_apply x).comp hq)

theorem continuous_observedFlow {α : Type*} [TopologicalSpace α] (M : MeanTransport n)
    (φ : ℝ → ℝ) (hn : 3 ≤ n) (η : g.X → ℝ) {s : α → ℝ} {z : α → Sph n}
    {r : α → Config g.X n × Config g.Y n} (hs : Continuous s) (hz : Continuous z)
    (hr : Continuous r) : Continuous fun a => observedFlow M φ hn η (z a) (s a) (r a) := by
  let f := fun a => fineFlow hn η (z a) (s a) (r a).1
  have hf : Continuous f := continuous_fineFlow hn η hs hz (continuous_fst.comp hr)
  have hmean (q : α → Config g.X n) (hq : Continuous q) (Y : g.Y) :
      Continuous fun a => g.mean φ (q a) Y := by
    unfold Grid.mean
    refine continuous_finsetSum _ fun x _ => ?_
    exact (continuous_subtype_val.comp ((continuous_apply x).comp hq)).const_smul (g.Q φ Y x)
  have hobs (Y : g.Y) : Continuous fun a =>
      M.carry φ (r a).1 (f a) (r a).2 Y := by
    refine (continuous_induced_rng.mpr ?_)
    change Continuous (fun a => (M.carry φ (r a).1 (f a) (r a).2 Y : Amb n))
    simp only [M.carry_apply, M.spin_coe]
    exact (M.smooth.continuous.comp
      ((hmean _ (continuous_fst.comp hr) Y).prodMk (hmean _ hf Y))).clm_apply
      (continuous_subtype_val.comp ((continuous_apply Y).comp (continuous_snd.comp hr)))
  simp only [observedFlow, M.lift_apply]
  exact hf.prodMk (continuous_pi hobs)

end
end SigmaModel.CompactObservationSelectors
