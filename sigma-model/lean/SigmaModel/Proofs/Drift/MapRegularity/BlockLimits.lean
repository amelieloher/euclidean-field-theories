module

public import SigmaModel.Proofs.Drift.MapRegularity.PlaneScalarLimit
public import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
public import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Block coordinate limits of the input kernels, L2302 and L2343.

Fine projections of fixed block positions and offsets are exactly
the corresponding block coordinates on every compatible square.
-/

public section

open Filter Finset
open scoped Topology Matrix

namespace SigmaModel.DriftMapRegularity

theorem block_site_project {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : StepGrid} (hg : g.IsLawful) (P : Periods X) (Q : Periods Y)
    (hPQ : P.IsCoarse g Q) (x : Lattice) (k : g.block) :
    P.proj (g.mat *ᵥ x + k.val) = ObsEnergy.blockSiteEquiv hg hPQ (Q.proj x,k) := by
  rw [ObsEnergy.blockSiteEquiv_apply]
  have hz : Q.proj (x - Q.lift (Q.proj x)) = 0 := by simp [map_sub, Q.proj_lift]
  have hp := (hPQ _).mpr ⟨_, hz, rfl⟩
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at hp
  simp only [Periods.siteOf, map_add, hp]

theorem growing_coarse_square : Tendsto (fun s : ℕ => s + 3) atTop atTop :=
  tendsto_atTop_mono (fun s => by change s ≤ s + 3; omega) tendsto_id

theorem growing_fine_square (L : ℕ) [NeZero L] :
    Tendsto (fun s : ℕ => L * (s + 3)) atTop atTop := by
  apply tendsto_atTop_mono (f := fun s : ℕ => s+3) _ growing_coarse_square
  intro s
  exact Nat.le_mul_of_pos_left _ (NeZero.pos L)

theorem square_covariance_block_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag) {κ : Lattice → ℝ}
    (hκ : Summable (fun z => ‖κ z‖)) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C) {a M : ℝ} (ha : 0 < a) (_hM : 0 ≤ M)
    (hb : ∀ x y, |C x y| ≤ M * Real.exp (-a * euclNorm (y-x))) (x y : Lattice)
    (k l : (ordinaryGrid φ L).block) :
    let g := ordinaryGrid φ L
    Tendsto (fun s : ℕ =>
      let P := Periods.square (L*(s+3)) (L*(s+3))
      let Q := Periods.square (s+3) (s+3)
      let hPQ := ObsFold.square_coarse φ L (s+3)
      let CF := ((Matrix.of (foldKernel P.lift P.proj (convKer κ)) +
        (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q)⁻¹ :
          Matrix (Site (L*(s+3)) (L*(s+3))) (Site (L*(s+3)) (L*(s+3))) ℝ)
      CF (ObsEnergy.blockSiteEquiv hg.lawful hPQ (Q.proj x,k))
        (ObsEnergy.blockSiteEquiv hg.lawful hPQ (Q.proj y,l))) atTop
      (𝓝 (C (g.mat *ᵥ x + k.val) (g.mat *ᵥ y + l.val))) := by
  intro g
  let x' := g.mat *ᵥ x + k.val
  let y' := g.mat *ᵥ y + l.val
  have hs : Summable (fun z => |C x' z|) :=
    (((Equiv.subRight x').summable_iff.mpr (summable_exp_lattice ha)).mul_left M).of_nonneg_of_le
      (fun _ => abs_nonneg _) (hb x')
  have H := growing_covariance_fold (fun s => L*(s+3)) (growing_fine_square L) x' y' hs
    (fun s a z h => by
      obtain ⟨b, _, rfl⟩ := (ObsFold.square_coarse φ L (s+3) a).mp h
      exact covariance_invariant hg hκ hC b x' z)
  refine H.congr fun s => ?_
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let Q := Periods.square (s+3) (s+3)
  let hPQ := ObsFold.square_coarse φ L (s+3)
  obtain ⟨_, hfold, _⟩ := covariance_fold hg hκ hC P Q hPQ
  change foldKernel P.lift P.proj C (P.proj x') (P.proj y') = _
  rw [block_site_project hg.lawful P Q hPQ x k,
    block_site_project hg.lawful P Q hPQ y l, ← hfold]
  rfl

theorem square_tensor_block_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag)
    {d m : ℕ} {h : ℝ} (hh : 0 < h) {T : DriftTensor d Lattice (m+1)} (hT : IsDriftTensor h T)
    (z : Fin (m+1) → Lattice) (b : Fin (m+1) → (ordinaryGrid φ L).block)
    (w : Fin (m+1) → Amb d) :
    let g := ordinaryGrid φ L
    Tendsto (fun s : ℕ =>
      let P := Periods.square (L*(s+3)) (L*(s+3))
      let Q := Periods.square (s+3) (s+3)
      let hPQ := ObsFold.square_coarse φ L (s+3)
      driftFoldTensor P T (fun i => ObsEnergy.blockSiteEquiv hg.lawful hPQ
        (Q.proj (z i), b i)) w) atTop
      (𝓝 (T (fun i => g.mat *ᵥ z i + (b i).val) w)) := by
  intro g
  let I : Fin (m+1) → Lattice := fun i => g.mat *ᵥ z i + (b i).val
  have hs := summable_anchored (n := m) hh hT w
    (Fin.cons (α := fun _ : Fin (m+1) => Lattice) (I 0)) 0 (I 0) Fin.succ
    (fun _ => rfl) (fun _ _ => rfl)
  refine (tendsto_square_tensor_fold (fun s => L*(s+3)) (growing_fine_square L)
    T hT.2.2 I w hs).congr fun s => ?_
  congr 1
  funext i
  exact block_site_project hg.lawful _ _ (ObsFold.square_coarse φ L (s+3)) (z i) (b i)

theorem square_prediction_block_limit {φ : ℝ → ℝ} {L : ℕ} [NeZero L]
    {Ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular Ag) {κ : Lattice → ℝ}
    (hκ : Summable (fun z => ‖κ z‖)) {C : Lattice → Lattice → ℝ}
    (hC : (ordinaryGrid φ L).IsCovariance κ C) {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M)
    (hb : ∀ x y, |C x y| ≤ M * Real.exp (-a * euclNorm (y-x))) (x y : Lattice)
    (k : (ordinaryGrid φ L).block) :
    let g := ordinaryGrid φ L
    Tendsto (fun s : ℕ =>
      let P := Periods.square (L*(s+3)) (L*(s+3))
      let Q := Periods.square (s+3) (s+3)
      let hPQ := ObsFold.square_coarse φ L (s+3)
      let CF := ((Matrix.of (foldKernel P.lift P.proj (convKer κ)) +
        (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q)⁻¹ :
          Matrix (Site (L*(s+3)) (L*(s+3))) (Site (L*(s+3)) (L*(s+3))) ℝ)
      (CF * (driftAverageMatrix g P Q)ᵀ)
        (ObsEnergy.blockSiteEquiv hg.lawful hPQ (Q.proj x,k)) (Q.proj y)) atTop
      (𝓝 (∑ l : g.block, g.weight l * C (g.mat *ᵥ x + k.val) (g.mat *ᵥ y + l.val))) := by
  intro g
  refine (tendsto_finsetSum (univ : Finset g.block) fun l _ =>
    Tendsto.const_mul (g.weight l) (square_covariance_block_limit hg hκ hC ha hM hb x y k l)).congr
      fun s => ?_
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let Q := Periods.square (s+3) (s+3)
  let hPQ := ObsFold.square_coarse φ L (s+3)
  let CF : Matrix (Site (L*(s+3)) (L*(s+3))) (Site (L*(s+3)) (L*(s+3))) ℝ :=
    (Matrix.of (foldKernel P.lift P.proj (convKer κ)) +
      (driftAverageMatrix g P Q)ᵀ * driftAverageMatrix g P Q)⁻¹
  let x₀ := ObsEnergy.blockSiteEquiv hg.lawful hPQ (Q.proj x,k)
  exact (prediction_block_sum hg.lawful P Q hPQ CF x₀ (Q.proj y)).symm

end SigmaModel.DriftMapRegularity

