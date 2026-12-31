module

public import SigmaModel.Proofs.Drift.VertexFamilies.Pushforward
public import SigmaModel.Proofs.Drift.MapFolding.VertexFold
public import SigmaModel.Proofs.Drift.MapFolding.FoldEstimate
import SigmaModel.Proofs.Drift.MapFolding.TensorSlots
import SigmaModel.Proofs.Obs.Energy.BlockSites

/-!
# Tensor vertices with exposed fine-slot labels for DriftMapFolding.Stmt

Adapted from the same sigma-model repository, file
`SigmaModel/Proofs/Drift/VertexFamilies/Tensor.lean`.


L1943, L1960–1962 and L2252–2263. The first occurrence determines a
block digit, and each remaining occurrence has an unrestricted fine displacement.
-/

@[expose] public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapFold.CoarseTensor

open SigmaModel.DriftVertices

abbrev CoarseTensorIndex (g : StepGrid) (d n : ℕ) :=
  (Fin (n + 1) → Fin d) × (g.block × (Fin n → Lattice))

def coarseTensorSlots {g : StepGrid} {d n : ℕ} (p : CoarseTensorIndex g d n) :
    Fin (n + 1) → DriftVertexSlot d :=
  fun j => .inl (p.2.1.val +
    Fin.cons (α := fun _ : Fin (n + 1) => Lattice) 0 p.2.2 j, p.1 j)

noncomputable def coarseTensorCoeff {g : StepGrid} {d n : ℕ}
    (T : DriftTensor d Lattice (n + 1)) (a : ℝ) (p : CoarseTensorIndex g d n) : ℝ :=
  a * T (Fin.cons 0 p.2.2) (fun i => EuclideanSpace.single (p.1 i) 1)

private theorem weight_coarseTensorSlots {g : StepGrid} {d n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (p : CoarseTensorIndex g d n) :
    vertexWeight c (coarseTensorSlots p) ≤
      Real.exp (c * (n + 1 : ℕ) * euclNorm p.2.1.val) *
        Real.exp (c * ∑ i, euclNorm (p.2.2 i)) := by
  unfold vertexWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  have hs : (∑ j : Fin (n + 1), euclNorm (driftVertexOffset (coarseTensorSlots p j))) ≤
      (n + 1 : ℕ) * euclNorm p.2.1.val + ∑ j, euclNorm (p.2.2 j) := by
    calc
      _ ≤ ∑ j : Fin (n + 1), (euclNorm p.2.1.val +
          euclNorm (Fin.cons (α := fun _ : Fin (n + 1) => Lattice) 0 p.2.2 j)) :=
        Finset.sum_le_sum fun j _ => ObsTorus.euclNorm_add_le _ _
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Fin.sum_univ_succ]
        simp [euclNorm]
  calc
    _ ≤ c * ((n + 1 : ℕ) * euclNorm p.2.1.val + ∑ j, euclNorm (p.2.2 j)) :=
      mul_le_mul_of_nonneg_left hs hc
    _ = _ := by ring

private theorem tensor_slice_bound {g : StepGrid} {d n : ℕ} {c h B : ℝ}
    (hc : 0 ≤ c) (hch : c * (n : ℝ) < h) (hB : 0 ≤ B)
    (T : DriftTensor d Lattice (n + 1))
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B)
    (a : ℝ) (b : Fin (n + 1) → Fin d) (k : g.block) :
    let q := (h - c * (n : ℝ)) / ((n : ℝ) + 1)
    let M := |a| * Real.exp (c * (n + 1 : ℕ) * euclNorm k.val)
    let f (z : Fin n → Lattice) :=
      |coarseTensorCoeff T a (b, k, z)| * vertexWeight c (coarseTensorSlots (b, k, z))
    Summable f ∧ (∑' z, f z) ≤ M * (B * ∑' z : Fin n → Lattice,
      ∏ i, Real.exp (-q * euclNorm (z i))) := by
  intro q M f
  have hT' : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B := by
    rw [show (fun x y : Lattice => euclNorm (x - y)) =
      (fun x y => euclNorm (y - x)) by
        funext x y; rw [← neg_sub, ObsTorus.euclNorm_neg]]
    exact hT
  have hw (i : Fin (n + 1)) : ‖EuclideanSpace.single (b i) (1 : ℝ)‖ ≤ 1 := by simp
  obtain ⟨hs, hsum⟩ := DriftMapFold.anchored_tensor_weighted_sum T hB hc hch hT' _ hw
  let F (z : Fin n → Lattice) :=
    |T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1)| *
      Real.exp (c * ∑ i, euclNorm (z i))
  change Summable F at hs
  change (∑' z, F z) ≤ _ at hsum
  have hf (z : Fin n → Lattice) : f z ≤ M * F z := by
    dsimp only [f, M, F, coarseTensorCoeff, Prod.fst, Prod.snd]
    rw [abs_mul]
    calc
      _ ≤ (|a| * |T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1)|) *
          (Real.exp (c * (n + 1 : ℕ) * euclNorm k.val) *
            Real.exp (c * ∑ i, euclNorm (z i))) :=
        mul_le_mul_of_nonneg_left (weight_coarseTensorSlots hc (b, k, z)) (by positivity)
      _ = _ := by ring
  have hs' := (hs.mul_left M).of_nonneg_of_le
    (fun z => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hf
  refine ⟨hs', (hs'.tsum_le_tsum hf (hs.mul_left M)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum (by dsimp [M]; positivity)

theorem coarse_tensor_weighted_fine {g : StepGrid} {d n : ℕ} {c h B : ℝ}
    (hc : 0 ≤ c) (hch : c * (n : ℝ) < h) (hB : 0 ≤ B) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : DriftTensor d Lattice (n + 1),
      driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B →
      Summable (fun p : CoarseTensorIndex g d n =>
        |coarseTensorCoeff T a p| * vertexWeight c (coarseTensorSlots p)) ∧
      (∑' p : CoarseTensorIndex g d n,
        |coarseTensorCoeff T a p| * vertexWeight c (coarseTensorSlots p)) ≤ C := by
  let q := (h - c * (n : ℝ)) / ((n : ℝ) + 1)
  let C₀ (k : g.block) := |a| * Real.exp (c * (n + 1 : ℕ) * euclNorm k.val) *
    (B * ∑' z : Fin n → Lattice, ∏ i, Real.exp (-q * euclNorm (z i)))
  refine ⟨∑ _ : Fin (n + 1) → Fin d, ∑ k : g.block, C₀ k, ?_, fun T hT => ?_⟩
  · dsimp [C₀]
    positivity
  let f (p : CoarseTensorIndex g d n) :=
    |coarseTensorCoeff T a p| * vertexWeight c (coarseTensorSlots p)
  have hf (p : CoarseTensorIndex g d n) : 0 ≤ f p :=
    mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hs (b : Fin (n + 1) → Fin d) (k : g.block) :
      Summable (fun z => f (b, k, z)) ∧ (∑' z, f (b, k, z)) ≤ C₀ k :=
    tensor_slice_bound hc hch hB T hT a b k
  have h₁ (b : Fin (n + 1) → Fin d) : Summable (fun p => f (b, p)) :=
    (summable_prod_of_nonneg (fun p => hf (b, p))).2
      ⟨fun k => (hs b k).1, (hasSum_fintype _).summable⟩
  have h₂ : Summable f :=
    (summable_prod_of_nonneg hf).2 ⟨h₁, (hasSum_fintype _).summable⟩
  refine ⟨h₂, ?_⟩
  rw [h₂.tsum_prod, tsum_fintype]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [(h₁ b).tsum_prod, tsum_fintype]
  exact Finset.sum_le_sum fun k _ => (hs b k).2

private theorem tensor_abs_slice {d n : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (T : DriftTensor d Lattice (n + 1))
    (hT : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B)
    (b : Fin (n + 1) → Fin d) :
    Summable (fun z : Fin n → Lattice =>
      |T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1)|) := by
  have hT' : driftTensorNorm (fun x y => euclNorm (x - y)) h T ≤ ENNReal.ofReal B := by
    rw [show (fun x y : Lattice => euclNorm (x - y)) =
      (fun x y => euclNorm (y - x)) by
        funext x y; rw [← neg_sub, ObsTorus.euclNorm_neg]]
    exact hT
  have hw (i : Fin (n + 1)) : ‖EuclideanSpace.single (b i) (1 : ℝ)‖ ≤ 1 := by simp
  have hr : (0 : ℝ) * (n : ℝ) < h := by simpa only [zero_mul] using hh
  have hs := (DriftMapFold.anchored_tensor_weighted_sum T hB le_rfl hr hT' _ hw).1
  simpa only [zero_mul, Real.exp_zero, mul_one] using hs

theorem coarse_tensor_family_eval {d n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    [AddCommGroup X] [AddCommGroup Y] {g : StepGrid} {P : Periods X} {Q : Periods Y}
    (hg : g.IsLawful) (hPQ : P.IsCoarse g Q) {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (T : DriftTensor d Lattice (n + 1)) (hT : IsDriftTensor h T)
    (hN : driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B)
    (a : ℝ) (ha : Summable fun p : CoarseTensorIndex g d n => |coarseTensorCoeff T a p|)
    (u : X → Amb d) (v : Y → Amb d) :
    familySum g P Q (pushCoefficients (coarseTensorSlots (g := g)) (coarseTensorCoeff T a)) u v =
      a * (driftFoldTensor P T).diag u := by
  classical
  rw [family_push g P Q coarseTensorSlots (coarseTensorCoeff T a) ha,
    DriftMapFold.tensor_diag_eq_slot_sum _ u
      (DriftMapFold.periodized_tensor_multilinear P hh T hT),
    Finset.sum_comm, Finset.mul_sum]
  have he (b : Fin (n + 1) → Fin d) :
      (∑ I : Fin (n + 1) → X,
        driftFoldTensor P T I (fun j => EuclideanSpace.single (b j) 1) *
          ∏ j, u (I j) (b j)) =
      ∑ y : Y, ∑ k : g.block, ∑' z : Fin n → Lattice,
        T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1) *
          slotProduct g P Q y (coarseTensorSlots (b, k, z)) u v := by
    let H (I : Fin (n + 1) → X) := ∏ j, u (I j) (b j)
    have hsum (x : X) : Summable (fun z : Fin n → Lattice =>
        T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1) *
          H (Fin.cons x (fun j => x + P.proj (z j)))) := by
      let M := ∑ I : Fin (n + 1) → X, |H I|
      have hb (I : Fin (n + 1) → X) : |H I| ≤ M :=
        Finset.single_le_sum (fun I _ => abs_nonneg (H I)) (Finset.mem_univ I)
      refine ((tensor_abs_slice hh hB T hN b).mul_right M).of_norm_bounded fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    change (∑ I, driftFoldTensor P T I _ * H I) = _
    rw [DriftMapFold.folded_vertex_sum P T hT.2.2 _ H hsum,
      ← (ObsEnergy.blockSiteEquiv hg hPQ).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => ?_
    refine tsum_congr fun z => congrArg (_ * ·) ?_
    have hsite : ObsEnergy.blockSiteEquiv hg hPQ (y, k) =
        P.proj (g.mat *ᵥ Q.lift y + k.val) := by
      rw [ObsEnergy.blockSiteEquiv_apply]
      rfl
    unfold H slotProduct coarseTensorSlots
    refine Finset.prod_congr rfl fun i _ => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero, add_zero, hsite, Sum.elim_inl]
    · simp only [Fin.cons_succ, hsite, Sum.elim_inl, add_assoc, map_add]
  simp_rw [he, Finset.mul_sum, ← tsum_mul_left, ← mul_assoc]
  have heval (y : Y) :
      (∑' p : CoarseTensorIndex g d n, coarseTensorCoeff T a p *
          slotProduct g P Q y (coarseTensorSlots p) u v) =
      ∑ b : Fin (n + 1) → Fin d, ∑ k : g.block, ∑' z : Fin n → Lattice,
        a * T (Fin.cons 0 z) (fun i => EuclideanSpace.single (b i) 1) *
          slotProduct g P Q y (coarseTensorSlots (b, k, z)) u v := by
    obtain ⟨M, hM⟩ := slotProduct_bounded (m := n + 1) g P Q y u v
    let f (p : CoarseTensorIndex g d n) := coarseTensorCoeff T a p *
          slotProduct g P Q y (coarseTensorSlots p) u v
    have hs : Summable f := (ha.mul_right M).of_norm_bounded fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    change (∑' p, f p) = _
    rw [hs.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [(hs.prod_factor b).tsum_prod, tsum_fintype]
    rfl
  simp_rw [heval]
  exact Finset.sum_comm

end SigmaModel.DriftMapFold.CoarseTensor
