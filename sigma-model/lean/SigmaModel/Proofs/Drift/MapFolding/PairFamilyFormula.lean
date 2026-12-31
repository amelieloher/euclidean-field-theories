module

public import SigmaModel.Proofs.Drift.MapFolding.PairDiagram
public import SigmaModel.Proofs.Drift.MapFolding.MomentProjection
public import SigmaModel.Proofs.Drift.MapFolding.SumReindex
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The common lifted series of the differentiated centered pair

L2435–L2438. Reindex the second anchor by its displacement from
the first. The chosen cross covariance determines its plane lift.
-/

public section

open Finset MeasureTheory
open SigmaModel.Bg
open scoped Matrix

namespace SigmaModel.DriftMapFold

@[expose] noncomputable def pairOffsets {d n l m : ℕ} (g : StepGrid)
    (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
    (J' : Fin l → DriftVertexSlot d) (w : Fin m → Amb d) :
    DiagramOffsets (↥s.2.2.1.val.parts) (Fin m) Lattice :=
  slotDiagramOffsets (fun j => (pairNoiseLeft s J J' j).blockLocation g)
    (fun j => (pairNoiseRight s J J' j).blockLocation g)
    (fun i => (pairExternal s J J' w i).blockLocation g)

@[expose] noncomputable def pairLiftWeight {d n l m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (C K : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
    (J' : Fin l → DriftVertexSlot d) (w : Fin m → Amb d)
    (z : (↥s.2.2.1.val.parts → Lattice) × (Fin m → Lattice)) : ℝ :=
  (b J * b' J' * pairSpinWeight s J J') *
    ((∏ j, planeCovarianceEdge hg C (pairNoiseLeft s J J' j)
      (pairNoiseRight s J J' j) (z.1 j)) *
      ∏ i, planeExternalEdge hg K (pairExternal s J J' w i) (z.2 i))

open Classical in
theorem pair_sum_one_shape {d n l m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C K : Lattice → Lattice → ℝ)
    (hC : ∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y)
    (hK : ∀ a x y, K (g.mat *ᵥ a + x) (a + y) = K x y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
    (J' : Fin l → DriftVertexSlot d) (I : Fin m → Y) (w : Fin m → Amb d)
    (hC₁ : ∀ j, Summable fun z => |planeCovarianceEdge hg C
      (pairNoiseLeft s J J' j) (pairNoiseRight s J J' j) z|)
    (hK₁ : ∀ i, Summable fun z => |planeExternalEdge hg K (pairExternal s J J' w i) z|) :
    let D := pairOffsets g s J J' w
    D.torusDiagramSum Q (some (pairJoin s)) I (pairLiftWeight hg C K b b' s J J' w) =
      ∑ a : Y, ∑ t : Y, (b J * b' J' * pairSpinWeight s J J') *
        ((∏ j, finiteCovarianceEdge g P Q (foldKernel P.lift P.proj C) a t
          (pairNoiseLeft s J J' j) (pairNoiseRight s J J' j)) *
          ∏ i, finiteExternalEdge g P Q (foldKernel P.lift Q.proj K) a t
            (I i) (pairExternal s J J' w i)) := by
  classical
  intro D
  let b₀ := b J * b' J' * pairSpinWeight s J J'
  let f (z : (↥s.2.2.1.val.parts → Lattice) × (Fin m → Lattice)) :=
    (∏ j, planeCovarianceEdge hg C (pairNoiseLeft s J J' j)
      (pairNoiseRight s J J' j) (z.1 j)) *
      ∏ i, planeExternalEdge hg K (pairExternal s J J' w i) (z.2 i)
  have he := torus_normalized_diagram hg hPQ C K hC hK
    (pairNoiseLeft s J J') (pairNoiseRight s J J') (pairExternal s J J' w)
    (pair_orientation s J J') hC₁ hK₁ (some (pairJoin s)) I
  have hscale : D.torusDiagramSum Q (some (pairJoin s)) I
      (pairLiftWeight hg C K b b' s J J' w) =
      b₀ * D.torusDiagramSum Q (some (pairJoin s)) I f := by
    unfold DiagramOffsets.torusDiagramSum
    rw [Finset.mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    simp only [pairLiftWeight, f, b₀, mul_ite, mul_zero]
    split_ifs <;> rfl
  change D.torusDiagramSum Q (some (pairJoin s)) I f = _ at he
  rw [hscale, he]
  simp only [Option.some_ne_none, false_implies, ite_true, Finset.mul_sum, b₀]

open Classical in
theorem coefficient_pair_shape_sum {d n l m : ℕ} {X Y : Type}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (J : Fin n → (X ⊕ Y) × Fin d) (J' : Fin l → (X ⊕ Y) × Fin d)
    (K : X → Y → ℝ) (S : Matrix (X × Fin d) (X × Fin d) ℝ)
    (hS : S.PosSemidef) (fallback : X × Fin d) (I : Fin m → Y) (w : Fin m → Amb d) :
    let A : ActionMonomial d X Y := ⟨n, J, 1⟩
    let B : ActionMonomial d X Y := ⟨l, J', 1⟩
    driftDerivative (A.gaussianPairCovariance B K S) I w =
      ∑ s : ConnectedShape n l m, if s.1.val ⊆ A.noiseLeft B ∧
          s.2.1.val ⊆ A.noiseRight B ∧
          ((pairLeftLabels n l \ s.1.val) ∪ (pairRightLabels n l \ s.2.1.val)).card = m then
        (∏ b : s.2.2.1.val.parts,
          S (A.noisePair B fallback (connectedLeft s b))
            (A.noisePair B fallback (connectedRight s b))) *
          ∏ i, A.meanPair B K (s.2.2.2 i).val (Pi.single (I i) (w i))
      else 0 := by
  classical
  intro A B
  have he : A.gaussianPairCovariance B K S = A.maskedPairCovariance B K S fallback := by
    funext v
    simpa only [A, B, one_mul] using A.gaussianPairCovariance_eq_masked B K S fallback v
  refine (congrArg (fun f => driftDerivative f I w) he).trans ?_
  unfold driftDerivative
  let AL := pairLeftLabels n l
  let BL := pairRightLabels n l
  let N := A.noiseLeft B
  let M := A.noiseRight B
  have hN : N ⊆ AL := A.noiseLeft_subset B
  have hM : M ⊆ BL := A.noiseRight_subset B
  have hAB : Disjoint AL BL := A.pairSlots_disjoint B
  have hh := @masked_covariance_edge_products (Fin n ⊕ Fin l) (X × Fin d) (Y → Amb d)
    (pairLabelOrder n l) _ _ _ _ S hS AL BL N M hN hM hAB
    (A.noisePair B fallback) (A.meanPair B K) m (fun i => Pi.single (I i) (w i))
  change iteratedFDeriv ℝ m (A.maskedPairCovariance B K S fallback) 0
    (fun i => Pi.single (I i) (w i)) = _ at hh
  refine hh.trans ?_
  have hA : N.powerset = AL.powerset.filter (fun U => U ⊆ N) := by
    ext U
    simp only [mem_powerset, mem_filter]
    exact ⟨fun h => ⟨h.trans hN, h⟩, And.right⟩
  rw [hA, sum_filter, ← sum_coe_sort, Fintype.sum_sigma]
  refine sum_congr rfl fun U _ => ?_
  rw [Fintype.sum_sigma]
  by_cases hU : U.val ⊆ N
  · rw [ite_eq_left hU]
    have hB :
        M.powerset.filter (fun V => ((AL \ U.val) ∪ (BL \ V)).card = m) =
          BL.powerset.filter (fun V => V ⊆ M ∧ ((AL \ U.val) ∪ (BL \ V)).card = m) := by
      ext V
      simp only [mem_filter, mem_powerset]
      exact ⟨fun h => ⟨h.1.trans hM, h⟩, And.right⟩
    rw [hB, sum_filter, ← sum_coe_sort]
    refine sum_congr rfl fun V _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hV : V.val ⊆ M ∧ ((AL \ U.val) ∪ (BL \ V.val)).card = m
    · rw [ite_eq_left hV]
      have hcond : U.val ⊆ A.noiseLeft B ∧ V.val ⊆ A.noiseRight B ∧
          ((pairLeftLabels n l \ U.val) ∪ (pairRightLabels n l \ V.val)).card = m := ⟨hU, hV⟩
      simp only [ite_eq_left hcond, filter_filter]
      exact sum_subtype _ (fun π => by simp) _
    · rw [ite_eq_right hV]
      symm
      apply sum_eq_zero
      intro π _
      exact sum_eq_zero fun e _ => ite_eq_right (fun h => hV h.2)
  · rw [ite_eq_right hU]
    symm
    apply sum_eq_zero
    intro V _
    rw [Fintype.sum_prod_type]
    exact sum_eq_zero fun π _ => sum_eq_zero fun e _ => ite_eq_right (fun h => hU h.1)

open Classical in
theorem pair_family_formula {d n l m : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (P : Periods X) (Q : Periods Y) (hPQ : P.IsCoarse g Q)
    (C K : Lattice → Lattice → ℝ)
    (hC : ∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y)
    (hK : ∀ a x y, K (g.mat *ᵥ a + x) (a + y) = K x y)
    (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ)
    (hb : Summable fun J => |b J|) (hb' : Summable fun J => |b' J|)
    (I : Fin m → Y) (w : Fin m → Amb d) (fallback : X × Fin d)
    (hC₁ : ∀ (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
      (J' : Fin l → DriftVertexSlot d) j, Summable fun z => |planeCovarianceEdge hg C
      (pairNoiseLeft s J J' j) (pairNoiseRight s J J' j) z|)
    (hK₁ : ∀ (s : ConnectedShape n l m) (J : Fin n → DriftVertexSlot d)
      (J' : Fin l → DriftVertexSlot d) i,
      Summable fun z => |planeExternalEdge hg K (pairExternal s J J' w i) z|)
    (hS : let C' := foldKernel P.lift P.proj C
      (Matrix.of (fun x y : X × Fin d => if x.2 = y.2 then C' x.1 y.1 else 0)).PosSemidef) :
    let C' := foldKernel P.lift P.proj C
    let K' := foldKernel P.lift Q.proj K
    let S : Matrix (X × Fin d) (X × Fin d) ℝ :=
      fun x y => if x.2 = y.2 then C' x.1 y.1 else 0
    (∑ x, ∑ y, driftDerivative
      ((projectedVertex g P Q b x).gaussianPairCovariance
        (projectedVertex g P Q b' y) K' S) I w) =
      ∑ s : ConnectedShape n l m, ∑' J : (Fin n → DriftVertexSlot d) ×
          (Fin l → DriftVertexSlot d),
        (pairOffsets g s J.1 J.2 w).torusDiagramSum Q (some (pairJoin s)) I
          (pairLiftWeight hg C K b b' s J.1 J.2 w) := by
  classical
  intro C' K' S
  rw [projected_pair_jet g P Q b b' hb hb' K' S hS fallback I w]
  let V (J : Fin n → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨n, J, 1⟩
  let V' (J : Fin l → (X ⊕ Y) × Fin d) : ActionMonomial d X Y := ⟨l, J, 1⟩
  let F (s : ConnectedShape n l m) (J : Fin n → (X ⊕ Y) × Fin d)
      (J' : Fin l → (X ⊕ Y) × Fin d) : ℝ :=
    if s.1.val ⊆ (V J).noiseLeft (V' J') ∧ s.2.1.val ⊆ (V J).noiseRight (V' J') ∧
        ((pairLeftLabels n l \ s.1.val) ∪ (pairRightLabels n l \ s.2.1.val)).card = m then
      (∏ j : s.2.2.1.val.parts, S ((V J).noisePair (V' J') fallback (connectedLeft s j))
        ((V J).noisePair (V' J') fallback (connectedRight s j))) *
      ∏ i, (V J).meanPair (V' J') K' (s.2.2.2 i).val (Pi.single (I i) (w i))
    else 0
  have he (J : Fin n → (X ⊕ Y) × Fin d) (J' : Fin l → (X ⊕ Y) × Fin d) :
      driftDerivative ((V J).gaussianPairCovariance (V' J') K' S) I w = ∑ s, F s J J' :=
    coefficient_pair_shape_sum J J' K' S hS fallback I w
  change (∑ a : Y, ∑ a' : Y, ∑' J, ∑' J', (b J * b' J') *
    driftDerivative ((V (projectedSlot g P Q a ∘ J)).gaussianPairCovariance
      (V' (projectedSlot g P Q a' ∘ J')) K' S) I w) = _
  simp_rw [he]
  let U := (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d)
  let b₀ (J : U) := b J.1 * b' J.2
  have hb₀ : Summable (fun J => |b₀ J|) := by
    simp only [b₀, abs_mul]
    exact hb.mul_of_nonneg hb' (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  let p (a a' : Y) (J : U) :=
    (projectedSlot g P Q a ∘ J.1, projectedSlot g P Q a' ∘ J.2)
  let H (s : ConnectedShape n l m) (a a' : Y) (J : U) :=
    b₀ J * F s (p a a' J).1 (p a a' J).2
  have hsum (s : ConnectedShape n l m) (a a' : Y) : Summable (H s a a') :=
    finite_projection_summable (p a a') hb₀ (fun V => F s V.1 V.2)
  have hmove (a a' : Y) :
      (∑' J, ∑' J', (b J * b' J') *
        ∑ s, F s (projectedSlot g P Q a ∘ J) (projectedSlot g P Q a' ∘ J')) =
        ∑ s, ∑' J : U, H s a a' J := by
    rw [finite_sum_vertex_pairs_comm _ _ b b' hb hb' F]
    exact sum_congr rfl fun s _ => (hsum s a a').tsum_prod.symm
  simp_rw [hmove]
  calc
    _ = ∑ a : Y, ∑ s : ConnectedShape n l m, ∑ a' : Y, ∑' J, H s a a' J := by
      exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ s : ConnectedShape n l m, ∑ a : Y, ∑ a' : Y, ∑' J, H s a a' J := sum_comm
    _ = ∑ s : ConnectedShape n l m, ∑' J : U, ∑ a : Y, ∑ a' : Y, H s a a' J := by
      refine sum_congr rfl fun s _ => ?_
      simp_rw [← Summable.tsum_finsetSum (fun a' _ => hsum s _ a')]
      rw [← Summable.tsum_finsetSum (fun a _ =>
        (hasSum_sum (s := Finset.univ) fun a' _ => (hsum s a a').hasSum).summable)]
    _ = _ := by
      refine sum_congr rfl fun s _ => tsum_congr fun J => ?_
      rw [pair_sum_one_shape hg P Q hPQ C K hC hK b b' s J.1 J.2 I w
        (hC₁ s J.1 J.2) (hK₁ s J.1 J.2)]
      refine sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp (Equiv.addLeft a) (fun a' => H s a a' J)]
      refine sum_congr rfl fun t _ => ?_
      have he := pair_shape_product g P Q C' K' s J.1 J.2 a t I w fallback
      change b₀ J * F s (projectedSlot g P Q a ∘ J.1)
        (projectedSlot g P Q (a + t) ∘ J.2) = _
      change F s (projectedSlot g P Q a ∘ J.1)
        (projectedSlot g P Q (a + t) ∘ J.2) = _ at he
      rw [he]
      unfold b₀
      ring

end SigmaModel.DriftMapFold
