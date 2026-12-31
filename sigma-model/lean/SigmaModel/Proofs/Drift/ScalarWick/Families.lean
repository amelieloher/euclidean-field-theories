module

public import SigmaModel.Proofs.Drift.ScalarWick.Shapes
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.MapFolding.CoarseVertexFamilies

/-!
# Scalar expectations and centered pairs, L2257–2263 and L2238–2241.
The finite sums of projected vertices are the degree-zero Wick expansions.
-/

public section

open Finset MeasureTheory
open scoped Matrix
namespace SigmaModel.DriftScalarWick
open DriftMapFold Bg DriftVertices

noncomputable section

@[expose] def scalarMoment {d n L : ℕ} [NeZero L] (φ : ℝ → ℝ)
    (C : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (s : ℕ) [NeZero s] : ℝ :=
  let g := ordinaryGrid φ L
  let P := Periods.square (L*s) (L*s)
  let Q := Periods.square s s
  let S : Matrix (Site (L*s) (L*s) × Fin d) (Site (L*s) (L*s) × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0
  ∑ x, ∫ z, (projectedVertex g P Q b x).eval
    (fun y => WithLp.toLp 2 (fun i => z (y,i))) 0 ∂gaussianCoords 0 S

@[expose] def scalarPair {d n l L : ℕ} [NeZero L] (φ : ℝ → ℝ)
    (C : Lattice → Lattice → ℝ) (b : (Fin n → DriftVertexSlot d) → ℝ)
    (b' : (Fin l → DriftVertexSlot d) → ℝ) (s : ℕ) [NeZero s] : ℝ :=
  let g := ordinaryGrid φ L
  let P := Periods.square (L*s) (L*s)
  let Q := Periods.square s s
  let S : Matrix (Site (L*s) (L*s) × Fin d) (Site (L*s) (L*s) × Fin d) ℝ :=
    fun x y => if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0
  ∑ x, ∑ y, (projectedVertex g P Q b x).gaussianPairCovariance
    (projectedVertex g P Q b' y) 0 S 0

structure CovarianceData (g : StepGrid) (cs A : ℝ) (C : Lattice → Lattice → ℝ) : Prop where
  decay : ∀ x y, |C x y| ≤ A * (g.side : ℝ)^2 * Real.exp (-cs * euclNorm (x-y) / g.side)
  translate : ∀ a x y, C (g.mat *ᵥ a + x) (g.mat *ᵥ a + y) = C x y

private theorem edge_summable {g : StepGrid} (hg : g.IsLawful) {cs A : ℝ}
    (hc : 0 < cs) (hA : 0 ≤ A) {C : Lattice → Lattice → ℝ}
    (hC : CovarianceData g cs A C) (u v : DiagramEndpoint) :
    Summable fun z => |planeCovarianceEdge hg C u v z| :=
  ((summable_lattice_exp hc).mul_left _).of_nonneg_of_le
    (fun _ => abs_nonneg _) fun z => covariance_edge_bound hg hA hc.le C hC.decay u v z

open Classical in
theorem moment_area {d n L : ℕ} [NeZero L] (hn : n ≤ 6) (hd : 0 < d)
    {φ : ℝ → ℝ} {ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular ag)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9*c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ C : Lattice → Lattice → ℝ, CovarianceData (ordinaryGrid φ L) cs A C →
      (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square (L*s) (L*s)
        (Matrix.of (fun x y : Site (L*s) (L*s) × Fin d =>
          if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0)).PosSemidef) →
      ∀ b : (Fin n → DriftVertexSlot d) → ℝ,
      CoarseVertexBound (ordinaryGrid φ L) (128*c) B b →
      AreaLimit c H (fun s _ => scalarMoment (L := L) φ C b s) := by
  classical
  let g := ordinaryGrid φ L
  choose H hH hfold using fun p : MomentShape n 0 =>
    moment_shape_area (d := d) hn hg.lawful hc hcs hA hB p
  refine ⟨∑ p, H p, sum_nonneg fun p _ => hH p, fun C hC hPSD b hb => ?_⟩
  have h := AreaLimit.sum (fun p => hfold p C hC.decay b hb)
  have he (s : ℕ) [NeZero s] : scalarMoment (L := L) φ C b s =
      ∑ p : MomentShape n 0, ∑' J,
        (momentOffsets g p J 0).torusDiagramSum (Periods.square s s) none 0
          (momentLiftWeight hg.lawful C 0 b p J 0) := by
    let P := Periods.square (L*s) (L*s)
    let Q := Periods.square s s
    have hform := moment_family_formula hg.lawful P Q (ObsFold.square_coarse φ L s)
      C 0 hC.translate (by simp) b (coarse_abs_summable (by positivity) hb)
      (0 : Fin 0 → Site s s) 0 (0, ⟨0,hd⟩)
      (fun p J j => edge_summable hg.lawful (by linarith) hA hC _ _)
      (fun _ _ i => Fin.elim0 i) (hPSD s)
    simp only [driftDerivative, iteratedFDeriv_zero_apply] at hform
    have hu (z : Site (L*s) (L*s) × Fin d → ℝ) :
        ActionMonomial.gaussianField (foldKernel P.lift Q.proj 0) z (0 : Site s s → Amb d) =
          fun y => WithLp.toLp 2 (fun i => z (y,i)) := by
      funext y
      simp [ActionMonomial.gaussianField]
    simpa only [scalarMoment, hu] using hform
  obtain ⟨b₀, hb₀⟩ := h
  refine ⟨b₀, fun s _ => ?_⟩
  change |scalarMoment (L := L) φ C b s - _| ≤ _
  rw [he s]
  exact hb₀ s

open Classical in
theorem pair_area {d n l L : ℕ} [NeZero L] (hn : n+l ≤ 8) (hd : 0 < d)
    {φ : ℝ → ℝ} {ag : ℕ → ℝ} (hg : (ordinaryGrid φ L).IsRegular ag)
    {c cs A B : ℝ} (hc : 0 < c) (hcs : 9*c ≤ cs) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧
      ∀ C : Lattice → Lattice → ℝ, CovarianceData (ordinaryGrid φ L) cs A C →
      (∀ s : ℕ, ∀ [NeZero s], let P := Periods.square (L*s) (L*s)
        (Matrix.of (fun x y : Site (L*s) (L*s) × Fin d =>
          if x.2 = y.2 then foldKernel P.lift P.proj C x.1 y.1 else 0)).PosSemidef) →
      ∀ (b : (Fin n → DriftVertexSlot d) → ℝ) (b' : (Fin l → DriftVertexSlot d) → ℝ),
      CoarseVertexBound (ordinaryGrid φ L) (128*c) B b →
      CoarseVertexBound (ordinaryGrid φ L) (128*c) B b' →
      AreaLimit c H (fun s _ => scalarPair (L := L) φ C b b' s) := by
  classical
  let g := ordinaryGrid φ L
  choose H hH hfold using fun p : ConnectedShape n l 0 =>
    pair_shape_area (d := d) hn hg.lawful hc hcs hA hB p
  refine ⟨∑ p, H p, sum_nonneg fun p _ => hH p, fun C hC hPSD b b' hb hb' => ?_⟩
  have h := AreaLimit.sum (fun p => hfold p C hC.decay b b' hb hb')
  have he (s : ℕ) [NeZero s] : scalarPair (L := L) φ C b b' s =
      ∑ p : ConnectedShape n l 0, ∑' J : (Fin n → DriftVertexSlot d) × (Fin l → DriftVertexSlot d),
        (pairOffsets g p J.1 J.2 0).torusDiagramSum (Periods.square s s) (some (pairJoin p)) 0
          (pairLiftWeight hg.lawful C 0 b b' p J.1 J.2 0) := by
    let P := Periods.square (L*s) (L*s)
    let Q := Periods.square s s
    have hform := pair_family_formula hg.lawful P Q (ObsFold.square_coarse φ L s)
      C 0 hC.translate (by simp) b b' (coarse_abs_summable (by positivity) hb)
      (coarse_abs_summable (by positivity) hb') (0 : Fin 0 → Site s s) 0 (0, ⟨0,hd⟩)
      (fun p J J' j => edge_summable hg.lawful (by linarith) hA hC _ _)
      (fun _ _ _ i => Fin.elim0 i) (hPSD s)
    simp only [driftDerivative, iteratedFDeriv_zero_apply] at hform
    have hz : foldKernel P.lift Q.proj (0 : Lattice → Lattice → ℝ) = 0 := by
      funext x y
      simp [foldKernel]
    rw [hz] at hform
    exact hform
  obtain ⟨b₀, hb₀⟩ := h
  refine ⟨b₀, fun s _ => ?_⟩
  change |scalarPair (L := L) φ C b b' s - _| ≤ _
  rw [he s]
  exact hb₀ s

end
end SigmaModel.DriftScalarWick
