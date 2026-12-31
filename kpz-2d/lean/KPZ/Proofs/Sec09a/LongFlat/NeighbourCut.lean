module

public import KPZ.Proofs.Sec09a.LongFlat.MeshTelescope
import KPZ.Proofs.Sec09a.LongFlat.NeighbourChain
import KPZ.Proofs.Foundations.Locality.Series

/-!
# Information at a fixed neighbouring cut

The three left reveals and four right reveals of
Step 6 of the proof of Lemma 9.13.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace KPZ.LongFlat

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {ξ : NoiseSpace ⊤ → Ω → ℝ}

theorem pathNoise_le (hξ : IsWhiteNoise ⊤ ξ P) (S : Set (ℝ × Plane)) :
    pathNoiseSigma ξ S ≤ Prod.instMeasurableSpace :=
  (MeasurableSpace.comap_mono (g := Prod.fst) (Foundations.Regional.noiseSigma_le hξ)).trans measurable_fst.comap_le

omit [MeasurableSpace Ω] in
private theorem pathSlab_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    pathNoiseSigma ξ (timeSlab a b) ≤ pathNoiseSigma ξ (timeSlab c d) :=
  MeasurableSpace.comap_mono (Foundations.Regional.noiseSigma_mono (Set.prod_mono (Set.Icc_subset_Icc ha hb) Subset.rfl))

variable (Q : Measure (Ω × Path)) [IsProbabilityMeasure Q]

theorem pastCutInformation (hξ : IsWhiteNoise ⊤ ξ P) (k u : ℕ) (fine coarse : ℤ) :
    let j := k - u
    let A := pathNoiseSigma ξ (timeSlab (j : ℝ) k)
    let G := pathNoiseSigma ξ (timeSlab 0 j)
    let B := pathNoiseSigma ξ (timeSlab 0 k)
    condMutualInfo Q (fun p => ((cutIndex j coarse p, cutIndex k coarse p), cutIndex k fine p)) A G ≤
    condMutualInfo Q (fun p => (cutIndex j coarse p, cutIndex k coarse p)) A G +
    meshResidual Q B k fine coarse +
    discreteEntropy Q (fun p => cutIndex j coarse p - cutIndex k coarse p) := by
  intro j A G B
  have hj : j ≤ k := Nat.sub_le _ _
  have hB : B ≤ Prod.instMeasurableSpace := pathNoise_le hξ _
  have hA : A ≤ B := pathSlab_mono (Nat.cast_nonneg _) le_rfl
  have hG : G ≤ B := pathSlab_mono le_rfl (Nat.cast_le.2 hj)
  have hX := measurable_cutIndex (Ω := Ω) k coarse
  have hY := measurable_cutIndex (Ω := Ω) k fine
  have hW := measurable_cutIndex (Ω := Ω) j coarse
  have hpair := hW.prodMk hX
  have hmap := condInfoMap (μ := Q) (A := A) (G := G) (hX.prodMk (hY.prodMk hW))
    (fun p => ((p.2.2, p.1), p.2.1)) (hA.trans hB) (hG.trans hB)
  have hcoarse := condInfoMap (μ := Q) (A := A) (G := G) hpair Prod.snd
    (hA.trans hB) (hG.trans hB)
  have htri := neighbourTripleInfo (μ := Q) hX hY hW (hW.sub hX) hB hA hG
  calc
    _ ≤ condMutualInfo Q (fun p => (cutIndex k coarse p, cutIndex k fine p, cutIndex j coarse p)) A G := hmap
    _ ≤ _ := htri.trans (add_le_add (add_le_add hcoarse le_rfl) le_rfl)

theorem futureCutInformation (hξ : IsWhiteNoise ⊤ ξ P) (N k s u : ℕ) (hN : k + s + u ≤ N)
    (fine coarse : ℤ) :
    let j := k + s
    let l := j + u
    let A := pathNoiseSigma ξ (timeSlab (j : ℝ) l)
    let G := pathNoiseSigma ξ (timeSlab l N)
    let B := pathNoiseSigma ξ (timeSlab j N)
    condMutualInfo Q (fun p => (((cutIndex j coarse p, cutIndex l coarse p), cutIndex j fine p),
      cutIndex k fine p - cutIndex j fine p)) A G ≤
    condMutualInfo Q (fun p => (cutIndex j coarse p, cutIndex l coarse p)) A G +
    meshResidual Q B j fine coarse +
    discreteEntropy Q (fun p => cutIndex l coarse p - cutIndex j coarse p) +
    discreteEntropy Q (fun p => cutIndex k fine p - cutIndex j fine p) := by
  intro j l A G B
  have hj : j ≤ l := Nat.le_add_right _ _
  have hB : B ≤ Prod.instMeasurableSpace := pathNoise_le hξ _
  have hA : A ≤ B := pathSlab_mono le_rfl (Nat.cast_le.2 hN)
  have hG : G ≤ B := pathSlab_mono (Nat.cast_le.2 hj) le_rfl
  have hX := measurable_cutIndex (Ω := Ω) j coarse
  have hY := measurable_cutIndex (Ω := Ω) j fine
  have hW := measurable_cutIndex (Ω := Ω) l coarse
  have hU := measurable_cutIndex (Ω := Ω) k fine
  have hpair := hX.prodMk hW
  have hmap := condInfoMap (μ := Q) (A := A) (G := G) (hX.prodMk (hY.prodMk hW))
    (fun p => ((p.1, p.2.2), p.2.1)) (hA.trans hB) (hG.trans hB)
  have hcoarse := condInfoMap (μ := Q) (A := A) (G := G) hpair Prod.fst
    (hA.trans hB) (hG.trans hB)
  have htri := neighbourTripleInfo (μ := Q) hX hY hW (hW.sub hX) hB hA hG
  have hfour := neighbourFourthInfo (μ := Q) (A := A) (G := G) (hpair.prodMk hY)
    (hU.sub hY) (hA.trans hB) (hG.trans hB)
  refine hfour.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ condMutualInfo Q (fun p => (cutIndex j coarse p, cutIndex j fine p, cutIndex l coarse p)) A G := hmap
    _ ≤ _ := htri.trans (add_le_add (add_le_add hcoarse le_rfl) le_rfl)

end KPZ.LongFlat
