module

public import SigmaModel.Proofs.Drift.VertexFamilies.Tensor
public import SigmaModel.Proofs.Drift.VertexFamilies.Local
import SigmaModel.Proofs.Drift.FiniteSide.Grid
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# DriftVertexFamilies.Stmt

L1943, L1960–1962, L2231–2241 and L2252–2263. The two signed
action terms have common exponentially summable anchored slot families
for every compatible finite square quotient.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel

open DriftVertices

private theorem enlarge_bound {d m : ℕ} {c C D : ℝ}
    {b : (Fin m → DriftVertexSlot d) → ℝ}
    (h : WeightedBound c C b) (hCD : C ≤ D) : WeightedBound c D b :=
  ⟨h.1, h.2.trans hCD⟩

theorem DriftVertexFamilies.proof : DriftVertexFamilies.Stmt := by
  classical
  intro d hd φ hφ h hh L _ hL hdy B hB
  let g := ordinaryGrid φ L
  obtain ⟨Ag, hg⟩ := DriftFiniteSide.ordinary_grid_regular hφ hL
  have hg' : g.IsRegular Ag := hg
  let c := h / 10
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₄ : c * (3 : ℝ) < h := by dsimp [c]; linarith
  have hc₆ : c * (5 : ℝ) < h := by dsimp [c]; linarith
  obtain ⟨C₂, hC₂, b₂, hb₂, he₂⟩ := area_two_family hg'.lawful d hc.le
  obtain ⟨C₄a, hC₄a, b₄a, hb₄a, he₄a⟩ := area_four_family hg'.lawful d hc.le
  obtain ⟨C₄c, hC₄c, b₄c, hb₄c, he₄c⟩ := chart_family hg' d 4 hc.le
  obtain ⟨C₆c, hC₆c, b₆c, hb₆c, he₆c⟩ := chart_family hg' d 6 hc.le
  obtain ⟨C₄t, hC₄t, hs₄⟩ :=
    tensor_weighted (g := g) (d := d) (n := 3) hc.le hc₄ hB.le (1 / 24)
  obtain ⟨C₆t, hC₆t, hs₆⟩ :=
    tensor_weighted (g := g) (d := d) (n := 5) hc.le hc₆ hB.le (1 / 720)
  let C := 1 + C₂ + C₄a + C₄c + C₆c + C₄t + C₆t
  refine ⟨c, C, hc, by dsimp [C]; linarith, ?_⟩
  intro A hF hG hNF hNG
  obtain ⟨hsF, hsumF⟩ := hs₄ A.F hNF
  obtain ⟨hsG, hsumG⟩ := hs₆ A.G hNG
  let b₄t := pushCoefficients (tensorSlots (g := g)) (tensorCoeff A.F (1 / 24))
  let b₆t := pushCoefficients (tensorSlots (g := g)) (tensorCoeff A.G (1 / 720))
  have hb₄t : WeightedBound c C₄t b₄t :=
    enlarge_bound (push_weighted tensorSlots (tensorCoeff A.F (1 / 24))
      (vertexWeight c) (weight_one_le hc.le) hsF) hsumF
  have hb₆t : WeightedBound c C₆t b₆t :=
    enlarge_bound (push_weighted tensorSlots (tensorCoeff A.G (1 / 720))
      (vertexWeight c) (weight_one_le hc.le) hsG) hsumG
  have haF : Summable fun p : TensorIndex g d 3 => |tensorCoeff A.F (1 / 24) p| :=
    hsF.of_nonneg_of_le (fun _ => abs_nonneg _) fun p =>
      le_mul_of_one_le_right (abs_nonneg _) (weight_one_le hc.le (tensorSlots p))
  have haG : Summable fun p : TensorIndex g d 5 => |tensorCoeff A.G (1 / 720) p| :=
    hsG.of_nonneg_of_le (fun _ => abs_nonneg _) fun p =>
      le_mul_of_one_le_right (abs_nonneg _) (weight_one_le hc.le (tensorSlots p))
  let b₄ := fun J => b₄t J + b₄c J
  let b₆ := fun J => b₆t J + b₆c J
  have hb₄ : WeightedBound c C b₄ :=
    enlarge_bound (weighted_add hb₄t hb₄c) (by dsimp [C]; linarith)
  have hb₆ : WeightedBound c C b₆ :=
    enlarge_bound (weighted_add hb₆t hb₆c) (by dsimp [C]; linarith)
  refine ⟨b₂, b₄, b₄a, b₆, enlarge_bound hb₂ (by dsimp [C]; linarith),
    hb₄, enlarge_bound hb₄a (by dsimp [C]; linarith), hb₆, ?_⟩
  intro s _ hs
  let P := Periods.square (L * s) (L * s)
  let Q := Periods.square s s
  have hPQ : P.IsCoarse g Q := ObsFold.square_coarse φ L s
  dsimp only
  intro u v
  change driftActionTerms (driftAverageMatrix g P Q) (A.fold P) u v =
    (familySum g P Q b₂ u v + familySum g P Q b₄ u v,
      familySum g P Q b₄a u v + familySum g P Q b₆ u v)
  have h₄ := tensor_family_eval hg'.lawful hPQ hh hB.le A.F hF hNF (1 / 24) haF u v
  have h₆ := tensor_family_eval hg'.lawful hPQ hh hB.le A.G hG hNG (1 / 720) haG u v
  change familySum g P Q b₄t u v = _ at h₄
  change familySum g P Q b₆t u v = _ at h₆
  have h₄add := family_add g P Q b₄t b₄c
    (abs_summable_of_weighted hc.le hb₄t.1) (abs_summable_of_weighted hc.le hb₄c.1) u v
  have h₆add := family_add g P Q b₆t b₆c
    (abs_summable_of_weighted hc.le hb₆t.1) (abs_summable_of_weighted hc.le hb₆c.1) u v
  change familySum g P Q b₄ u v = _ at h₄add
  change familySum g P Q b₆ u v = _ at h₆add
  rw [he₂ P Q hPQ u v, he₄a P Q hPQ u v, h₄add, h₆add, h₄, h₆,
    he₄c P Q u v, he₆c P Q u v]
  unfold driftActionTerms DriftTensors.fold
  apply Prod.ext <;> dsimp <;> ring

end SigmaModel
