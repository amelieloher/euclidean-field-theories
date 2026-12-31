module

public import SigmaModel.Proofs.Drift.ScalarWick.Input
public import SigmaModel.Proofs.Drift.ScalarWick.Coefficients
import SigmaModel.Proofs.Drift.FiniteDeterminant.Input

/-!
# Families for both time coefficients, L2190–2191 and L2257–2263.
-/

public section

open Finset
open scoped Matrix ENNReal
namespace SigmaModel.DriftScalarWick
open DriftMapFold DriftMapOneStepBounds DriftVertices

structure CoefficientVertices (d : ℕ) (g : StepGrid) (r D : ℝ) where
  p₂ : (Fin 2 → DriftVertexSlot d) → ℝ
  p₄ : (Fin 4 → DriftVertexSlot d) → ℝ
  q₂ : (Fin 2 → DriftVertexSlot d) → ℝ
  q₄ : (Fin 4 → DriftVertexSlot d) → ℝ
  q₆ : (Fin 6 → DriftVertexSlot d) → ℝ
  hp₂ : CoarseVertexBound g r D p₂
  hp₄ : CoarseVertexBound g r D p₄
  hq₂ : CoarseVertexBound g r D q₂
  hq₄ : CoarseVertexBound g r D q₄
  hq₆ : CoarseVertexBound g r D q₆

theorem series_tensor_bounds {d : ℕ} {h B : ℝ} {T : DriftSeries d Lattice}
    (hN : driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B) :
    (∀ j, driftTensorNorm (fun x y => euclNorm (y-x)) h (T.F j) ≤ ENNReal.ofReal B) ∧
      driftTensorNorm (fun x y => euclNorm (y-x)) h T.G ≤ ENNReal.ofReal B := by
  unfold driftSeriesNorm at hN
  simp only [Pi.zero_apply, sub_zero] at hN
  constructor
  · intro j
    exact ((Finset.single_le_sum (f := fun j => driftTensorNorm
      (fun x y => euclNorm (y-x)) h (T.F j)) (fun _ _ => zero_le) (mem_univ j)).trans
      ((le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le))).trans hN
  · exact (le_add_of_nonneg_left zero_le).trans hN

open Classical in
theorem series_vertex_families {d : ℕ} {g : StepGrid} {ag : ℕ → ℝ} (hg : g.IsRegular ag)
    {r h B : ℝ} (hr : 0 < r) (hh : 0 < h) (hB : 0 < B)
    (hside : r / g.side * 5 < h) (hkin : r / g.side < h/4) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : DriftSeries d Lattice), IsDriftJetLocal h T →
      driftSeriesNorm h T ⟨0,0,0⟩ ≤ ENNReal.ofReal B →
      ∃ V : CoefficientVertices d g r D,
        ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
          [DecidableEq X] (P : Periods X) (Q : Periods Y), P.IsCoarse g Q → ∀ (u : X → Amb d),
          let W j := driftFiniteCoeff j (fun t =>
            driftFiniteJointAction (driftAverageMatrix g P Q) ((T.eval t).fold P) t u 0)
          W 1 = familySum g P Q V.p₂ u 0 + familySum g P Q V.p₄ u 0 ∧
          W 2 = familySum g P Q V.q₂ u 0 + familySum g P Q V.q₄ u 0 +
            familySum g P Q V.q₆ u 0 := by
  obtain ⟨C, hC, hfam⟩ := coarse_action_families hg d hr hh hside hB.le
  obtain ⟨M, hM, hK⟩ := DriftFiniteDet.uniform_kinetic hh hB
  obtain ⟨K, hK₀, hKfam⟩ := tensor_family (d := d) (n := 1) (h := h/4) hg.lawful hr.le
    (by positivity)
    (by simpa using hkin) hM.le (1/2)
  have hside₄ : r / g.side * 3 < h := by
    linarith [div_nonneg hr.le (Nat.cast_nonneg g.side)]
  obtain ⟨G, hG, hGfam⟩ := tensor_family (d := d) (n := 3) hg.lawful hr.le hh hside₄ hB.le (1/24)
  let D := 1+C+K+G
  refine ⟨D, by dsimp [D]; positivity, fun T hT hN => ?_⟩
  obtain ⟨hFN, hGN⟩ := series_tensor_bounds hN
  let T₀ : DriftTensors d Lattice := ⟨T.K 0, T.F 0, T.G⟩
  obtain ⟨b₂,b₄,b₄',b₆,hb₂,hb₄,hb₄',hb₆,he⟩ :=
    hfam T₀ (hT.2.1 0) hT.2.2 (hFN 0) hGN
  have hloc (j : Fin 3) : IsDriftTensor (h/4) (kineticTensor d (T.K j)) := by
    apply kineticTensor_local (by positivity) (hK T hT hN j)
    obtain ⟨k,hk,_⟩ := hT.1 j
    simp [hk, convKer]
  choose k hk hke using fun j : Fin 3 =>
    hKfam (kineticTensor d (T.K j)) (hloc j)
      (kineticTensor_norm (by positivity) (hK T hT hN j))
  obtain ⟨b, hb, hbe⟩ := hGfam (T.F 1) (hT.2.1 1) (hFN 1)
  let enlarge {n : ℕ} {E : ℝ} {b : (Fin n → DriftVertexSlot d) → ℝ}
      (hb : CoarseVertexBound g r E b) (hED : E ≤ D) : CoarseVertexBound g r D b :=
    ⟨hb.1, hb.2.trans hED⟩
  let V : CoefficientVertices d g r D :=
    ⟨b₂+k 1,b₄,k 2,b₄'+b,b₆,
      enlarge (coarse_bound_add hb₂ (hk 1)) (by dsimp [D]; linarith),
      enlarge hb₄ (by dsimp [D]; linarith), enlarge (hk 2) (by dsimp [D]; linarith),
      enlarge (coarse_bound_add hb₄' hb) (by dsimp [D]; linarith),
      enlarge hb₆ (by dsimp [D]; linarith)⟩
  refine ⟨V, ?_⟩
  intro X Y _ _ _ _ _ P Q hPQ u W
  let Kf j := foldKernel P.lift P.proj (T.K j)
  let Ff j := driftFoldTensor P (T.F j)
  let Gf := driftFoldTensor P T.G
  have heval (t : ℝ) : (T.eval t).fold P = finiteJetEval Kf Ff Gf t :=
    folded_eval_polynomial hh hT P t
  have hzero : finiteJetEval Kf Ff Gf 0 = T₀.fold P := by
    unfold finiteJetEval T₀ DriftTensors.fold Kf Ff Gf
    congr 1 <;> funext x y <;> simp
  have hW := finite_joint_coefficients (driftAverageMatrix g P Q) Kf Ff Gf u
  dsimp only at hW
  have hW₁ : W 1 = driftFiniteQuadratic (Matrix.of (Kf 1)) u +
      (driftActionTerms (driftAverageMatrix g P Q) (T₀.fold P) u 0).1 := by
    simp only [W, heval, ← hzero]
    exact hW.1
  have hW₂ : W 2 = driftFiniteQuadratic (Matrix.of (Kf 2)) u + (Ff 1).diag u / 24 +
      (driftActionTerms (driftAverageMatrix g P Q) (T₀.fold P) u 0).2 := by
    simp only [W, heval, ← hzero]
    exact hW.2
  have hk₁ := hke 1 P Q hPQ u 0
  have hk₂ := hke 2 P Q hPQ u 0
  have he₁ := kineticTensor_diag P (T.K 1) u
  have he₂ := kineticTensor_diag P (T.K 2) u
  have hb' := hbe P Q hPQ u 0
  have hA := he P Q hPQ u (0 : Y → Amb d)
  have absb {n : ℕ} {E : ℝ} {b : (Fin n → DriftVertexSlot d) → ℝ}
      (hb : CoarseVertexBound g r E b) := coarse_abs_summable hr.le hb
  rw [hW₁, hW₂, hA]
  simp only [V]
  have ha₂ : familySum g P Q (b₂+k 1) u 0 =
      familySum g P Q b₂ u 0 + familySum g P Q (k 1) u 0 :=
    family_add g P Q b₂ (k 1) (absb hb₂) (absb (hk 1)) u 0
  have ha₄ : familySum g P Q (b₄'+b) u 0 =
      familySum g P Q b₄' u 0 + familySum g P Q b u 0 :=
    family_add g P Q b₄' b (absb hb₄') (absb hb) u 0
  rw [ha₂, ha₄, hk₁, hk₂, hb']
  change _ ∧ _
  constructor <;> dsimp only [Kf, Ff] <;> linarith only [he₁, he₂]

end SigmaModel.DriftScalarWick
