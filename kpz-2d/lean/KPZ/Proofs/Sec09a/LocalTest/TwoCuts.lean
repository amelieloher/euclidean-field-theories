module

public import KPZ.Defs.Bridge
import KPZ.Proofs.Sec08.Cuts.Bridge

/-!
# Disintegration at the ends of the test slab

Step 1 of the proof of Lemma 9.10 uses the bridge with fixed positions at the
two ends of the removed slab. This is the two-cut case of the bridge integral used for cuts
and joins in Section 8.
-/

open MeasureTheory
open scoped ENNReal

namespace KPZ.LocalTest

/-- Two interior positions disintegrate three clamped path factors. The density is the
product of the three free kernels divided by the original free kernel. -/
public theorem twoCut_integral (s a b t : ℝ) (hsa : s < a) (hab : a < b) (hbt : b < t)
    (x y : Plane) (F G H : Path → ℝ≥0∞) (hF : Measurable F) (hG : Measurable G)
    (hH : Measurable H) (φ : (Fin 2 → Plane) → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ X, F (Path.clamp s a X) * G (Path.clamp a b X) * H (Path.clamp b t X) *
      φ ![X a, X b] ∂bridge s t x y) =
      ∫⁻ z : Fin 2 → Plane,
        ENNReal.ofReal (heatKernel (a - s) (z 0 - x) * heatKernel (b - a) (z 1 - z 0) *
          heatKernel (t - b) (y - z 1) / heatKernel (t - s) (y - x)) *
        ((∫⁻ X, F X ∂bridge s a x (z 0)) * (∫⁻ X, G X ∂bridge a b (z 0) (z 1)) *
          (∫⁻ X, H X ∂bridge b t (z 1) y)) * φ z := by
  let r : Fin 4 → ℝ := ![s, a, b, t]
  have hr : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.2
    intro i
    fin_cases i
    · exact hsa
    · exact hab
    · exact hbt
  let W : Fin 3 → Path → ℝ≥0∞ := ![F, G, H]
  have hW (j : Fin 3) : Measurable (W j) := by
    fin_cases j
    · exact hF
    · exact hG
    · exact hH
  have hs := CutsProof.bridge_cut_integral_density r hr x y W hW φ hφ
  have hpositions (X : Path) : (fun i : Fin 2 => X (r i.castSucc.succ)) = ![X a, X b] := by
    funext i
    fin_cases i <;> rfl
  simp only [hpositions] at hs
  rw [show (∫⁻ X, F (Path.clamp s a X) * G (Path.clamp a b X) * H (Path.clamp b t X) *
      φ ![X a, X b] ∂bridge s t x y) =
      ∫⁻ X, (∏ j : Fin 3, W j (Path.clamp (r j.castSucc) (r j.succ) X)) *
        φ ![X a, X b] ∂bridge (r 0) (r (Fin.last 3)) x y by
    refine lintegral_congr fun X => ?_
    rw [Fin.prod_univ_three]
    change _ = (F (Path.clamp s a X) * G (Path.clamp a b X) * H (Path.clamp b t X)) * _
    rfl, hs]
  apply lintegral_congr
  intro z
  change (ENNReal.ofReal (bridgeCutDensity r x y z) *
    ∏ j : Fin 3, ∫⁻ X, W j X ∂bridge (r j.castSucc) (r j.succ)
      (cutPositions x y z j.castSucc) (cutPositions x y z j.succ)) * φ z = _
  unfold bridgeCutDensity
  change (ENNReal.ofReal ((∏ j : Fin 3, _) / _) * (∏ j : Fin 3, _)) * φ z = _
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  rfl

end KPZ.LocalTest
