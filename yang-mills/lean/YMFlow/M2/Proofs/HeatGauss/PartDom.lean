module

public import YMFlow.M2.Proofs.HeatGauss.PartP
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.heatgauss, `PartDom`: the domain of the torus objects

`Γ^Λ` is positive semidefinite (`covPSDT_gammaT`, from l.fluctuation), the forms are in the domain of the
periodisation (x.vertices `PartTorus0`), and the products of the vertices at `JB + Z` are polynomials in the
Gaussian vector (x.vertices `PartTorus`), so integrable (`integrable_moment`).
-/

public section

noncomputable section

open MeasureTheory MvPolynomial Finset

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

theorem partDom (K : Construction N ε) (hV : Vertices.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    HeatGauss.PartDom K := by
  intro c Cj q W H Lc Lf hK hL
  have hM := Lib.Resolvent.stepMatT_posDef K hFl hK hL
  have hΓ := Lib.Resolvent.covPSDT_gammaT (N := N) K.params Lc Lf (W 0).kernel hM
  refine ⟨hΓ, (hV.2.2.2.2.2.2 c Cj q W H Lc Lf hL).1, fun n B v _ js hjs _ => ?_⟩
  have hI := integrable_moment K (W 0).kernel Lc Lf hΓ B (torusJB K (W 0) Lf B) ((@Lib.Gaussian.torusJB_tree _ _ _ _ K (W 0) _ Lf B))
    (fun A => ∏ i, torusYj K W H (js i) A B) (∏ i, Lib.Gaussian.polyF (seedT K H q (actionForms W) Lc Lf (js i)) (js i + 2))
    fun A hA => by
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [hV.2.2.2.1 c Cj q W H Lc Lf hL (js i) (hjs i) A B hA, Lib.Gaussian.polyEvalT_eq]
  have e : torusJB K (W 0) Lf B = applyJT (jmapT K.params Lc Lf (W 0).kernel) B := rfl
  rw [e] at hI
  exact ⟨by simpa only [one_mul] using hI, hI⟩

end YMFlow.M2.Proofs.HeatGauss
