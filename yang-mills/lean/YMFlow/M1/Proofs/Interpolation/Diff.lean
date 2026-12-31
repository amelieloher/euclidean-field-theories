module

public import YMFlow.M1.Proofs.Interpolation.Link
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Taylor.Taylor12

/-!
# Statement 6.11: the derivative of the interpolated gradient in `A_{e'}`
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M1.Interpolation

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
  (hKF : KForm.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))

include hFl hKF in
theorem hasFDerivAt_interpGrad
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : InterpHyp F m f) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (A : Field (Torus (F.side m)) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0)
    {e e' : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) (he' : ¬ inTreeT K.b e') :
    ∃ D : Lie N →L[ℝ] Lie N,
      HasFDerivAt (fun X : Lie N => F.interpGrad m hm1 f e (A + atLink e' X) B) D 0 ∧
      ∀ a, inner ℝ (lieBasis N a) (D (lieBasis N a)) =
        Lib.Taylor.D2int (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))
          (fun A'' => f (zeroTree K.b A'') B) (F.JL m hm1 B) (Lib.Graphs.Tcl N (F.side m)) A
          (atLink e' (lieBasis N a)) (atLink e (lieBasis N a)) := by
  obtain ⟨hh, C, q, h0, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
  haveI : IsGaussian (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1))) := inferInstance
  obtain ⟨D, hD, hDu⟩ := Lib.Taylor.hasFDerivAt_Gh (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))
    hh h1 h2 (F.JL m hm1 B) (Lib.Graphs.Tcl N (F.side m)) e A
  have hAff : HasFDerivAt (fun X : Lie N => A + atLink e' X) (Lib.Taylor.alink N (F.side m) e') 0 :=
    ((Lib.Taylor.alink N (F.side m) e').hasFDerivAt (x := (0 : Lie N))).const_add A
  have hP : A + atLink e' (0 : Lie N) = A := by simp [atLink]
  set G := Lib.Taylor.Gh (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))
    (fun A'' => f (zeroTree K.b A'') B) (F.JL m hm1 B) (Lib.Graphs.Tcl N (F.side m)) e with hG
  have hD' : HasFDerivAt G D (A + atLink e' (0 : Lie N)) := by rw [hP]; exact hD
  have hc := hD'.comp (0 : Lie N) hAff
  have hfun : (fun X : Lie N => F.interpGrad m hm1 f e (A + atLink e' X) B) =
      G ∘ fun X : Lie N => A + atLink e' X := by
    funext X
    exact interpGrad_eq_Gh hFl hKF F m hm1 f B (Lib.Taylor.tree_add_atLink hA he' X) he
  refine ⟨D.comp (Lib.Taylor.alink N (F.side m) e'), ?_, fun a => ?_⟩
  · rw [hfun]; exact hc
  · rw [ContinuousLinearMap.comp_apply, Lib.Taylor.alink_apply]
    exact hDu _ a

end YMFlow.M1.Interpolation
