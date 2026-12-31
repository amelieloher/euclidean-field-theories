module

public import YMFlow.M1.Proofs.Interpolation.Diff
public import YMFlow.Lib.Graphs.Graphs01
import YMFlow.Lib.Graphs.Graphs06
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Series.Series01
import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Taylor.Taylor12
import YMFlow.Lib.Taylor.Taylor20

/-!
# Statement 6.11: assembly

The two sums of (e.interpolation) over the free links are `Phi A (A - J)` and
`Σ_{ij} S_ij D2int A (T e_j) (T e_i)` of `interp_phi`.
-/

public section

noncomputable section

open YMFlow MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace YMFlow.M1.Interpolation

variable {N : ℕ} {ε : ℝ}

theorem interpDiv_eq {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K)
    (hKF : KForm.Stmt N ε K) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (f : Field (Torus (F.side m)) (Lie N) → Field (Torus (F.side (m + 1))) (Lie N) → ℝ)
    (hf : InterpHyp F m f) (B : Field (Torus (F.side (m + 1))) (Lie N))
    (A : Field (Torus (F.side m)) (Lie N)) (hA : ∀ e, inTreeT K.b e → A e = 0)
    {e e' : Link (Torus (F.side m))} (he : ¬ inTreeT K.b e) (he' : ¬ inTreeT K.b e') :
    interpDiv F m hm1 f e e' A B =
      ∑ a, Lib.Taylor.D2int (multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)))
        (fun A'' => f (zeroTree K.b A'') B) (F.JL m hm1 B) (Lib.Graphs.Tcl N (F.side m)) A
        (atLink e' (lieBasis N a)) (atLink e (lieBasis N a)) := by
  obtain ⟨D, hD, hDa⟩ := hasFDerivAt_interpGrad hFl hKF F m hm1 f hf B A hA he he'
  unfold interpDiv
  rw [hD.fderiv]
  exact Finset.sum_congr rfl fun a _ => hDa a

/-- The statement `Interpolation.Stmt`, from Fact 2.3(b), 4.9 and 6.1. -/
theorem interpolation_stmt (hIbp : YMFlow.Facts.Gauss.IbpStmt) {K : Construction N ε}
    (hFl : Fluctuation.Stmt N ε K) (hKF : KForm.Stmt N ε K) :
    _root_.YMFlow.Interpolation.Stmt N ε K := by
  intro F m hm1 f hf A B hA
  have hS := Lib.Misc.gamma_psd hFl hKF F m hm1
  obtain ⟨hh, C, q, h0, h1, hC, h2⟩ := Lib.Taylor.hyp_PB F m f hf B
  refine ⟨fun e e' => ?_, ?_⟩
  · obtain ⟨D, hD, _⟩ := hasFDerivAt_interpGrad hFl hKF F m hm1 f hf B A hA e.2 e'.2
    exact hD.differentiableAt
  set μ := multivariateGaussian 0 (covMatT (N := N) (F.GammaL m hm1)) with hμ
  set J := F.JL m hm1 B with hJ
  set T := Lib.Graphs.Tcl N (F.side m) with hT
  set h : Field (Torus (F.side m)) (Lie N) → ℝ := fun A'' => f (zeroTree K.b A'') B with hh_def
  have hcore := Lib.Taylor.interp_phi hIbp hS hh h0 h1 h2 A J T
  have hA' : f A B = h A := by simp [hh_def, Lib.Graphs.zeroTree_eq_self hA]
  have hZ : F.ZExp m hm1 f B = ∫ x, h (J + T x) ∂μ := ZExp_eq hFl hKF F m hm1 f B
  rw [hA', hZ, hcore]
  have hAJ : ∀ e, inTreeT K.b e → (A - J) e = 0 := fun e he => by
    simp [hA e he, hJ, Lib.Graphs.JL_tree F m hm1 B he]
  have t1 : ∑ e : FreeT K.b (F.side m), inner ℝ ((A - F.JL m hm1 B) e.1)
      (F.interpGrad m hm1 f e.1 A B) = Lib.Taylor.Phi_Interpolation μ h J T A (A - J) := by
    calc ∑ e : FreeT K.b (F.side m), inner ℝ ((A - F.JL m hm1 B) e.1)
          (F.interpGrad m hm1 f e.1 A B)
        = ∑ e : FreeT K.b (F.side m), Lib.Taylor.Phi_Interpolation μ h J T A (atLink e.1 ((A - J) e.1)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [interpGrad_eq_Gh hFl hKF F m hm1 f B hA e.2, Lib.Taylor.inner_Gh μ hh h1 J T e.1 A]
      _ = ∑ e : Link (Torus (F.side m)), Lib.Taylor.Phi_Interpolation μ h J T A (atLink e ((A - J) e)) := by
          refine (Lib.Series.sum_free K.b (fun e => Lib.Taylor.Phi_Interpolation μ h J T A (atLink e ((A - J) e))) fun e he => ?_).symm
          rw [hAJ e he]
          have : atLink e (0 : Lie N) = 0 := by simp [atLink]
          rw [this, Lib.Taylor.Phi_zero]
      _ = Lib.Taylor.Phi_Interpolation μ h J T A (∑ e : Link (Torus (F.side m)), atLink e ((A - J) e)) :=
          (Lib.Taylor.Phi_finsetSum μ hh h1 J T A Finset.univ _).symm
      _ = Lib.Taylor.Phi_Interpolation μ h J T A (A - J) := by
          congr 1
          exact Finset.univ_sum_single (A - J)
  have t2 : ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m),
      F.GammaL m hm1 e.1 e'.1 * interpDiv F m hm1 f e.1 e'.1 A B =
      ∑ i : Link (Torus (F.side m)) × LieIdx N, ∑ j : Link (Torus (F.side m)) × LieIdx N,
        covMatT (N := N) (F.GammaL m hm1) i j *
          Lib.Taylor.D2int μ h J T A (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) := by
    have hD : ∀ i j : Link (Torus (F.side m)) × LieIdx N,
        Lib.Taylor.D2int μ h J T A (T (EuclideanSpace.single j 1)) (T (EuclideanSpace.single i 1)) =
          Lib.Taylor.D2int μ h J T A (atLink j.1 (lieBasis N j.2)) (atLink i.1 (lieBasis N i.2)) :=
      fun i j => by rw [hT, Lib.Graphs.Tcl_single, Lib.Graphs.Tcl_single]
    simp_rw [hD]
    set g : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ := fun e e' =>
      F.GammaL m hm1 e e' * ∑ a, Lib.Taylor.D2int μ h J T A (atLink e' (lieBasis N a))
        (atLink e (lieBasis N a)) with hg
    have e1 : ∑ e : Link (Torus (F.side m)), ∑ e', g e e' =
        ∑ e : FreeT K.b (F.side m), ∑ e' : FreeT K.b (F.side m), g e.1 e'.1 := by
      rw [Lib.Series.sum_free K.b _ (fun e he => Finset.sum_eq_zero fun e' _ => by
        simp [hg, Lib.Graphs.gamma_tree_left F m hm1 he])]
      refine Finset.sum_congr rfl fun e _ => ?_
      exact Lib.Series.sum_free K.b _ fun e' he' => by simp [hg, Lib.Graphs.gamma_tree_right F m hm1 e he']
    have e2 := Lib.Series.sum_cov_aux (F.GammaL m hm1)
      (fun i j => covMatT (N := N) (F.GammaL m hm1) i j) (fun i j => by simp [covMatT])
      (fun e e' a a' => Lib.Taylor.D2int μ h J T A (atLink e' (lieBasis N a')) (atLink e (lieBasis N a)))
    refine Eq.trans ?_ (e1.symm.trans e2.symm)
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [interpDiv_eq hFl hKF F m hm1 f hf B A hA e.2 e'.2]
  rw [t1, t2]

end YMFlow.M1.Interpolation
