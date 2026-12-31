module

public import SigmaModel.Statements.Pred.Prediction
import SigmaModel.Proofs.Pred.Prediction.FoldBounds

/-! CutPredictionFold, P2:L2433, L3006, L3228, L3276–3279. -/

public section

namespace SigmaModel

open Compact SigmaModel.Pred SigmaModel.Pred.Prediction ObsFold SpinCovarianceProof

theorem CutPredictionFold.proof : CutPredictionFold.Stmt := by
  intro φ hφ a B ha hB
  obtain ⟨C,hC,hfiber⟩ := fiber_exp_bound ha
  refine ⟨a/2,B*C,by positivity,by positivity,?_⟩
  intro g hg K G hKp hGp hKb hG hGb hp hones
  have hL : (0 : ℝ) < g.L := by exact_mod_cast (show 0 < g.L by have := hg.2.1; omega)
  have hLf : g.L ≤ g.fine := by
    obtain ⟨hc,_,hf,_,_⟩ := hg
    nlinarith
  obtain ⟨aK,BK,haK,hBK,hKbound⟩ := hKb
  have hKabs := abs_bound_exp haK hBK.le hKbound
  have hGabs := abs_bound_exp (a := a/g.L) (B := B*(g.L:ℝ)^2)
    (by positivity) (by positivity) (fun x y => by
      rw [show -(a/(g.L:ℝ)) * stepNorm (x-y) = -a * stepNorm (x-y)/g.L by ring]
      exact hGb x y)
  obtain ⟨hCf,hPf,hSf,hCA,hAC,hAP⟩ :=
    fold_identities g hφ K G hKp hGp hKabs hGabs hG
  refine ⟨hCf,hPf,hSf,hCA,hAC,hAP,?_,?_,?_⟩
  · have h := folded_prediction_bound hB g φ G hGp hGabs hφ hp
      (hfiber g.coarse 1 (by norm_num) (by
        exact_mod_cast (show 1 ≤ g.coarse by have := hg.1; omega)))
    have hPf' : (rectangleQuotient g.fine g.fine).fold
        (rectangleQuotient g.coarse g.coarse) (g.liftP φ G) = g.P φ (planeFold g.fine K) := hPf
    dsimp only at h
    rw [hPf'] at h
    exact h
  · intro x
    have hPe : g.liftP φ G = kerMul G (kerT (g.liftQ φ)) := rfl
    have hPb : AbsBound (g.liftP φ G) := hPe.symm ▸ (hGabs.mul (liftQ_abs g hφ).transpose).2
    have hh := Tools.fold_row_hasSum (Periods.square g.fine g.fine).lift
      (Periods.square g.coarse g.coarse).proj (g.liftP φ G) x
      (hPb.row ((Periods.square g.fine g.fine).lift x))
    rw [hPf,(hones _).tsum_eq] at hh
    simpa only [tsum_fintype] using hh.tsum_eq
  · intro x y
    let T := Periods.square g.fine g.fine
    have hf := hfiber g.fine g.L hL (by exact_mod_cast hLf) (T.lift x) y
    have hs := (hGabs.row (T.lift x)).subtype (fun z => T.proj z = y)
    rw [← hCf]
    change |∑' z : {z // T.proj z = y}, G (T.lift x) z.val| ≤ _
    calc
      _ ≤ ∑' z : {z // T.proj z = y}, |G (T.lift x) z.val| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
      _ ≤ ∑' z : {z // T.proj z = y},
          B*(g.L:ℝ)^2 * Real.exp (-a*stepNorm (T.lift x-z.val)/g.L) :=
        (hs.congr (fun _ => Real.norm_eq_abs _)).tsum_le_tsum
          (fun z => hGb _ _) (hf.1.mul_left _)
      _ ≤ _ := by
        rw [tsum_mul_left]
        have h := hf.2
        rw [T.proj_lift] at h
        calc
          _ ≤ B*(g.L:ℝ)^2 * (C * Real.exp (-(a/2)*siteDist x y/g.L)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by ring

end SigmaModel

