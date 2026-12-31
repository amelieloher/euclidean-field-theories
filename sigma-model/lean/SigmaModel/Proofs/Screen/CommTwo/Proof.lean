module

public import SigmaModel.Proofs.Screen.CommTwo.FixedPlane
public import SigmaModel.Proofs.Screen.CommTwo.AssemblyField

/-! ScreenCommTwoBound, L6024–L6042.
The unresolved site pairs use the contractive projection bound. The separated products
are telescoped from the entry scale down to sites, using the actual periodic displacement.
-/

public section

namespace SigmaModel

open MeasureTheory FormCalc
open scoped ENNReal

open ScreenCommTwo in
theorem ScreenCommTwoBound.proof_of (hPair : ScreenPairWedge.Stmt) : ScreenCommTwoBound.Stmt := by
  classical
  intro n L hn hL K χ hK hχ
  obtain ⟨P, hP, hp⟩ := profile_coefficient_bounds χ hχ
  obtain ⟨Cw, hCw, hw⟩ := fixed_plane_bound hPair n L hn hL K P hK hP
  let S := planes n ×ˢ planes n
  let T := ∑ A ∈ planes n, ∑ Q ∈ S, ‖commCoeff A Q‖ ^ 2
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨1 + Cw * S.card * T, by positivity, ?_⟩
  intro β B J hdata t w k hJk hb a A hA X r₀ u v hv μ _ hμ M hM f V
  have hβ : 0 < β := by linarith [hdata.1]
  obtain ⟨hr, hu, hrv⟩ := radius_bounds hL hv
  have hur : 0 < u := by linarith
  obtain ⟨hf, hz, hlip⟩ := hp u v hur hv t w
  have hLip (x y x' y' : Site t w) : |f x y - f x' y'| ≤
      P / (r₀ : ℝ) * ((siteMaxDist x x' : ℝ) + siteMaxDist y y') := by
    refine (hlip x y x' y').trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ hur (by linarith : (0 : ℝ) < r₀)]
    nlinarith [mul_nonneg hP.le (sub_nonneg.mpr hu)]
  let F (Q : (Fin n × Fin n) × (Fin n × Fin n)) :=
    wedgeField X f (planeGen Q.1.1 Q.1.2) (planeGen Q.2.1 Q.2.2)
  let G := fun q I => ∑ Q ∈ S, commCoeff A Q * F Q q I
  let H := M.toReal * X.card * v ^ 2 / β ^ 2
  have hH : 0 ≤ H := by positivity
  have hnorm (Q : (Fin n × Fin n) × (Fin n × Fin n)) (hQ : Q ∈ S) :
      (∫ η, screenBoxInverse β r₀ X (F Q) η ∂μ) ≤ Cw * H := by
    have h := hw β B J hdata t w k hJk hb a Q.1 Q.2
      (Finset.mem_product.mp hQ).1 (Finset.mem_product.mp hQ).2
      v hrv f hf hz hLip μ hμ hM
    refine h.trans_eq ?_
    dsimp [H]
    ring
  have hbox (η : Config (Site t w) n) : screenBoxInverse β r₀ X G η =
      screenInverseSq (fun _ => (r₀ : ℝ) / √β) (V η) := by
    unfold screenBoxInverse boxCls
    have he : boxArr X G η =
        fun q I => (screenCommForm (fun x y : X => f x y) (planeGen A.1 A.2) q I : ℂ) := by
      funext q I
      exact commField_box X f A η q I
    rw [he]
  simp_rw [← hbox]
  have hsum := inverse_sum (by omega : 2 ≤ n) hβ (by linarith : (0 : ℝ) < r₀)
    X μ S F (commCoeff A) (fun Q => wedgeField_continuous X f _ _) (fun _ => 1)
    (fun _ _ => by norm_num)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, div_one] at hsum
  refine hsum.trans ?_
  have hc : (∑ Q ∈ S, ‖commCoeff A Q‖ ^ 2 *
      ∫ η, screenBoxInverse β r₀ X (F Q) η ∂μ) ≤
        (∑ Q ∈ S, ‖commCoeff A Q‖ ^ 2) * (Cw * H) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun Q hQ => mul_le_mul_of_nonneg_left (hnorm Q hQ) (sq_nonneg _)
  have ht : (∑ Q ∈ S, ‖commCoeff A Q‖ ^ 2) ≤ T :=
    Finset.single_le_sum (f := fun a => ∑ Q ∈ S, ‖commCoeff a Q‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hA
  calc
    _ ≤ (S.card : ℝ) * ((∑ Q ∈ S, ‖commCoeff A Q‖ ^ 2) * (Cw * H)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ (S.card : ℝ) * (T * (Cw * H)) := by gcongr
    _ ≤ (1 + Cw * S.card * T) * H := by nlinarith
    _ = _ := by dsimp [H]; ring

end SigmaModel
