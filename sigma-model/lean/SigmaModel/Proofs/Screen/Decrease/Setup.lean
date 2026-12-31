module
public import SigmaModel.Proofs.Screen.Decrease.Trace
public import SigmaModel.Proofs.Screen.Amplitude.Closed.ScreenAmplitude
public import SigmaModel.Proofs.Screen.Amplitude.Geometry

/-! The entry-scale rotation estimate and scalar radius identities (L6003–L6009). -/

public section
open MeasureTheory
open scoped ENNReal InnerProductSpace
namespace SigmaModel.ScreenDecrease
open FormCalc Bg ScreenInterior

theorem entry_pair_bound
    (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ),
    IsScreenScaleData n L J K β B → ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L^k) →
    ∀ (a : Site t w) (A : Fin n × Fin n), A ∈ planes n →
    ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    μ.bind (condUpdate β (square a (L^k))) = μ →
    let X := square a (L^k)
    let r := L^J
    let M := screenTraceBound L r J β B X μ
    M < ⊤ →
    (∫ η, ‖boxPair β r X (rotArr (𝕜 := ℝ) (fun _ => 1)
      (fun _ => planeGen A.1 A.2)) η‖^2 ∂μ) ≤ C*M.toReal*X.card/β := by
  classical
  obtain ⟨C,hC,hAmp⟩ := ScreenAmplitude.proof n L hn hL K 0 hK le_rfl
  refine ⟨C,hC,?_⟩
  intro β B J hData t w k hJ hb a A hA μ _ hμ X r M hM
  have hr : 0 < r := pow_pos (by omega : 0 < L) _
  let T := screenTiles X a r
  have he : T.biUnion id = X := by
    apply Finset.Subset.antisymm
    · exact (ScreenAmplitude.selected_union hb hr (pow_dvd_pow _ hJ)
        (Finset.Subset.refl T)).1
    · exact fun x hx => all_tiles_cover hb a hr hx
  have h := hAmp β B J hData t w k hJ hb a A hA r le_rfl T (fun _ => 1)
    (Finset.Subset.refl T)
    (fun x hx => ⟨by norm_num, fun h => (h (he.symm ▸ hx)).elim⟩)
    (fun _ _ _ _ _ => by simp) μ hμ hM
  rwa [he] at h

theorem real_scale_geometry {r S : ℝ} (hr : 1 ≤ r) (hS : r ≤ S) :
    let h := √(r*S)
    let z := √(h/r)
    r ≤ h ∧ 1 ≤ z ∧ h = r*z^2 ∧ S = r*z^4 := by
  intro h z
  have hr' : 0 < r := by linarith
  have hh : r ≤ h := Real.le_sqrt_of_sq_le (by nlinarith [mul_le_mul_of_nonneg_left hS hr'.le])
  have hz : 1 ≤ z := Real.one_le_sqrt.mpr ((le_div_iff₀ hr').mpr (by simpa using hh))
  have he : h = r*z^2 := by
    dsimp [z]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hsq : h^2 = r*S := Real.sq_sqrt (mul_nonneg hr'.le (hr'.le.trans hS))
  have hS' : S = r*z^4 := by
    apply mul_left_cancel₀ hr'.ne'
    rw [← hsq, he]
    ring
  exact ⟨hh,hz,he,hS'⟩

end SigmaModel.ScreenDecrease
