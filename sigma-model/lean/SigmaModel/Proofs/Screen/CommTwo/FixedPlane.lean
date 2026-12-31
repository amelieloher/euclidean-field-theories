module

public import SigmaModel.Proofs.Screen.CommTwo.Estimate

/-! The two-form estimate for one pair of rotation planes, L6034–L6042. -/

public section

namespace SigmaModel.ScreenCommTwo

open MeasureTheory FormCalc Bg
open scoped ENNReal

noncomputable section

private theorem near_absorption {β K M v N : ℝ} (hβ : 0 < β)
    (hM : 1 ≤ M) (hN : 0 ≤ N) (h : β ≤ K * v) :
    N ≤ K ^ 2 * (M * N * v ^ 2 / β ^ 2) := by
  have hb : β ^ 2 ≤ (K * v) ^ 2 := pow_le_pow_left₀ hβ.le h 2
  rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hβ)]
  calc
    _ ≤ N * (K * v) ^ 2 := mul_le_mul_of_nonneg_left hb hN
    _ ≤ M * (N * (K * v) ^ 2) := le_mul_of_one_le_left (by positivity) hM
    _ = _ := by ring

theorem fixed_plane_bound (hPair : ScreenPairWedge.Stmt)
    (n L : ℕ) (hn : 3 ≤ n) (hL : 2 ≤ L) (K P : ℝ) (hK : 0 < K) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (B : ℕ → ℝ) (J : ℕ),
      IsScreenScaleData n L J K β B →
      ∀ (t w k : ℕ), J ≤ k → IsScreenBox t w (L ^ k) →
      ∀ (a : Site t w) (b d : Fin n × Fin n), b ∈ planes n → d ∈ planes n →
      ∀ (v : ℝ), (L ^ J : ℕ) ≤ v → ∀ (f : Site t w → Site t w → ℝ),
      (∀ x y, |f x y| ≤ P) → (∀ x y, 2 * v ≤ siteMaxDist x y → f x y = 0) →
      (∀ x y x' y', |f x y - f x' y'| ≤
        P / (L ^ J : ℕ) * ((siteMaxDist x x' : ℝ) + siteMaxDist y y')) →
      ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
      μ.bind (condUpdate β (square a (L ^ k))) = μ →
      let X := square a (L ^ k)
      let M := screenTraceBound L (L ^ J) J β B X μ
      M < ⊤ →
      (∫ η, screenBoxInverse β (L ^ J : ℕ) X
        (wedgeField X f (planeGen b.1 b.2) (planeGen d.1 d.2)) η ∂μ) ≤
        C * M.toReal * X.card * v ^ 2 / β ^ 2 := by
  obtain ⟨Cpair, hCpair, hp⟩ := hPair n L hn hL K hK
  obtain ⟨E, hE, he⟩ := weighted_logs L hL
  let D := 64000 * Cpair * (L : ℝ) ^ 2 * P ^ 2
  let N := 361 * (n : ℝ) ^ 2 * (2 * P * (n : ℝ) ^ 2) ^ 2
  refine ⟨2 * (N * K ^ 2 + 2 * D * E) + 1, by positivity, ?_⟩
  intro β B J hdata t w k hJk hb a b d hbp hdp v hv f hf hzero hlip μ _ hμ X M hM
  let c : Chart t w := ⟨L, J, k, a, hL, hJk, hb⟩
  let r : ℝ := (L ^ J : ℕ)
  let H := M.toReal * (X.card : ℝ) * v ^ 2 / β ^ 2
  have hβ : 0 < β := by linarith [hdata.1]
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (show 0 < L ^ J from c.pos J)
  have hM₁ : 1 ≤ M.toReal := traceBound_one β B X μ hM
  have hH : 0 ≤ H := by positivity
  let U := wedgeField X (c.remainder f) (planeGen b.1 b.2) (planeGen d.1 d.2)
  let V (j : ℕ) := wedgeField X (c.diff f j) (planeGen b.1 b.2) (planeGen d.1 d.2)
  have hlevel (j : ℕ) (hj : j ≤ J) :
      (∫ η, screenBoxInverse β r X (V j) η ∂μ) ≤
        (D * H) * (((L : ℝ) ^ (J - j))⁻¹) ^ 2 * screenLog r (L ^ j : ℕ) ^ 2 := by
    let F := Cpair * M.toReal * screenLog r (L ^ j : ℕ) ^ 2 / β ^ 2
    have hF : 0 ≤ F := by positivity
    have hpiece (o : Bool) :
        (∫ η, screenBoxInverse β r X
          (wedgeField X (c.orientedCoeff f j o) (planeGen b.1 b.2) (planeGen d.1 d.2)) η ∂μ) ≤
            F * ∑ Q ∈ c.oriented j o, c.tileCoeff f j Q ^ 2 * Q.1.card * Q.2.card := by
      have hpair := hp β B J hdata t w k j hJk (hj.trans hJk) hb a b d hbp hdp
        (c.oriented j o) (c.tileCoeff f j) (fun Q hQ => c.oriented_mem hQ) μ hμ hM
      have eqV : wedgeField X (c.orientedCoeff f j o) (planeGen b.1 b.2) (planeGen d.1 d.2) =
          (fun q I => (↑(∑ Q ∈ c.oriented j o, c.tileCoeff f j Q * ∑ x ∈ Q.1, ∑ y ∈ Q.2,
            screenRotationWedge x y (planeGen b.1 b.2) (planeGen d.1 d.2) q I) : ℂ)) := by
        funext q I
        exact c.oriented_wedge f (hj.trans hJk) o _ _ q I
      rw [eqV]
      exact hpair
    have h := c.diff_inverse_bound (by omega : 2 ≤ n) hβ μ f
      (planeGen b.1 b.2) (planeGen d.1 d.2) (hj.trans hJk) hF hpiece
    have hc := c.coefficient_budget hP.le hv hf hzero hlip hj
    refine h.trans ((mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_)
    change 4 * F * (16000 * (L : ℝ) ^ 2 * P ^ 2 * X.card * v ^ 2 *
      ((L ^ j : ℕ) / (L ^ J : ℕ) : ℝ) ^ 2) = _
    rw [ratio_weight hL hj]
    dsimp only [F, D, H]
    ring
  have hscale := c.scales_inverse_bound (by omega : 2 ≤ n) hβ μ f
    (planeGen b.1 b.2) (planeGen d.1 d.2) (mul_nonneg (by positivity : 0 ≤ D) hH)
    (he J) hlevel
  have hnear := c.near_inverse_bound (by omega : 2 ≤ n) hβ μ f hP.le hf hbp hdp
  have habs : (X.card : ℝ) ≤ K ^ 2 * H :=
    near_absorption hβ hM₁ (by positivity)
      ((beta_le_radius hL hK hdata).trans (mul_le_mul_of_nonneg_left hv hK.le))
  have hnear' : (∫ η, screenBoxInverse β r X U η ∂μ) ≤ N * K ^ 2 * H := by
    refine hnear.trans ?_
    change 361 * (n : ℝ) ^ 2 * X.card * (2 * P * (n : ℝ) ^ 2) ^ 2 ≤ _
    calc
      _ = N * X.card := by dsimp [N]; ring
      _ ≤ N * (K ^ 2 * H) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = _ := by ring
  have hsplit : wedgeField X f (planeGen b.1 b.2) (planeGen d.1 d.2) =
      fun q I => U q I + ∑ j ∈ Finset.range (J + 1), V j q I := by
    funext q I
    exact c.wedge_telescope f _ _ q I
  rw [hsplit]
  have hadd := inverse_add (by omega : 2 ≤ n) hβ hr X μ U
    (fun q I => ∑ j ∈ Finset.range (J + 1), V j q I)
    (wedgeField_continuous X _ _ _) (fun I => continuous_finsetSum _ fun j _ =>
      wedgeField_continuous X _ _ _ I)
  refine hadd.trans ?_
  have hx : (∫ η, screenBoxInverse β r X (fun q I =>
      ∑ j ∈ Finset.range (J + 1), V j q I) η ∂μ) ≤ 2 * (D * H) * E := hscale
  calc
    _ ≤ 2 * (N * K ^ 2 * H + 2 * (D * H) * E) := by linarith
    _ ≤ (2 * (N * K ^ 2 + 2 * D * E) + 1) * H := by nlinarith
    _ = _ := by dsimp [H]; ring

end

end SigmaModel.ScreenCommTwo
