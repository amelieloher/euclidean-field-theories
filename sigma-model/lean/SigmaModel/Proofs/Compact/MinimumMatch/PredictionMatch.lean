module

public import SigmaModel.Proofs.Compact.MinimumMatch.PatchData
public import SigmaModel.Proofs.Compact.MinimumMatch.PatchPrediction
public import SigmaModel.Proofs.Compact.MinimumMatch.AlignedHessian
public import SigmaModel.Proofs.Compact.Covariance.Covariance
public import SigmaModel.Proofs.Compact.Quartic.Taylor

/-! Uniform prediction comparison on matched patches, P2:L1057–1068. -/

public section

namespace SigmaModel.CompactMinimumComparison

open Compact

/-- The Hessian comparison and the screened normal equations give uniform
exponential agreement of predictions on the inner coarse patch. -/
theorem prediction_match_setup (n : ℕ) (hn : 3 ≤ n) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (cstar Cstar csp C rate agr : ℝ) (hcstar : 0 < cstar) (hCstar : 0 < Cstar)
    (hcsp : 0 < csp) (hC : 0 < C) (hrate : 0 < rate) (hagr : 0 < agr)
    (L : ℕ) (hL : 10 ≤ L) :
    ∃ Dk Dp kp τ₀ : ℝ, 0 < Dk ∧ 0 < Dp ∧ 0 < kp ∧ 0 < τ₀ ∧ τ₀ < 1 ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ s₀ : ℕ,
      ∀ (g g' : Grid) (I : Incoming g n) (I' : Incoming g' n),
      g.L = L → I.Valid φ τ C rate cstar Cstar csp agr s₀ →
      I'.Valid φ τ C rate cstar Cstar csp agr s₀ →
      ∀ (x : g.X) (x' : g'.X) (l : ℕ) (p : MatchedPatch g g' x x' l),
      ComparisonRadii g.L l s₀ Dk τ → IncrementMatch p.m.sameGrid τ C agr s₀ I.U I'.U →
      ∀ (V : Config g.Y n) (V' : Config g'.Y n),
      (∀ Y : neighbourhood ({g.index x} : Finset g.Y) (2 * l + g.L + 4),
        siteDist (g.index x) Y ≤ l → V Y = V' (p.m.equiv Y)) →
      ∀ y : g.X, siteDist (g.index x) (g.index y) ≤ l / 4 →
        ‖g.predict φ I.K V y - g'.predict φ I'.K V' (p.map y)‖ ≤ Dp * Real.exp (-kp * l) := by
  obtain ⟨Dk, ηk, τ₀, hDk, hηk, hτ₀, hτ₀1, hkmatch⟩ :=
    exponential_hessian_match CompactQuarticJets.proof n hn C rate Cstar csp agr
      hC hrate hCstar hcsp hagr
  obtain ⟨a, Bc, ηc, ha, hBc, hηc, hCov⟩ :=
    CompactCovariance.proof φ hφ cstar Cstar csp hcstar hCstar hcsp L hL
  obtain ⟨M, hM, hMbound⟩ := prediction_uniform hcstar hCstar
  obtain ⟨Ba, hBa, hmassA⟩ := graph_exp_mass (half_pos hcsp)
  obtain ⟨B₀, hB₀, hmass₀⟩ := graph_exp_mass (half_pos hηc)
  obtain ⟨N, hN, hmassN⟩ := graph_exp_mass (half_pos hηk)
  let B := max Ba B₀
  have hB : 0 < B := hBa.trans_le (le_max_left _ _)
  let A := Cstar + Real.exp (4 * csp * (L + 1))
  have hA : 0 < A := by dsimp [A]; positivity
  let Dp := Bc * B * (Dk * M * N + 3 * A * M * B + (A * B * M + 1))
  have hDp : 0 < Dp := by dsimp [Dp]; positivity
  let kp := min ηk (min csp ηc) / 128
  have hkp : 0 < kp := div_pos (lt_min hηk (lt_min hcsp hηc)) (by norm_num)
  refine ⟨Dk, Dp, kp, τ₀, hDk, hDp, hkp, hτ₀, hτ₀1, ?_⟩
  intro τ hτ hτle s₀ g g' I I' hLg hI hI' x x' l p hrad hinc V V' hV y hy
  have hLg' : g'.L = L := p.side.symm.trans hLg
  have hg := p.legal
  have hg' := p.legal'
  obtain ⟨_, hCA, _, hCdec, _, _⟩ := hCov g I.K hg hLg hI.2.2.1
  obtain ⟨_, _, _, _, hAP', _⟩ := hCov g' I'.K hg' hLg' hI'.2.2.1
  have hAdec : ∀ x y, |g.A φ I.K x y| ≤ A * Real.exp (-csp * siteDist x y) := by
    simpa [A, hLg] using precision_fine_bound hg hφ I.K hCstar.le hcsp.le hI.2.2.1.2.2.2
  have hAdec' : ∀ x y, |g'.A φ I'.K x y| ≤ A * Real.exp (-csp * siteDist x y) := by
    simpa [A, hLg'] using precision_fine_bound hg' hφ I'.K hCstar.le hcsp.le hI'.2.2.1.2.2.2
  let u := g.L * (l / 32)
  have hR : 3 ≤ g.fine := by
    have h : g.coarse ≤ g.L * g.coarse := by
      simpa using Nat.mul_le_mul_right g.coarse (show 1 ≤ g.L by omega)
    exact hg.1.trans (h.trans hg.2.2.1)
  have hR' : 3 ≤ g'.fine := by
    have h : g'.coarse ≤ g'.L * g'.coarse := by
      simpa using Nat.mul_le_mul_right g'.coarse (show 1 ≤ g'.L by omega)
    exact hg'.1.trans (h.trans hg'.2.2.1)
  have hK (a b : FinePatch g (g.index x) l)
      (ha : siteDist (g.index x) (g.index a.val) ≤ l / 2) (hb : siteDist a.val b.val ≤ u) :
      |I.K a.val b.val - I'.K (p.equiv a).val (p.equiv b).val| ≤
        Dk * Real.exp (-ηk * u) := by
    let m := p.singleton a (l / 2) u hrad.outer ha hrad.margin₁
    let b₀ : neighbourhood ({a.val} : Finset g.X) u :=
      ⟨b.val, (mem_single_neighbourhood _ _ _).2 (by rwa [Bg.PathGeometry.dist_comm])⟩
    have h := hkmatch τ hτ hτle g.fine g'.fine hR hR' I.U I'.U I.K I'.K hI.1 hI'.1
      hI.2.1 hI'.2.1 hI.2.2.1.2.2.2 hI'.2.2.1.2.2.2 hI.2.2.1.1 hI'.2.2.1.1
      hI.2.2.1.2.1 hI'.2.2.1.2.1 p.m.sameGrid s₀ hinc
      a.val (p.equiv a).val u hrad.inc hrad.hessian m rfl b₀
    rw [show (m.equiv b₀).val = (p.equiv b).val from
      (p.singleton_apply a (l / 2) u hrad.outer ha hrad.margin₁ b₀).trans (p.map_eq b)] at h
    exact h
  let y₀ : FinePatch g (g.index x) l := ⟨y, p.mem y (hy.trans (by omega))⟩
  have h := patch_prediction_bound hg hg' p.margin p.m p.side p.same p.cross
    p.regular p.size φ hφ I.K I'.K V V' hV hBc.le hηc hA.le hcsp hB.le hM.le
    (half_pos hηk).le hN.le (show 0 ≤ Dk * Real.exp (-ηk * u) by positivity)
    hCA hAP' hCdec hAdec hAdec'
    (fun z => (hmassA _ z).trans (le_max_left _ _))
    (fun z => (hmassA _ z).trans (le_max_left _ _)) (hmassN _)
    (fun z => (hmass₀ _ z).trans (le_max_right _ _))
    (hMbound g' φ I'.K hI'.2.2.2.1 V') (l / 2) (l / 4) u u hrad.middle hrad.outer
    hrad.margin₁ hrad.margin₂ hK y₀ hy
  change ‖g.predict φ I.K V y - g'.predict φ I'.K V' (p.equiv y₀).val‖ ≤ _ at h
  rw [← p.map_eq y₀] at h
  have hur : (l : ℝ) / 64 ≤ (u : ℝ) := by
    have hL1 : (1 : ℝ) ≤ g.L := by exact_mod_cast (show 1 ≤ g.L by omega)
    have hm := mul_le_mul_of_nonneg_right hL1 (show 0 ≤ (l : ℝ) by positivity)
    have hrad' := hrad.radius
    change (g.L : ℝ) * l / 64 ≤ (u : ℝ) at hrad'
    linarith
  have hdec (d : ℝ) (hd : 0 ≤ d) (hk : 128 * kp ≤ d) :
      Real.exp (-(d / 2) * u) ≤ Real.exp (-kp * l) := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hur hd
    have h₂ := mul_le_mul_of_nonneg_right hk (show 0 ≤ (l : ℝ) by positivity)
    linarith
  have hk₁ : 128 * kp ≤ ηk := by
    dsimp [kp]
    linarith [min_le_left ηk (min csp ηc)]
  have hk₂ : 128 * kp ≤ csp := by
    dsimp [kp]
    linarith [le_trans (min_le_right ηk (min csp ηc)) (min_le_left csp ηc)]
  have hk₃ : 128 * kp ≤ ηc := by
    dsimp [kp]
    linarith [le_trans (min_le_right ηk (min csp ηc)) (min_le_right csp ηc)]
  refine h.trans ?_
  calc
    _ = Bc * B * (Dk * M * N * Real.exp (-(ηk / 2) * u) +
          3 * A * M * B * Real.exp (-(csp / 2) * u) +
          (A * B * M + 1) * Real.exp (-(ηc / 2) * u)) := by
      have he : Real.exp (-ηk * u) * Real.exp (ηk / 2 * u) =
          Real.exp (-(ηk / 2) * u) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]
      ring
    _ ≤ Bc * B * (Dk * M * N * Real.exp (-kp * l) +
          3 * A * M * B * Real.exp (-kp * l) + (A * B * M + 1) * Real.exp (-kp * l)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hdec ηk hηk.le hk₁) (by positivity))
        (mul_le_mul_of_nonneg_left (hdec csp hcsp.le hk₂) (by positivity)))
        (mul_le_mul_of_nonneg_left (hdec ηc hηc.le hk₃) (by positivity))
    _ = _ := by dsimp [Dp]; ring

end SigmaModel.CompactMinimumComparison
