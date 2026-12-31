module

public import YMFlow.Lib.Laplace.RQ18
public import YMFlow.Lib.Laplace.RQ13

/-!
# Laplace's method applies on a torus

From the critical-field facts on one torus (unique critical point `U_*(V)` in the region of radius `c₀`, with
`|U_*(V)_e| ≤ c₀/2`, Hessian in exponential coordinates `≥ c_H` on the ball of radius `2c₀`, smooth dependence
on `V`): the phase `phiT`, the critical coordinates `θ_P(B) cfun(B)` (cut off in `B`) and the amplitude `ampT`
satisfy `LapSetup` with `R = R(c₀)`, `K = {‖y_f‖ ≤ 2c₀}`, `ρ = c₀/2`, `λ = c_H`.

Taken from `YMFlow.M3.Proofs.Reproduction.TLap`, only the declarations
that the requested files need.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology

namespace YMFlow.Lib.Laplace

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem norm_extL_le_of_kc {b : ℕ} {L : ℕ+} {y : EuclideanSpace ℝ (FreeT b L × LieIdx N)} {a : ℝ} (ha : 0 ≤ a)
    (hy : y ∈ kcSet b L N a) (e : Link (Torus L)) : ‖extL b L y e‖ ≤ a := by
  by_cases he : inTreeT b e
  · rw [extL_tree y he, norm_zero]; exact ha
  · exact hy ⟨e, he⟩

/-- **The data of Laplace's method on a torus.** -/
theorem exists_lapSetup (H : HaarChart N) (K : Construction N ε) {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (W0 : LocalAction N c Cj) (Lc : ℕ+) {c₀ r' cH η : ℝ} (hc₀ : 0 < c₀) (hH : 4 * c₀ < H.r)
    (hδ : 4 * c₀ ≤ K.δ₀ / 4) (hη : ∀ V : SU N, absSU V ≤ η → expSU (logSU V) = V) (hc₀η : c₀ / 2 ≤ η)
    (hr' : 0 < r') (hcH : 0 < cH)
    (hex : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃! U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 c₀ V U)
    (hhalf : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∀ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 c₀ V U → ∀ e, absSU (U e) ≤ c₀ / 2)
    (hhess : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∀ A₀ : Field (Torus (K.fineSide Lc)) (Lie N), (∀ e, inTreeT K.b e → A₀ e = 0) → (∀ e, ‖A₀ e‖ ≤ 2 * c₀) →
        _root_.YMFlow.M2.HessGeT (hessExpT K W0 V A₀) cH)
    (hsm : ∀ Ustar : Field (Torus Lc) (SU N) → Field (Torus (K.fineSide Lc)) (SU N),
      _root_.YMFlow.M2.IsCritFamT K W0 c₀ r' Ustar →
        ∀ V₀ : Field (Torus Lc) (SU N), (∀ f, absSU (V₀ f) < r') →
          ∀ (e : Link (Torus (K.fineSide Lc))) (α : LieIdx N) (j : ℕ),
            SmoothSlicesAt j (_root_.YMFlow.M2.coarseChart
              (fun V => inner ℝ (lieBasis N α) (logSU (Ustar V e))) V₀) 0) :
    ∃ (θ : ContDiffBump (0 : Lie N))
      (cc : Field (Torus Lc) (Lie N) → EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)) (r₀ r₁ : ℝ),
      LapSetup (phiT K W0 Lc θ) cc (ampT H K W Lc θ) (regionR K.b (K.fineSide Lc) N c₀ c₀)
        (kcSet K.b (K.fineSide Lc) N (2 * c₀)) r₀ r₁ (c₀ / 2) cH ∧ 2 * c₀ ≤ θ.rIn ∧
      ∀ a > 0, ∃ r > 0, r ≤ r₀ ∧ ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r, ‖cc B‖ ≤ a := by
  have hN : 0 < N := by have := K.two_le_N; omega
  set θ : ContDiffBump (0 : Lie N) := ⟨5 * c₀ / 2, 3 * c₀, by positivity, by linarith⟩ with hθdef
  have hθin : θ.rIn = 5 * c₀ / 2 := rfl
  have hθout : θ.rOut = 3 * c₀ := rfl
  have hθδ : θ.rOut < K.δ₀ / 4 := by rw [hθout]; linarith
  set θP : ContDiffBump (0 : Field (Torus Lc) (Lie N)) := ⟨r' / 4, r' / 2, by positivity, by linarith⟩ with hθPdef
  have hθPin : θP.rIn = r' / 4 := rfl
  have hθPout : θP.rOut = r' / 2 := rfl
  have hexs : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 c₀ V U := fun V hV => (hex V hV).exists
  have habs : ∀ (B : Field (Torus Lc) (Lie N)) f, absSU (expSU (B f)) ≤ ‖B‖ := fun B f =>
    (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (norm_le_pi_norm B f)
  have hcf : ∀ B : Field (Torus Lc) (Lie N), ‖B‖ < r' →
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cfun K W0 c₀ Lc) B := fun B hB =>
    contDiffAt_cfun H K W0 Lc hexs hsm fun f => (habs B f).trans_lt hB
  set cc := fun B => θP B • cfun K W0 c₀ Lc B with hcc
  have hccd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) cc := by
    refine contDiff_cutoff_smul (isOpen_ball (x := (0 : Field (Torus Lc) (Lie N))) (ε := r')) θP.contDiff (fun B hB => (hcf B ?_).contDiffWithinAt) ?_
    · simpa using hB
    · rw [θP.tsupport_eq, hθPout]; exact closedBall_subset_ball (by linarith)
  have h0 : cfun K W0 c₀ Lc 0 = 0 :=
    cfun_zero H K W0 hc₀.le Lc (hex 1 fun f => by
      rw [Pi.one_apply, YMFlow.Lib.SUChart.absSU_one' hN]; exact hr'.le)
  have hcont : ContinuousAt (cfun K W0 c₀ Lc) 0 := (hcf 0 (by simpa using hr')).continuousAt
  have hsmall : ∀ a > 0, ∃ δ > 0, ∀ B : Field (Torus Lc) (Lie N), ‖B‖ < δ → ‖cfun K W0 c₀ Lc B‖ < a := by
    intro a ha
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hcont a ha
    refine ⟨δ, hδ, fun B hB => ?_⟩
    have := h (x := B) (by simpa using hB)
    simpa [h0] using this
  obtain ⟨δc, hδc, hδc'⟩ := hsmall (c₀ / 2) (by positivity)
  set r₁ := min (δc / 2) (r' / 8) with hr₁def
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hcc1 : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁, cc B = cfun K W0 c₀ Lc B := by
    intro B hB
    have : θP B = 1 := θP.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right] at hB ⊢
      rw [hθPin]; linarith [min_le_right (δc / 2) (r' / 8)])
    simp only [hcc, this, one_smul]
  have hBf : ∀ B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁,
      ‖cfun K W0 c₀ Lc B‖ ≤ c₀ / 2 ∧ ∀ f, absSU (expField B f) ≤ r' := by
    intro B hB
    rw [mem_closedBall, dist_zero_right] at hB
    refine ⟨(hδc' B ?_).le, fun f => (habs B f).trans ?_⟩
    · linarith [min_le_left (δc / 2) (r' / 8)]
    · linarith [min_le_right (δc / 2) (r' / 8)]
  have hsmallc : ∀ {y : EuclideanSpace ℝ (FreeT K.b (K.fineSide Lc) × LieIdx N)}, ‖y‖ ≤ c₀ / 2 →
      ∀ e, ‖extL K.b (K.fineSide Lc) y e‖ ≤ c₀ / 2 := fun hy e => (norm_extL_le _ e).trans hy
  refine ⟨θ, cc, r₁ / 2, r₁,
    { hφ := contDiff_phiT H K W0 Lc θ hθδ
      hc := hccd
      hA := contDiff_ampT H K W Lc θ (by rw [hθout]; linarith)
      hAe := ampT_even H K W Lc θ
      hr₀ := by positivity
      hr := by linarith
      hρ := by positivity
      hlam := hcH
      hR := (isClosed_regionR _ _ _ _ _).measurableSet
      hRK := regionR_subset_kcSet _ _ _ _ _
      hKc := isCompact_kcSet _ _ _ _
      hKcv := convex_kcSet _ _ _ _
      crit := ?_
      conv := ?_
      hball := ?_
      pos := ?_ }, by rw [hθin]; linarith, ?_⟩
  · intro B hB
    obtain ⟨hcB, hV⟩ := hBf B hB
    have hcrit := ustarT_spec K W0 c₀ Lc (hexs _ hV)
    have hEq := expField_extL_cfun K W0 Lc hη hc₀η hcrit (hhalf _ hV _ hcrit)
    rw [hcc1 B hB]
    refine crit_phiT H K W0 Lc θ hθδ (fun f => ?_) (fun e => ?_) B (by rw [hEq]; exact hcrit)
    · rw [hθin]; linarith [hsmallc hcB f.1]
    · linarith [hsmallc hcB e]
  · intro B hB y hy v
    obtain ⟨-, hV⟩ := hBf B hB
    refine conv_phiT H K W0 Lc θ hθδ (fun f => ?_) B
      (hhess _ hV _ (fun e he => extL_tree y he) (norm_extL_le_of_kc (by positivity) hy)) v
    rw [hθin]; linarith [hy f]
  · intro B hB
    rw [hcc1 B hB]
    exact closedBall_subset_regionR hN le_rfl (by linarith) (hBf B hB).1
  · intro B hB
    have hcB := (hBf B hB).1
    rw [hcc1 B hB]
    have hcut : prodCut θ (cfun K W0 c₀ Lc B) = 1 :=
      prodCut_eq_one θ fun f => by rw [hθin]; linarith [hsmallc hcB f.1]
    simp only [ampT, hcut, one_mul]
    refine mul_pos (Finset.prod_pos fun f _ => H.J_pos _ ?_) (Real.exp_pos _)
    rw [mem_ball, dist_zero_right]; linarith [hsmallc hcB f.1]
  · intro a ha
    obtain ⟨δa, hδa, hδa'⟩ := hsmall a ha
    refine ⟨min (δa / 2) (r₁ / 2), lt_min (by positivity) (by positivity), min_le_right _ _, fun B hB => ?_⟩
    have hB' : B ∈ closedBall (0 : Field (Torus Lc) (Lie N)) r₁ := by
      rw [mem_closedBall, dist_zero_right] at hB ⊢; linarith [min_le_right (δa / 2) (r₁ / 2)]
    rw [hcc1 B hB']
    rw [mem_closedBall, dist_zero_right] at hB
    exact (hδa' B (by linarith [min_le_left (δa / 2) (r₁ / 2)])).le

end YMFlow.Lib.Laplace
