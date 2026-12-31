module

public import SigmaModel.Defs.Del.Chain
public import SigmaModel.Proofs.Compact.Minimum.Minimum
public import SigmaModel.Proofs.Compact.MinimumMatch.Locality
public import SigmaModel.Proofs.Pred.Incoming.Regular
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# DelResidualBridge: the minimum in the moving chart (P2:L3766–3769)

Continuity of the compact minimum on the enlarged chart and its exponential locality at
identical positions, from `CompactMinimum` and `CompactMinimumLocality`.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred SigmaModel.Hist

/-- The regularity bounds may be weakened. -/
theorem isRegularEnergy_mono {R n : ℕ} [NeZero R] {τ C C' rate : ℝ}
    {U : Config (Site R R) n → ℝ} (h : IsRegularEnergy τ C rate U) (hC : C ≤ C') :
    IsRegularEnergy τ C' rate U := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun q hq m hm hm' I v hv => ?_,
    fun q hq q' hq' m hm hm' I v hv j s hs => ?_⟩
  · exact (h3 q hq m hm hm' I v hv).trans
      (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _))
  · exact (h4 q hq q' hq' m hm hm' I v hv j s hs).trans
      (mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _))

/-- The matching of increments may be weakened in its constant. -/
theorem incrementMatch_mono {R R' n : ℕ} [NeZero R] [NeZero R'] {same : Bool}
    {τ C C' rate : ℝ} {s₀ : ℕ} {U : Config (Site R R) n → ℝ}
    {U' : Config (Site R' R') n → ℝ} (h : IncrementMatch same τ C rate s₀ U U') (hC : C ≤ C') :
    IncrementMatch same τ C' rate s₀ U U' := by
  intro A A' s hs m hm q₀ q₁ v₀ v₁ h0 h1 h2 h3 h4 h5 h6 h7
  refine (h A A' s hs m hm q₀ q₁ v₀ v₁ h0 h1 h2 h3 h4 h5 h6 h7).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))
    (Real.exp_nonneg _)

/-- A configuration map whose ambient extension is smooth on a chart is continuous there. -/
theorem continuousOn_spin {Y : Type} [Fintype Y] {n : ℕ} {S : Config Y n → Sph n}
    {D : Set (Config Y n)}
    (h : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension (fun V => (S V : Amb n)))
      (ambientChart D)) :
    ContinuousOn S D := by
  have hamb : Continuous (fun q : Config Y n => fun x => (q x : Amb n)) :=
    continuous_pi fun x => continuous_subtype_val.comp (continuous_apply x)
  have h1 := h.continuousOn.comp hamb.continuousOn
    fun q (hq : q ∈ D) => CompactLocalCentres.ambientChart_coe _ q hq
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 (h1.congr fun q _ => ?_)
  exact (CompactLocalCentres.normalizedExtension_coe (fun V => (S V : Amb n)) q).symm

/-- Exponential decay in the distance to the changed set, from agreement on balls. -/
private theorem decay_of_balls {δ D η : ℝ} (hD : 0 < D) (hη : 0 < η) (hδ : δ ≤ 2) (s : ℕ)
    (h : ∀ l : ℕ, l < s → D ≤ l → δ ≤ D * Real.exp (-η * l)) :
    δ ≤ (D * Real.exp η + 2 * Real.exp (η * (D + 2))) * Real.exp (-η * s) := by
  rw [add_mul]
  by_cases hs : D + 2 ≤ s
  · have h1 : 1 ≤ s := by
      have : (1 : ℝ) ≤ s := by linarith
      exact_mod_cast this
    have hl : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
    have h2 := h (s - 1) (by omega) (by rw [hl]; linarith)
    have h3 : D * Real.exp (-η * ((s - 1 : ℕ) : ℝ)) = D * Real.exp η * Real.exp (-η * s) := by
      rw [mul_assoc, ← Real.exp_add, hl]
      ring_nf
    have h4 : 0 ≤ 2 * Real.exp (η * (D + 2)) * Real.exp (-η * s) := by positivity
    linarith
  · have h1 : 1 ≤ Real.exp (η * (D + 2)) * Real.exp (-η * s) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    have h2 : 0 ≤ D * Real.exp η * Real.exp (-η * s) := by positivity
    nlinarith

theorem setDistance_le {R : ℕ} (x y : Site R R) {A : Finset (Site R R)} (hy : y ∈ A) :
    Hist.setDistance {x} A ≤ siteDist x y := by
  have hm : (x, y) ∈ ({x} : Finset (Site R R)) ×ˢ A := by simp [hy]
  unfold Hist.setDistance
  rw [dite_eq_left ⟨_, hm⟩]
  exact Finset.inf'_le (fun p => siteDist p.1 p.2) hm

/-- Continuity on the enlarged chart, closeness to the normalised prediction and exponential
locality of every minimum family, with constants fixed before the chart radius. -/
theorem minimum_control (φ : ℝ → ℝ) (hφ : IsBump φ) (c B a csp agr : ℝ) (hc : 0 < c)
    (hB : 0 < B) (ha : 0 < a) (hcsp : 0 < csp) (hagr : 0 < agr) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ (M : ℕ → ℝ) (M' : ℝ), (∀ m, 0 < M m) → 0 < M' →
    ∃ D τ₀ Cl η : ℝ, 0 < D ∧ 0 < τ₀ ∧ 0 < Cl ∧ 0 < η ∧
    ∀ (g : Grid) (I : Incoming g 3) (τ b p : ℝ) (s₀ : ℕ),
      g.Legal → g.L = L → 0 < τ → τ ≤ τ₀ → (τ ^ 2)⁻¹ ≤ b →
      StepRegular τ csp b M M' p I.U I.K → IsQuadratic c B csp I.K →
      g.PredictionBound φ I.K a B → IncrementMatch true τ 1 agr s₀ I.U I.U →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
      (∀ x, ContinuousOn (fun V => Sstar V x) (chart (8 * τ))) ∧
      (∀ V ∈ chart (8 * τ), ∀ x, ‖(Sstar V x : Amb 3) - g.T φ I.K V x‖ ≤ D * τ ^ 3) ∧
      ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ A : Finset g.Y, A.Nonempty →
        (∀ Y ∉ A, V Y = V' Y) → ∀ x, dist (Sstar V x) (Sstar V' x) ≤
          Cl * Real.exp (-η * Hist.setDistance {g.index x} A) := by
  have hcm : 0 < min c a := lt_min hc ha
  obtain ⟨L₁, hL₁, hmin⟩ := CompactMinimum.proof 3 le_rfl φ hφ (min c a) B csp hcm hB hcsp
  refine ⟨L₁, hL₁, fun L hL M M' hM hM' => ?_⟩
  obtain ⟨Cu, au, hCu, hau, hreg⟩ :=
    CutIncomingRegular.proof 3 le_rfl csp B hcsp hB (M 4) M' (hM 4) hM'
  have hC : 0 < max Cu 1 := lt_max_of_lt_right one_pos
  obtain ⟨D₁, η₁, τ₁, hD₁, _, hτ₁, _, hmin⟩ := hmin L hL (max Cu 1) au hC hau
  obtain ⟨D₂, η₂, τ₂, hD₂, hη₂, hτ₂, _, hloc⟩ := CompactMinimumLocality.proof 3 le_rfl φ hφ
    (min c a) B csp hcm hB hcsp L (hL₁.trans hL) (max Cu 1) au agr hC hau hagr
  refine ⟨D₁, min τ₁ τ₂, D₂ * Real.exp η₂ + 2 * Real.exp (η₂ * (D₂ + 2)), η₂, hD₁,
    lt_min hτ₁ hτ₂, by positivity, hη₂, ?_⟩
  intro g I τ b p s₀ hg hgL hτ hττ hb hstep hK hP hinc Sstar hS
  have hb0 : 0 < b := (inv_pos.mpr (pow_pos hτ 2)).trans_le hb
  have h3 : 3 ≤ g.fine := by
    have h1 := Nat.mul_le_mul hg.2.1 hg.1
    have h2 := hg.2.2.1
    omega
  have hU : IsRegularEnergy τ (max Cu 1) au I.U :=
    isRegularEnergy_mono (hreg g.fine h3 b τ p M hb0 hτ rfl I.U I.K hstep hK.2.2.2)
      (le_max_left _ _)
  have hQ : IsQuadratic (min c a) B csp I.K := by
    obtain ⟨h1, h2, h3, h4⟩ := hK
    refine ⟨h1, h2, fun f => le_trans ?_ (h3 f), h4⟩
    have : 0 ≤ dirichlet f := Finset.sum_nonneg fun _ _ => sq_nonneg _
    gcongr
    exact min_le_left _ _
  have hP' : g.PredictionBound φ I.K (min c a) B := fun x Y μ => by
    refine (hP x Y μ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)
  obtain ⟨hdom, S', _, huniq, hnear, _, hsm, _⟩ := hmin τ hτ (hττ.trans (min_le_left _ _)) b hb
    g hg hgL I hU hstep.2.2.1 hQ hP'
  have heq : ∀ V ∈ chart (8 * τ), Sstar V = S' V := fun V hV => huniq V hV _ (hS V hV)
  refine ⟨fun x => (continuousOn_spin (hsm x)).congr fun V hV => by rw [heq V hV],
    fun V hV x => by rw [heq V hV]; exact hnear V hV x, ?_⟩
  intro V hV V' hV' A _ hagree x
  have hvalid : I.Valid φ τ (max Cu 1) au (min c a) B csp agr s₀ :=
    ⟨hU, hstep.2.2.1, hQ, hP', incrementMatch_mono hinc (le_max_right _ _)⟩
  have hdom' : g.CoordinateDomain (n := 3) φ I.K τ := hdom
  refine decay_of_balls hD₂ hη₂ ?_ _ fun l hl hDl => ?_
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    norm_num
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine hloc τ hτ (hττ.trans (min_le_right _ _)) s₀ b hb g I hg hgL hvalid hdom' Sstar hS
      V hV V' hV' x l hDl fun Y hY => hagree Y fun hYA => ?_
    exact absurd ((setDistance_le (g.index x) Y hYA).trans (Nat.cast_le.mp hY)) (not_le.mpr hl)

end SigmaModel.DelResidualBridge
