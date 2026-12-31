module

public import SigmaModel.Defs.Hist.Hypotheses
public import SigmaModel.Defs.Pred.Matrix
public import SigmaModel.Statements.Compact.Centres
import SigmaModel.Proofs.Compact.Minimum.Minimum
import SigmaModel.Proofs.Compact.MinimumMatch.Locality
import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
import SigmaModel.Proofs.Pred.Incoming.Regular

/-!
# The regular minimum of one step, P2:L1055–1074, L3766–3774
First derivatives and locality of any family of minima, with constants which depend on the
incoming regularity only. In particular the rate does not depend on the finite-range centres.
-/

public section

open scoped ContDiff Topology

namespace SigmaModel

open SigmaModel.Compact SigmaModel.Pred

namespace GapChainPrediction

/-- Two maps which agree on a chart have the same jets on a smaller one. -/
theorem jet_congr {R n : ℕ} [NeZero R] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} {F G : Config (Site R R) n → E} (h : ∀ V ∈ chart ρ, F V = G V)
    {V : Config (Site R R) n} (hV : V ∈ chart ρ) {m : ℕ} (I : Fin m → Site R R)
    (v : Fin m → Amb n) : jet F V I v = jet G V I v := by
  have hmem : (fun x => (V x : Amb n)) ∈ ambientChart (chart ρ) := by
    refine ⟨fun x => norm_ne_zero_iff.mp (by simp), ?_⟩
    have : (fun x => unitSpin (V x : Amb n) (norm_ne_zero_iff.mp (by simp))) = V := by
      funext x
      exact Subtype.ext (CompactMinimumComparison.hat_coe (V x))
    rw [this]
    exact hV
  have he : normalizedExtension F =ᶠ[𝓝 fun x => (V x : Amb n)] normalizedExtension G := by
    filter_upwards [(CompactMinimumComparison.ambientChart_open ρ).mem_nhds hmem]
      with w ⟨hw, hw'⟩
    rw [normalizedExtension, normalizedExtension, dite_eq_left hw, dite_eq_left hw]
    exact h _ hw'
  have hd := Filter.EventuallyEq.iteratedFDerivWithin_eq (𝕜 := ℝ) (s := Set.univ)
    (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds m
  rw [iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at hd
  unfold jet
  rw [hd]

theorem chart_mono {R n : ℕ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') {V : Config (Site R R) n}
    (hV : V ∈ chart ρ) : V ∈ chart ρ' := fun e => (hV e).trans_le h

/-- P2:L1055–1074 with the distance to the set where the fields differ, P2:L3773. -/
theorem locality_dist {R n : ℕ} [NeZero R] {X : Type*} {τ D η : ℝ} (hD : 0 < D) (hη : 0 < η)
    (S : Config (Site R R) n → Config X n) (x : X) (o : Site R R)
    (h : ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ l : ℕ, D ≤ (l : ℝ) →
      (∀ Y, siteDist o Y ≤ l → V Y = V' Y) →
      ‖(S V x : Amb n) - (S V' x : Amb n)‖ ≤ D * Real.exp (-η * l))
    {V V' : Config (Site R R) n} (hV : V ∈ chart (4 * τ)) (hV' : V' ∈ chart (4 * τ))
    (A : Finset (Site R R)) (hVV : ∀ Y ∉ A, V Y = V' Y) :
    dist (S V x) (S V' x) ≤ (D + 2) * Real.exp (η * (D + 2)) *
      Real.exp (-η * Hist.setDistance {o} A) := by
  set s := Hist.setDistance {o} A with hs
  have hdist : dist (S V x) (S V' x) = ‖(S V x : Amb n) - (S V' x : Amb n)‖ := by
    rw [Subtype.dist_eq, dist_eq_norm]
  have hle : ∀ Y ∈ A, s ≤ siteDist o Y := by
    intro Y hY
    have hne : (({o} : Finset (Site R R)) ×ˢ A).Nonempty :=
      ⟨(o, Y), Finset.mk_mem_product (Finset.mem_singleton_self o) hY⟩
    rw [hs, Hist.setDistance, dite_eq_left hne]
    exact Finset.inf'_le (fun xy : Site R R × Site R R => siteDist xy.1 xy.2)
      (Finset.mk_mem_product (Finset.mem_singleton_self o) hY)
  rw [hdist]
  have hexp : ∀ t : ℝ, Real.exp (η * (D + 2)) * Real.exp (-η * t) =
      Real.exp (η * (D + 2 - t)) := fun t => by rw [← Real.exp_add]; ring_nf
  by_cases hcase : D + 1 ≤ (s : ℝ)
  · have hs1 : 1 ≤ s := by
      have : (0 : ℝ) < s := by linarith
      exact_mod_cast this
    have hcast : ((s - 1 : ℕ) : ℝ) = s - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    have h1 := h V hV V' hV' (s - 1) (by rw [hcast]; linarith) fun Y hY => by
      refine hVV Y fun hYA => ?_
      have := hle Y hYA
      omega
    refine h1.trans ?_
    rw [mul_assoc, hexp, hcast]
    refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith)
    nlinarith
  · have hn : ‖(S V x : Amb n) - (S V' x : Amb n)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_eq_of_mem_sphere]
      norm_num
    refine hn.trans ?_
    rw [mul_assoc, hexp]
    have h1 : 1 ≤ Real.exp (η * (D + 2 - s)) := by
      refine Real.one_le_exp (mul_nonneg hη.le ?_)
      linarith [not_le.mp hcase]
    nlinarith

/-- P2:L1055–1074, L3766–3774. Constants for the first derivative and the locality of every
family of minima of a step. They depend on the incoming regularity and L only; the
finite-range centres and the tests do not enter. -/
theorem minimum_bounds {n : ℕ} (hn : 3 ≤ n) {φ : ℝ → ℝ} (hφ : IsBump φ) {c B a csp agr : ℝ}
    (hc : 0 < c) (hB : 0 < B) (ha : 0 < a) (hcsp : 0 < csp) (hagr : 0 < agr) :
    ∃ L₀ : ℕ, 10 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ M₄ M' : ℝ, 0 < M₄ → 0 < M' →
    ∃ D η τ₀ : ℝ, 0 < D ∧ 0 < η ∧ 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ b : ℝ, (τ ^ 2)⁻¹ ≤ b →
    ∀ (g : Grid) (I : Incoming g n) (M : ℕ → ℝ) (p : ℝ) (s₀ : ℕ), g.Legal → g.L = L → M 4 = M₄ →
      StepRegular τ csp b M M' p I.U I.K → IsQuadratic c B csp I.K →
      g.PredictionBound φ I.K a B → IncrementMatch true τ 1 agr s₀ I.U I.U →
    ∀ Sstar, g.MinimumFamily φ b τ I Sstar →
      g.CentreJetBound (4 * τ) D η Sstar 1 ∧
      ∀ V ∈ chart (4 * τ), ∀ V' ∈ chart (4 * τ), ∀ A : Finset g.Y, A.Nonempty →
        (∀ Y ∉ A, V Y = V' Y) → ∀ x, dist (Sstar V x) (Sstar V' x) ≤
          D * Real.exp (-η * Hist.setDistance {g.index x} A) := by
  have hca : 0 < min c a := lt_min hc ha
  obtain ⟨L₀, hL₀, hmin⟩ := CompactMinimum.proof n hn φ hφ (min c a) B csp hca hB hcsp
  refine ⟨L₀, hL₀, fun L hL M₄ M' hM hM' => ?_⟩
  obtain ⟨C, rate, hC, hrate, hreg⟩ := CutIncomingRegular.proof n hn csp B hcsp hB M₄ M' hM hM'
  have hC1 : 0 < max C 1 := lt_max_of_lt_right one_pos
  obtain ⟨D₁, η₁, τ₁, hD₁, hη₁, hτ₁, -, hmin⟩ := hmin L hL (max C 1) rate hC1 hrate
  obtain ⟨D₂, η₂, τ₂, hD₂, hη₂, hτ₂, -, hloc⟩ := CompactMinimumLocality.proof n hn φ hφ
    (min c a) B csp hca hB hcsp L (hL₀.trans hL) (max C 1) rate agr hC1 hrate hagr
  have hD₃ : 0 < (D₂ + 2) * Real.exp (η₂ * (D₂ + 2)) := by positivity
  refine ⟨D₁ + (D₂ + 2) * Real.exp (η₂ * (D₂ + 2)), min η₁ η₂, min τ₁ τ₂, by positivity,
    lt_min hη₁ hη₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τ hτ hττ b hb g I M p s₀ hg hgL hM4 hstep hquad hpred hinc Sstar hS
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hfine : 3 ≤ g.fine := by
    obtain ⟨h1, h2, h3, -⟩ := hg
    nlinarith
  have hR : IsRegularEnergy τ (max C 1) rate I.U := by
    obtain ⟨r1, r2, r3, r4⟩ := hreg g.fine hfine b τ p M hb0 hτ hM4 I.U I.K hstep hquad.2.2.2
    refine ⟨r1, r2, fun q hq m hm hm' I' v hv => (r3 q hq m hm hm' I' v hv).trans ?_,
      fun q hq q' hq' m hm hm' I' v hv j s hs => (r4 q hq q' hq' m hm hm' I' v hv j s hs).trans ?_⟩
    all_goals exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  have hQ : IsQuadratic (min c a) B csp I.K := by
    refine ⟨hquad.1, hquad.2.1, fun f => le_trans ?_ (hquad.2.2.1 f), hquad.2.2.2⟩
    refine mul_le_mul_of_nonneg_right (by linarith [min_le_left c a]) ?_
    unfold dirichlet
    positivity
  have hPB : g.PredictionBound φ I.K (min c a) B := fun x Y μ => (hpred x Y μ).trans <| by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
    have h1 := min_le_right c a
    have h2 : (0 : ℝ) ≤ siteDist (g.index x) Y := Nat.cast_nonneg _
    nlinarith
  have hI : IncrementMatch true τ (max C 1) agr s₀ I.U I.U :=
    fun A A' s hs m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8 =>
      (hinc A A' s hs m hm q₀ q₁ v₀ v₁ h1 h2 h3 h4 h5 h6 h7 h8).trans <| by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  obtain ⟨hdom, S₀, -, huniq, -, -, -, hjet, -⟩ := hmin τ hτ (hττ.trans (min_le_left _ _)) b hb
    g hg hgL I hR hstep.2.2.1 hQ hPB
  have hSS : ∀ V ∈ chart (8 * τ), Sstar V = S₀ V := fun V hV => huniq V hV _ (hS V hV)
  have hη : ∀ (t : ℕ) (η' : ℝ), min η₁ η₂ ≤ η' → Real.exp (-η' * t) ≤
      Real.exp (-min η₁ η₂ * t) := fun t η' h => by
    refine Real.exp_le_exp.mpr ?_
    have h2 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    nlinarith
  refine ⟨?_, ?_⟩
  · intro V hV x m hm hm' J v hv
    have hV8 : V ∈ chart (8 * τ) := chart_mono (by linarith) hV
    rw [jet_congr (G := fun W => (S₀ W x : Amb n)) (ρ := 8 * τ)
      (fun W hW => by rw [hSS W hW]) hV8]
    refine (hjet V hV8 x m hm (hm'.trans (by norm_num)) J v hv).trans ?_
    exact mul_le_mul (by linarith) (hη _ _ (min_le_left _ _)) (Real.exp_nonneg _)
      (by positivity)
  · intro V hV V' hV' A _ hVV x
    refine (locality_dist hD₂ hη₂ Sstar x (g.index x) (fun W hW W' hW' l hl h =>
      hloc τ hτ (hττ.trans (min_le_right _ _)) s₀ b hb g I hg hgL
        ⟨hR, hstep.2.2.1, hQ, hPB, hI⟩ hdom Sstar hS W hW W' hW' x l hl
          fun Y hY => h Y (by exact_mod_cast hY)) hV hV' A hVV).trans ?_
    exact mul_le_mul (by linarith) (hη _ _ (min_le_right _ _)) (Real.exp_nonneg _)
      (by positivity)

end GapChainPrediction

end SigmaModel
