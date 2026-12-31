module

public import Phi44Eps.Proofs.S9.Transfer.StateProcess
import Phi44Eps.Proofs.S9.Transfer.Ito

/-!
# Itô's formula for the truncated source

The first step of e.src.transfer (line 3200) in both situations: for a family with `r ∂_r T_r = Θ_r` and a factor `ψ` with finite support,
`∂ˡT_b(ψh)[ψq] = E[∂ˡT_a(ψk_a)[ψw_a]] + ∫_a^b E[cutForcing_r] dr/r` (`truncated_formula`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open PathPosed MeanIto

variable {l : ℕ} {Λ : Finset Site} {T Θ : ℝ → SourceJet} {a b : ℝ} {n₀ N : ℕ}

theorem TameFamily.reverse (hT : TameFamily T a b n₀ N) : TameFamily (fun t => T (b - t)) 0 (b - a) n₀ N := by
  refine ⟨fun t ht => hT.jet _ (mem_reverse ht), fun n hn hn' => ?_, fun n hn h hh q hq => ?_⟩
  · obtain ⟨p, C, hC⟩ := hT.bound n hn hn'
    exact ⟨p, C, fun t ht => hC _ (mem_reverse ht)⟩
  · exact (hT.cont n hn h hh q hq).comp (by fun_prop) fun t ht => mem_reverse ht

/-- The derivative of a linear family is linear. -/
theorem linear_of_deriv {n : ℕ} (hn : 1 ≤ n) (hT : TameFamily T a b n₀ N) (hd : ∀ r ∈ Set.Ioo a b, ∀ h, IsSource h → ∀ q : Fin n → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => T r n h q) (r⁻¹ * Θ r n h q) r)
    (ha : 0 < a) {r : ℝ} (hr : r ∈ Set.Ioo a b) {h : Field} (hh : IsSource h) : IsLinearAt (Θ r) n h := by
  classical
  intro q hq i u v c d hu hv
  have hr0 : 0 < r := ha.trans hr.1
  have hup {w : Field} (hw : w.support.Finite) (j : Fin n) : (Function.update q i w j).support.Finite := by
    by_cases hj : j = i
    · subst hj; simpa using hw
    · simpa [hj] using hq j
  have huv : (c • u + d • v).support.Finite := ((hu.subset (Function.support_const_smul_subset c u)).union (hv.subset (Function.support_const_smul_subset d v))).subset (Function.support_add _ _)
  have h1 := hd r hr h hh _ (hup huv)
  have h2 := ((hd r hr h hh _ (hup hu)).const_mul c).add ((hd r hr h hh _ (hup hv)).const_mul d)
  have h3 : (fun r => T r n h (Function.update q i (c • u + d • v))) =ᶠ[𝓝 r] fun r => c * T r n h (Function.update q i u) + d * T r n h (Function.update q i v) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs using hT.linear (Set.Ioo_subset_Icc_self hs) hn hh q hq i u v c d hu hv
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  have h5 : r⁻¹ * Θ r n h (Function.update q i (c • u + d • v)) = r⁻¹ * (c * Θ r n h (Function.update q i u) + d * Θ r n h (Function.update q i v)) := by rw [h4]; ring
  exact mul_left_cancel₀ (inv_ne_zero hr0.ne') h5

private theorem simple_inl : Simple (Sum.inl : Fin l → Fin l ⊕ Site) := fun _ _ _ h h' => Sum.inl_injective (h.trans h'.symm)

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Q : ℝ → Site → ℝ} {h : Field} {q : Fin l → Field} {𝓕 : Filtration ℝ m} {M k β : ℝ → Ω → Field} {w ρ : Fin l → ℝ → Ω → Field}
  {A : ℝ → Ω → ℝ}

/-- **Itô's formula for the truncated source**, in the time `t = b - r`. -/
private theorem formula_reversed (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ha : 0 < a) (hab : a ≤ b) (hl : 1 ≤ l) (hT : TameFamily T a b (l + 3) N) (hN : 4 * (l + 3) ≤ N)
    (hd : ∀ r ∈ Set.Ioo a b, ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => T r l h q) (r⁻¹ * Θ r l h q) r)
    (hΘ : ∃ (N' p : ℕ) (C : ℝ), 4 * l ≤ N' ∧ ∀ r ∈ Set.Ioo a b, JetBound (Θ r) l N' p C) (hQ : ∀ r x, Q r (-x) = Q r x) (hQc : ∀ x, ContinuousOn (fun r => Q r x) (Set.Icc a b)) {ψ : Site → ℝ} (hψ : ∀ x, x ∉ Λ → ψ x = 0) :
    IntervalIntegrable (fun t => ∫ ω, -((b - t)⁻¹ * cutForcing Q T Θ ψ (b - t) (k (b - t) ω) (β (b - t) ω) (fun i => w i (b - t) ω) fun i => ρ i (b - t) ω) ∂P) volume 0 (b - a) ∧
      ∫ ω, T a l (cutField ψ (k a ω)) (fun i => cutField ψ (w i a ω)) ∂P = (∫ ω, T b l (cutField ψ (k b ω)) (fun i => cutField ψ (w i b ω)) ∂P) +
        ∫ t in (0 : ℝ)..(b - a), ∫ ω, -((b - t)⁻¹ * cutForcing Q T Θ ψ (b - t) (k (b - t) ω) (β (b - t) ω) (fun i => w i (b - t) ω) fun i => ρ i (b - t) ω) ∂P := by
  classical
  have hab' : 0 ≤ b - a := sub_nonneg.2 hab
  have hpos {t : ℝ} (ht : t ∈ Set.Icc 0 (b - a)) : 0 < b - t := ha.trans_le (mem_reverse ht).1
  let s : Fin l → Fin l ⊕ Site := Sum.inl
  have hT' := hT.reverse
  obtain ⟨G₁, G₂, hG₁, hG₂, hf1, hf2, hc1, hc2, C₁, k₁, hC₁, hb⟩ := Good.derivatives (D := Set.Icc 0 (b - a)) (F := fun t => jetFun (Λ := Λ) (T (b - t)) l s) (F₁ := fun p t => jetPartial (T (b - t)) l s p) (F₂ := fun p q t => jetPartial₂ (T (b - t)) l s p q)
    (good_jetPartial hT' hl (by omega) (by omega) simple_inl) (good_jetPartial₂ hT' hl le_rfl hN simple_inl) (fun t ht => hasPartials_jetFun (hT'.jet t ht) hl simple_inl) fun p t ht => hasPartials_jetPartial (hT'.jet t ht) hl simple_inl p
  have g0 : Good (Set.Icc 0 (b - a)) fun t => jetFun (Λ := Λ) (T (b - t)) l s := good_jetFun hT' hl (by omega) (by omega) simple_inl
  obtain ⟨N', p', C', hN', hΘ⟩ := hΘ
  obtain ⟨C₀, k₀, hC₀, h0⟩ := g0.bound
  obtain ⟨C₂, k₂, hC₂, h2⟩ := polyBound_of_jetBound (Λ := Λ) (T := Θ) (D := Set.Ioo a b) hl (fun r hr h hh => linear_of_deriv hl hT hd ha hr hh) hΘ hN' s
  let Gt : ℝ → (Coord l Λ → ℝ) → ℝ := fun t z => -((b - t)⁻¹ * jetFun (Θ (b - t)) l s z)
  let Z : ℝ → Ω → Coord l Λ → ℝ := fun t ω => state Λ ψ (k (b - t) ω) fun i => w i (b - t) ω
  let β' : ℝ → Ω → Coord l Λ → ℝ := fun t ω => (b - t)⁻¹ • state Λ ψ (β (b - t) ω) fun i => ρ i (b - t) ω
  let S : ℝ → Matrix (Coord l Λ) (Coord l Λ) ℝ := fun t p q => noiseFactor Λ l ψ p * noiseFactor Λ l ψ q * (Q (b - t) (p.2 - q.2) / (b - t))
  have hIoo {t : ℝ} (ht : t ∈ Set.Ioo 0 (b - a)) : b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have key := itoMean_rough (P := P) (𝓕 := 𝓕) (T := b - a) (S := S) (M := fun t ω p => noiseFactor Λ l ψ p * M (b - t) ω p.2) (Z := Z) (β := β') (G := fun t => jetFun (T (b - t)) l s) (Gt := Gt) (G₁ := G₁) (G₂ := G₂) hab'
    (fun x y => continuousOn_const.mul (((hQc _).comp (by fun_prop) fun t ht => mem_reverse ht).div (by fun_prop) fun t ht => (hpos ht).ne')) (hX.noise (Coord l Λ) (fun p => p.2) (noiseFactor Λ l ψ))
    (fun t ht => ⟨measurable_state (hX.adapted_path t ht) fun i => hX.adapted_tangent i t ht, measurable_smul_state (hX.adapted_drift t ht) (fun i => hX.adapted_response i t ht) _⟩)
    (by
      have h1 : Measurable fun p : ℝ × Ω => state Λ ψ (β (b - p.1) p.2) fun i => ρ i (b - p.1) p.2 :=
        measurable_state (fun x => (hX.measurable_drift x).comp (by fun_prop : Measurable fun p : ℝ × Ω => (b - p.1, p.2))) fun i x => (hX.measurable_response i x).comp (by fun_prop : Measurable fun p : ℝ × Ω => (b - p.1, p.2))
      exact (by fun_prop : Measurable fun p : ℝ × Ω => (b - p.1)⁻¹).smul h1)
    ((hX.moments_state ψ Λ).comp fun t ht => mem_reverse ht)
    (by
      have h1 := (hX.moments_drift ψ Λ).comp (f := fun t => b - t) fun t ht => mem_reverse ht
      refine (BddMoments.const_mul (X := fun t ω => ‖state Λ ψ (β (b - t) ω) fun i => ρ i (b - t) ω‖) (by simpa using h1.npow 1) a⁻¹).mono (fun t ht => ?_) fun t ht => .of_forall fun ω => ?_
      · exact ((measurable_smul_state (hX.adapted_drift t ht) (fun i => hX.adapted_response i t ht) _).mono (𝓕.le t) le_rfl).aestronglyMeasurable
      · have := inv_anti₀ ha (mem_reverse ht).1
        simp only [β']
        rw [norm_smul, norm_mul, norm_norm, norm_inv, norm_inv, Real.norm_of_nonneg (hpos ht).le, Real.norm_of_nonneg ha.le]
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
    (hX.equation_state ha hab ψ Λ) g0.cont
    (fun t ht z => by
      have h1 := hd (b - t) (hIoo ht) _ (isSource_of_finite (finite_embed z none)) (fun i => slot z (s i)) fun i => finite_slot z _
      have h2 := HasDerivAt.comp_const_sub b t h1
      simpa only [Gt, jetFun] using h2)
    hf1 hf2 hc1 hc2 (C := C₀ + C₁ + a⁻¹ * C₂) (p := k₀ + k₁ + k₂) (by positivity) ?_ ?_ ?_ ?_
  · have e (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) (ω : Ω) : itoTerm S Z β' Gt G₁ G₂ t ω = -((b - t)⁻¹ * cutForcing Q T Θ ψ (b - t) (k (b - t) ω) (β (b - t) ω) (fun i => w i (b - t) ω) fun i => ρ i (b - t) ω) := by
      have e1 := sum_jetPartial (hT.jet _ (mem_reverse ht)) hl hψ (k (b - t) ω) (β (b - t) ω) (fun i => w i (b - t) ω) (fun i => ρ i (b - t) ω) (b - t)⁻¹
      have e2 : ∑ p : Coord l Λ, ∑ q : Coord l Λ, noiseFactor Λ l ψ p * noiseFactor Λ l ψ q * (Q (b - t) (p.2 - q.2) / (b - t)) * jetPartial₂ (T (b - t)) l Sum.inl q p (state Λ ψ (k (b - t) ω) fun i => w i (b - t) ω) = _ :=
        sum_jetPartial₂ (T := T (b - t)) hψ (k (b - t) ω) (fun i => w i (b - t) ω) (hQ (b - t)) (b - t)
      simp only [itoTerm, hG₁, hG₂, Z, Gt, S, β', Pi.smul_apply, smul_eq_mul, s]
      rw [e1, e2, jetFun_state _ hψ, cutForcing]
      ring
    have e' (t : ℝ) (ht : t ∈ Set.Icc 0 (b - a)) := integral_congr_ae (μ := P) (.of_forall (e t ht))
    have v (t : ℝ) (ω : Ω) : jetFun (T (b - t)) l s (Z t ω) = T (b - t) l (cutField ψ (k (b - t) ω)) fun i => cutField ψ (w i (b - t) ω) := jetFun_state _ hψ _ _
    obtain ⟨k1, k2⟩ := key
    constructor
    · refine k1.congr fun t ht => ?_
      rw [Set.uIoc_of_le hab'] at ht
      exact e' t (Set.Ioc_subset_Icc_self ht)
    · simp only [v] at k2
      simp only [sub_sub_cancel, sub_zero] at k2
      rw [k2]
      congr 1
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab'] at ht
      exact e' t ht
  all_goals intro t ht z
  all_goals have hz : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  all_goals have h9 : 0 ≤ a⁻¹ * C₂ := mul_nonneg (inv_nonneg.2 ha.le) hC₂
  all_goals have hz0 : 0 ≤ (1 + ‖z‖) ^ (k₀ + k₁ + k₂) := by positivity
  · have h3 := h2 (b - t) (hIoo ht) z
    have h4 := inv_anti₀ ha (mem_reverse (Set.Ioo_subset_Icc_self ht)).1
    have h5 := hpos (Set.Ioo_subset_Icc_self ht)
    simp only [Gt]
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 h5)]
    calc _ ≤ a⁻¹ * (C₂ * (1 + ‖z‖) ^ k₂) := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
      _ ≤ a⁻¹ * (C₂ * (1 + ‖z‖) ^ (k₀ + k₁ + k₂)) := by gcongr; omega
      _ = a⁻¹ * C₂ * (1 + ‖z‖) ^ (k₀ + k₁ + k₂) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz0
  · calc _ ≤ C₀ * (1 + ‖z‖) ^ k₀ := h0 t ht z
      _ ≤ C₀ * (1 + ‖z‖) ^ (k₀ + k₁ + k₂) := by gcongr; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz0
  · calc _ ≤ C₁ * (1 + ‖z‖) ^ k₁ := (hb t ht z).1
      _ ≤ C₁ * (1 + ‖z‖) ^ (k₀ + k₁ + k₂) := by gcongr; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz0
  · calc _ ≤ C₁ * (1 + ‖z‖) ^ k₁ := (hb t ht z).2
      _ ≤ C₁ * (1 + ‖z‖) ^ (k₀ + k₁ + k₂) := by gcongr; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hz0

/-- **Itô's formula for the truncated source.** -/
theorem truncated_formula (hX : TransferPath P a b Q h q 𝓕 M k β w ρ A) (ha : 0 < a) (hab : a ≤ b) (hl : 1 ≤ l) (hT : TameFamily T a b (l + 3) N) (hN : 4 * (l + 3) ≤ N)
    (hd : ∀ r ∈ Set.Ioo a b, ∀ h, IsSource h → ∀ q : Fin l → Field, (∀ i, (q i).support.Finite) → HasDerivAt (fun r => T r l h q) (r⁻¹ * Θ r l h q) r)
    (hΘ : ∃ (N' p : ℕ) (C : ℝ), 4 * l ≤ N' ∧ ∀ r ∈ Set.Ioo a b, JetBound (Θ r) l N' p C) (hQ : ∀ r x, Q r (-x) = Q r x) (hQc : ∀ x, ContinuousOn (fun r => Q r x) (Set.Icc a b)) {ψ : Site → ℝ} (hψ : ψ.support.Finite) :
    IntervalIntegrable (fun r => (∫ ω, cutForcing Q T Θ ψ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) ∂P) / r) volume a b ∧
      T b l (cutField ψ h) (fun i => cutField ψ (q i)) = (∫ ω, T a l (cutField ψ (k a ω)) (fun i => cutField ψ (w i a ω)) ∂P) +
        ∫ r in a..b, (∫ ω, cutForcing Q T Θ ψ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) ∂P) / r := by
  have hψ' : ∀ x, x ∉ hψ.toFinset → ψ x = 0 := fun x hx => by simpa using hx
  obtain ⟨h1, h2⟩ := formula_reversed hX ha hab hl hT hN hd hΘ hQ hQc hψ'
  have hbb : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hM0 (ω : Ω) (x : Site) : M b ω x = 0 := by
    have := congrFun ((hX.noise Unit (fun _ => x) fun _ => 1).zero ω) ()
    simpa using this
  have h3 : ∫ ω, T b l (cutField ψ (k b ω)) (fun i => cutField ψ (w i b ω)) ∂P = T b l (cutField ψ h) fun i => cutField ψ (q i) := by
    have h4 : (fun ω => T b l (cutField ψ (k b ω)) fun i => cutField ψ (w i b ω)) =ᵐ[P] fun _ => T b l (cutField ψ h) fun i => cutField ψ (q i) := by
      filter_upwards [hX.path, hX.tangent] with ω g1 g2
      have e1 : k b ω = h := by funext x; simpa [hM0] using g1 b hbb x
      have e2 (i : Fin l) : w i b ω = q i := by funext x; simpa using g2 i b hbb x
      simp only [e1, e2]
    rw [integral_congr_ae h4, integral_const, probReal_univ, one_smul]
  simp only [integral_neg, integral_const_mul] at h1 h2
  let g : ℝ → ℝ := fun r => (∫ ω, cutForcing Q T Θ ψ r (k r ω) (β r ω) (fun i => w i r ω) (fun i => ρ i r ω) ∂P) / r
  have e (t : ℝ) : -((b - t)⁻¹ * ∫ ω, cutForcing Q T Θ ψ (b - t) (k (b - t) ω) (β (b - t) ω) (fun i => w i (b - t) ω) (fun i => ρ i (b - t) ω) ∂P) = -g (b - t) := by rw [inv_mul_eq_div]
  simp only [e] at h1 h2
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left g b, sub_sub_cancel, sub_zero, h3] at h2
  refine ⟨?_, by change _ = _ + ∫ r in a..b, g r; linarith⟩
  have h5 := (h1.neg.comp_sub_left b).symm
  simpa using h5

end Phi44Eps.Proofs.Transfer
