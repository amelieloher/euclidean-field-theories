module

public import Phi44Eps.Statements.Foundations.FndA.Stochastic
public import Phi44Eps.Proofs.Foundations.ItoMean.Moments
import Phi44Eps.Proofs.Foundations.ItoMean.Main
import Phi44Eps.Proofs.S9.Transfer.Average

/-!
# Itô's formula in the mean without a continuous time derivative

`ItoMean.Stmt` asks for a time derivative `∂_tG` that is continuous in `(t,z)`. For the functions `T_r` of e.src.transfer only a bound of the derivative is known (`IsLossSolution` does not assume that `S_R` is continuous in `R`). The averages `G^κ(t,z) = κ⁻¹∫_t^{t+κ} G(s,z) ds`
have the time derivative `κ⁻¹(G(t+κ,z) - G(t,z))`, which is continuous and has the same bound; the limit `κ → 0` gives the formula for `G` by dominated convergence.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Phi44Eps.Proofs.Transfer

open MeanIto

/-- The integrand of Itô's formula. -/
@[expose] public noncomputable def itoTerm {X Ω : Type} [Fintype X] [DecidableEq X] (S : ℝ → Matrix X X ℝ) (Z β : ℝ → Ω → X → ℝ) (Gt : ℝ → (X → ℝ) → ℝ) (G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ)
    (G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Gt t (Z t ω) + G₁ t (Z t ω) (β t ω) + (∑ x, ∑ y, S t x y * G₂ t (Z t ω) (Pi.single x 1) (Pi.single y 1)) / 2

variable {X Ω : Type} [Fintype X] [DecidableEq X] [m : MeasurableSpace Ω] {P : Measure Ω}

omit m in
/-- The bound of the integrand, for one time. -/
private theorem abs_itoTerm_le {S : ℝ → Matrix X X ℝ} {Z β : ℝ → Ω → X → ℝ} {Gt : ℝ → (X → ℝ) → ℝ} {G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ} {G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ} {t C s₀ : ℝ} {p : ℕ}
    (hC : 0 ≤ C) (hS : ∀ x y, |S t x y| ≤ s₀) {ω : Ω} (h0 : |Gt t (Z t ω)| ≤ C * (1 + ‖Z t ω‖) ^ p) (h1 : ‖G₁ t (Z t ω)‖ ≤ C * (1 + ‖Z t ω‖) ^ p) (h2 : ‖G₂ t (Z t ω)‖ ≤ C * (1 + ‖Z t ω‖) ^ p) :
    ‖itoTerm S Z β Gt G₁ G₂ t ω‖ ≤ (C * (1 + s₀ * (Fintype.card X : ℝ) ^ 2) * (1 + ‖Z t ω‖) ^ p) * (1 + ‖β t ω‖) := by
  set B := C * (1 + ‖Z t ω‖) ^ p
  have hB : 0 ≤ B := by positivity
  have hone (x : X) : ‖(Pi.single x 1 : X → ℝ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun y => ?_
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  have e1 : |G₁ t (Z t ω) (β t ω)| ≤ B * ‖β t ω‖ := ((G₁ t (Z t ω)).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have e2 (x y : X) : |S t x y * G₂ t (Z t ω) (Pi.single x 1) (Pi.single y 1)| ≤ s₀ * B := by
    rw [abs_mul]
    refine mul_le_mul (hS x y) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hS x y))
    refine ((G₂ t (Z t ω)).le_opNorm₂ _ _).trans ?_
    calc _ ≤ B * 1 * 1 := mul_le_mul (mul_le_mul h2 (hone x) (norm_nonneg _) hB) (hone y) (norm_nonneg _) (by linarith)
      _ = B := by ring
  have e3 : |∑ x, ∑ y, S t x y * G₂ t (Z t ω) (Pi.single x 1) (Pi.single y 1)| ≤ (Fintype.card X : ℝ) ^ 2 * (s₀ * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => e2 x y)).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have e4 : 0 ≤ (Fintype.card X : ℝ) ^ 2 * (s₀ * B) := (abs_nonneg _).trans e3
  have e5 := norm_nonneg (β t ω)
  rw [Real.norm_eq_abs, itoTerm]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_div, abs_two]
  have e6 : C * (1 + s₀ * (Fintype.card X : ℝ) ^ 2) * (1 + ‖Z t ω‖) ^ p * (1 + ‖β t ω‖) = (B + (Fintype.card X : ℝ) ^ 2 * (s₀ * B)) * (1 + ‖β t ω‖) := by simp only [B]; ring
  rw [e6]
  nlinarith [mul_nonneg e4 e5]

/-- **Itô's formula in the mean** for a function `G` whose time derivative is only bounded. -/
public theorem itoMean_rough [IsProbabilityMeasure P] {𝓕 : Filtration ℝ m} {T : ℝ} {S : ℝ → Matrix X X ℝ} {M Z β : ℝ → Ω → X → ℝ} {G Gt : ℝ → (X → ℝ) → ℝ} {G₁ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] ℝ}
    {G₂ : ℝ → (X → ℝ) → (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ} (hT : 0 ≤ T) (hS : ∀ x y, ContinuousOn (fun t => S t x y) (Set.Icc 0 T)) (hM : IsAdditiveNoise 𝓕 S T M P)
    (had : ∀ t ∈ Set.Icc 0 T, Measurable[𝓕 t] (Z t) ∧ Measurable[𝓕 t] (β t)) (hβm : Measurable (Function.uncurry β)) (hZb : BddMoments P (Set.Icc 0 T) Z) (hβb : BddMoments P (Set.Icc 0 T) β)
    (hZ : ∀ᵐ ω ∂P, IntervalIntegrable (fun s => β s ω) volume 0 T ∧ ∀ t ∈ Set.Icc 0 T, Z t ω = Z 0 ω + (∫ s in (0 : ℝ)..t, β s ω) + M t ω)
    (hG : ContinuousOn (Function.uncurry G) (Set.Icc 0 T ×ˢ Set.univ)) (hGt : ∀ t ∈ Set.Ioo 0 T, ∀ z, HasDerivAt (fun s => G s z) (Gt t z) t)
    (hd1 : ∀ t ∈ Set.Icc 0 T, ∀ z, HasFDerivAt (G t) (G₁ t z) z) (hd2 : ∀ t ∈ Set.Icc 0 T, ∀ z, HasFDerivAt (G₁ t) (G₂ t z) z)
    (hG₁ : ContinuousOn (Function.uncurry G₁) (Set.Icc 0 T ×ˢ Set.univ)) (hG₂ : ContinuousOn (Function.uncurry G₂) (Set.Icc 0 T ×ˢ Set.univ))
    {C : ℝ} {p : ℕ} (hC : 0 ≤ C) (hbt : ∀ t ∈ Set.Ioo 0 T, ∀ z, |Gt t z| ≤ C * (1 + ‖z‖) ^ p) (hb0 : ∀ t ∈ Set.Icc 0 T, ∀ z, |G t z| ≤ C * (1 + ‖z‖) ^ p) (hb1 : ∀ t ∈ Set.Icc 0 T, ∀ z, ‖G₁ t z‖ ≤ C * (1 + ‖z‖) ^ p)
    (hb2 : ∀ t ∈ Set.Icc 0 T, ∀ z, ‖G₂ t z‖ ≤ C * (1 + ‖z‖) ^ p) :
    IntervalIntegrable (fun t => ∫ ω, itoTerm S Z β Gt G₁ G₂ t ω ∂P) volume 0 T ∧
      ∫ ω, G T (Z T ω) ∂P = (∫ ω, G 0 (Z 0 ω) ∂P) + ∫ t in (0 : ℝ)..T, ∫ ω, itoTerm S Z β Gt G₁ G₂ t ω ∂P := by
  classical
  let q : ℝ → ℝ := fun t => (Set.projIcc 0 T hT t : ℝ)
  have hq (t : ℝ) : q t ∈ Set.Icc 0 T := (Set.projIcc 0 T hT t).2
  have hqc : Continuous q := continuous_subtype_val.comp continuous_projIcc
  have hqe {t : ℝ} (ht : t ∈ Set.Icc 0 T) : q t = t := by simp only [q, Set.projIcc_of_mem hT ht]
  have hcl {F : Type} [TopologicalSpace F] {f : ℝ → (X → ℝ) → F} (hf : ContinuousOn (Function.uncurry f) (Set.Icc 0 T ×ˢ Set.univ)) : Continuous (Function.uncurry fun t => f (q t)) :=
    hf.comp_continuous (f := fun p : ℝ × (X → ℝ) => (q p.1, p.2)) (by fun_prop) fun p => ⟨hq _, Set.mem_univ _⟩
  have c0 := hcl hG
  have c1 := hcl hG₁
  have c2 := hcl hG₂
  let D : ℝ → ℝ → (X → ℝ) → ℝ := fun κ t z => κ⁻¹ * (G (q (t + κ)) z - G (q t) z)
  -- the bound of the difference quotients
  have hDb {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (z : X → ℝ) : |D κ t z| ≤ C * (1 + ‖z‖) ^ p := by
    have h1 : q t ≤ q (t + κ) := Set.monotone_projIcc hT (by linarith)
    have h2 : q (t + κ) - q t ≤ κ := by
      have : |q (t + κ) - q t| ≤ |t + κ - t| := by
        have := (LipschitzWith.projIcc hT).dist_le_mul (t + κ) t
        simpa [Subtype.dist_eq, Real.dist_eq] using this
      rw [add_sub_cancel_left, abs_of_pos hκ] at this
      exact (le_abs_self _).trans this
    have h3 := norm_quotient_le (hG.comp (f := fun t => (t, z)) (by fun_prop) fun t ht => ⟨ht, Set.mem_univ _⟩) (fun t ht => hGt t ht z) (fun t ht => hbt t ht z) (hq t) (hq (t + κ)) h1
    rw [abs_mul, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ, mul_comm κ]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hform {κ : ℝ} (hκ : 0 < κ) := itoMean X Ω P 𝓕 T S M Z β (avg κ fun t => G (q t)) (D κ) (avg κ fun t => G₁ (q t)) (avg κ fun t => G₂ (q t)) hT hS hM had hβm
    (fun k => ⟨((hZb k).choose_spec 0 ⟨le_rfl, hT⟩).1, hβb k⟩) hZ
    (fun t _ z => ⟨(hasDerivAt_avg hκ z (c0.comp (by fun_prop : Continuous fun t : ℝ => (t, z))) t).hasDerivWithinAt, hasFDerivAt_avg c0 c1 (fun t z => hd1 _ (hq t) z) κ t z,
      hasFDerivAt_avg c1 c2 (fun t z => hd2 _ (hq t) z) κ t z⟩)
    ((continuous_const.mul ((c0.comp (by fun_prop : Continuous fun p : ℝ × (X → ℝ) => (p.1 + κ, p.2))).sub c0)).continuousOn)
    ((continuous_avg c1).comp (by fun_prop : Continuous fun p : ℝ × (X → ℝ) => (κ, p.1, p.2))).continuousOn
    ((continuous_avg c2).comp (by fun_prop : Continuous fun p : ℝ × (X → ℝ) => (κ, p.1, p.2))).continuousOn
    ⟨C, p, fun t _ z => ⟨hDb hκ t z, norm_avg_le (fun t => hb1 _ (hq t) z) κ t, norm_avg_le (fun t => hb2 _ (hq t) z) κ t⟩⟩
  obtain ⟨s₀, hs⟩ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x y, |S t x y| ≤ s₀ := by
    choose b hb using fun x y => isCompact_Icc.exists_bound_of_continuousOn (hS x y)
    refine ⟨∑ x, ∑ y, |b x y|, by positivity, fun t ht x y => (hb x y t ht).trans ((le_abs_self _).trans ?_)⟩
    exact (Finset.single_le_sum (f := fun y => |b x y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)).trans (Finset.single_le_sum (f := fun x => ∑ y, |b x y|) (fun _ _ => by positivity) (Finset.mem_univ x))
  have mZ (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Measurable (Z t) := (had t ht).1.mono (𝓕.le t) le_rfl
  have mβ (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Measurable (β t) := (had t ht).2.mono (𝓕.le t) le_rfl
  have hpol (C' : ℝ) : BddMoments P (Set.Icc 0 T) fun t ω => C' * (1 + ‖Z t ω‖) ^ p := hZb.poly (fun t ht => (mZ t ht).aestronglyMeasurable) C' p
  let K : ℝ → Ω → ℝ := fun t ω => C * (1 + s₀ * (Fintype.card X : ℝ) ^ 2) * (1 + ‖Z t ω‖) ^ p * (1 + ‖β t ω‖)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, ∀ t ∈ Set.Icc 0 T, Integrable (K t) P ∧ ∫ ω, K t ω ∂P ≤ K₀ := by
    have h1 : BddMoments P (Set.Icc 0 T) fun t ω => 1 * (1 + ‖β t ω‖) ^ 1 := hβb.poly (fun t ht => (mβ t ht).aestronglyMeasurable) 1 1
    obtain ⟨K₀, h⟩ := (hpol (C * (1 + s₀ * (Fintype.card X : ℝ) ^ 2))).norm_mul_norm h1 (fun t ht => by have := mZ t ht; fun_prop) (fun t ht => by have := mβ t ht; fun_prop) 1
    refine ⟨K₀, fun t ht => ?_⟩
    have e : (fun ω => ‖(fun t ω => ‖C * (1 + s₀ * (Fintype.card X : ℝ) ^ 2) * (1 + ‖Z t ω‖) ^ p‖ * ‖1 * (1 + ‖β t ω‖) ^ 1‖) t ω‖ ^ 1) = K t := by
      funext ω
      have := hs.1
      simp only [K, pow_one, one_mul]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h2 := h t ht
    rwa [e] at h2
  have hbd {κ : ℝ} (hκ : 0 < κ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (ω : Ω) : ‖itoTerm S Z β (D κ) (avg κ fun t => G₁ (q t)) (avg κ fun t => G₂ (q t)) t ω‖ ≤ K t ω :=
    abs_itoTerm_le hC (hs.2 t ht) (hDb hκ t _) (norm_avg_le (fun t => hb1 _ (hq t) _) κ t) (norm_avg_le (fun t => hb2 _ (hq t) _) κ t)
  -- the limit of the integrand
  have hlim (t : ℝ) (ht : t ∈ Set.Ioo 0 T) : Tendsto (fun κ => ∫ ω, itoTerm S Z β (D κ) (avg κ fun t => G₁ (q t)) (avg κ fun t => G₂ (q t)) t ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω, itoTerm S Z β Gt G₁ G₂ t ω ∂P)) := by
    have ht' := Set.Ioo_subset_Icc_self ht
    refine tendsto_integral_filter_of_dominated_convergence (K t) ?_ ?_ (hK₀ t ht').1 (.of_forall fun ω => ?_)
    · filter_upwards [self_mem_nhdsWithin] with κ hκ using ((hform hκ).2.2.1 t ht').1
    · filter_upwards [self_mem_nhdsWithin] with κ hκ using .of_forall fun ω => hbd hκ ht' ω
    · have l0 : Tendsto (fun κ => D κ t (Z t ω)) (𝓝[>] 0) (𝓝 (Gt t (Z t ω))) := by
        have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hGt t ht (Z t ω))).mono_left (nhdsWithin_mono (0 : ℝ) fun κ (hκ : 0 < κ) => hκ.ne')
        refine h1.congr' ?_
        have h2 : ∀ᶠ κ : ℝ in 𝓝[>] 0, t + κ < T := (((by fun_prop : Continuous fun κ : ℝ => t + κ).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa using ht.2)
        filter_upwards [h2, self_mem_nhdsWithin] with κ h3 hκ
        have hκ : 0 < κ := hκ
        simp only [D, smul_eq_mul, hqe ht', hqe (t := t + κ) ⟨by linarith [ht.1], h3.le⟩]
      have l1 := tendsto_avg c1 t (Z t ω)
      have l2 := tendsto_avg (F := (X → ℝ) →L[ℝ] (X → ℝ) →L[ℝ] ℝ) c2 t (Z t ω)
      simp only [hqe ht'] at l1 l2
      have l3 (u : X → ℝ) := ((ContinuousLinearMap.apply ℝ ℝ u).continuous.tendsto _).comp l1
      have l4 (u v : X → ℝ) := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp (((ContinuousLinearMap.apply ℝ ((X → ℝ) →L[ℝ] ℝ) u).continuous.tendsto _).comp l2)
      exact (l0.add (l3 (β t ω))).add (Tendsto.div_const (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul (l4 (Pi.single x 1) (Pi.single y 1))) 2)
  have hval (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Tendsto (fun κ => ∫ ω, avg κ (fun t => G (q t)) t (Z t ω) ∂P) (𝓝[>] 0) (𝓝 (∫ ω, G t (Z t ω) ∂P)) := by
    have h1 := (hpol C 1).choose_spec t ht
    simp only [pow_one] at h1
    refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖C * (1 + ‖Z t ω‖) ^ p‖) ?_ (.of_forall fun κ => .of_forall fun ω => ?_) h1.1 (.of_forall fun ω => ?_)
    · refine .of_forall fun κ => ?_
      exact ((continuous_avg c0).comp (by fun_prop : Continuous fun z : X → ℝ => (κ, t, z))).measurable.comp (mZ t ht) |>.aestronglyMeasurable
    · exact (norm_avg_le (fun t => (Real.norm_eq_abs _).trans_le (hb0 _ (hq t) _)) κ t).trans (le_abs_self _)
    · have h2 := tendsto_avg c0 t (Z t ω)
      simpa only [hqe ht] using h2
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → t ∈ Set.Ioo 0 T := by
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by simp [ae_iff]
    filter_upwards [this] with t h1 h2
    rw [Set.uIoc_of_le hT] at h2
    exact ⟨h2.1, lt_of_le_of_ne h2.2 h1⟩
  have hnorm {κ : ℝ} (hκ : 0 < κ) (t : ℝ) (ht : t ∈ Set.Icc 0 T) : ‖∫ ω, itoTerm S Z β (D κ) (avg κ fun t => G₁ (q t)) (avg κ fun t => G₂ (q t)) t ω ∂P‖ ≤ K₀ :=
    (norm_integral_le_of_norm_le (hK₀ t ht).1 (.of_forall fun ω => hbd hκ ht ω)).trans (hK₀ t ht).2
  have hI : Tendsto (fun κ => ∫ t in (0 : ℝ)..T, ∫ ω, itoTerm S Z β (D κ) (avg κ fun t => G₁ (q t)) (avg κ fun t => G₂ (q t)) t ω ∂P) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..T, ∫ ω, itoTerm S Z β Gt G₁ G₂ t ω ∂P)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => K₀) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with κ hκ using ((hform hκ).2.2.2.1).aestronglyMeasurable_restrict_uIoc
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      filter_upwards [hae] with t ht h2 using hnorm hκ t (Set.Ioo_subset_Icc_self (ht h2))
    · filter_upwards [hae] with t ht h2 using hlim t (ht h2)
  constructor
  · rw [intervalIntegrable_iff]
    have hm : AEStronglyMeasurable (fun t => ∫ ω, itoTerm S Z β Gt G₁ G₂ t ω ∂P) (volume.restrict (Set.uIoc 0 T)) := by
      have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by simp only [Set.mem_Ioi]; positivity⟩
      refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun (n : ℕ) t => ∫ ω, itoTerm S Z β (D (1 / (n + 1))) (avg (1 / (n + 1)) fun t => G₁ (q t)) (avg (1 / (n + 1)) fun t => G₂ (q t)) t ω ∂P) (fun n => ?_) ?_
      · exact ((hform (κ := 1 / ((n : ℝ) + 1)) (by positivity)).2.2.2.1).aestronglyMeasurable_restrict_uIoc
      · rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae] with t ht h2 using (hlim t (ht h2)).comp hseq
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.uIoc 0 T)) := ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le hT]; exact measure_Ioc_lt_top⟩
    refine Integrable.of_bound (C := K₀) hm ?_
    rw [ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with t ht h2
    refine le_of_tendsto (hlim t (ht h2)).norm ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ using hnorm hκ t (Set.Ioo_subset_Icc_self (ht h2))
  · refine tendsto_nhds_unique (hval T ⟨hT, le_rfl⟩) (((hval 0 ⟨le_rfl, hT⟩).add hI).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with κ hκ using (hform hκ).2.2.2.2.symm

end Phi44Eps.Proofs.Transfer
