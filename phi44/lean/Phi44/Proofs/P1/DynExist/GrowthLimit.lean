module

public import Phi44.Proofs.P1.DynExist.GrowthBound
public import Phi44.Proofs.P1.DynExist.LimitProps
public import Phi44.Proofs.P1.DynExist.ExpSummable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The growth condition for the limit

`∑ₓ e^{-|x|} sup_{s≤T} Y(s,x)²` is a.s. finite, by Fatou along the subsequence.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Phi44.Proofs.DynExist

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ → ℕ} [∀ M, NeZero (L M)]
  {P : Measure Ω} {ξ : (ℝ × Site → ℝ) → Ω → ℝ} {lam : ℕ → ℝ} {g : ℝ}
  {φT : (M : ℕ) → ℝ → Ω → TorusField (L M)} {C : ℝ}

theorem TorusSys.aemeasurable_Mmaj (h : TorusSys P ξ lam g φT C) (hξ : IsWhiteNoise latticeNoiseIntensity ξ P)
    (M : ℕ) {x : Site} (hx : x ∈ torusBox (L M)) {T : ℝ} (hT : 0 < T) :
    AEMeasurable (Mmaj (L M) (lam M) g (φT M) T x) P := by
  have hcont : ∀ᵐ ω ∂P, ∀ z : TorusSite (L M), ContinuousOn (fun t => φT M t ω z) (Set.Ici 0) :=
    (h.sol M).continuous.mono fun ω hω z => hω z
  have hq : ∀ s ∈ Set.Icc (0 : ℝ) T, AEMeasurable (fun ω => |langevinDrift (lam M) g (ext (L M) (φT M) s ω) x|) P :=
    fun s hs => continuous_abs.measurable.comp_aemeasurable (h.aemeasurable_drift M hs.1 x)
  have hI : AEMeasurable (fun ω => ENNReal.ofReal ((∫ u in (0 : ℝ)..T,
      |langevinDrift (lam M) g (ext (L M) (φT M) u ω) x|) ^ 2)) P := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_intervalIntegral hT.le ?_ hq).pow_const 2)
    filter_upwards [hcont] with ω hω
    exact (continuous_drift_ext (lam M) g (φT M) hω x).abs.continuousOn
  have hA : AEMeasurable (fun ω => ENNReal.ofReal (ext (L M) (φT M) 0 ω x ^ 2)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((h.aemeasurable_ext M le_rfl x).pow_const 2)
  have hcs : AEMeasurable (fun ω => chainSup (fun r => defect (L M) (lam M) g (φT M) r ω x) T) P := by
    unfold chainSup
    exact AEMeasurable.iSup fun N => ENNReal.measurable_ofReal.comp_aemeasurable
      (aemeasurable_partial hT.le (fun s hs => h.aemeasurable_defect hξ M hs.1 hx) N)
  unfold Mmaj
  exact ((hA.add hI).const_mul _).add ((hcs.pow_const 2).const_mul _)

omit [∀ M, NeZero (L M)] in
theorem eventually_box {m : ℕ → ℕ} (hm : StrictMono m) (hL : Tendsto L atTop atTop) (x : Site) :
    ∀ᶠ j in atTop, x ∈ torusBox (L (m j)) := by
  filter_upwards [(hL.comp hm.tendsto_atTop).eventually_ge_atTop (2 * (siteDistOne x 0 + 1))] with j hj
  exact eventually_mem_torusBox _ hj

theorem weightedPathSize_mono {φ : ℝ → Field} {s t : ℝ} (hst : s ≤ t) :
    weightedPathSize φ s ≤ weightedPathSize φ t := by
  unfold weightedPathSize
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (iSup₂_le fun r hr => ?_)
  exact le_iSup₂ (f := fun r (_ : r ∈ Set.Icc 0 t) => ENNReal.ofReal (φ r x ^ 2)) r ⟨hr.1, hr.2.trans hst⟩

/-- The Fatou majorant of the limit. -/
noncomputable def Phi (φT : (M : ℕ) → ℝ → Ω → TorusField (L M)) (lam : ℕ → ℝ) (g : ℝ) (m : ℕ → ℕ) (T : ℝ) (x : Site)
    (ω : Ω) : ℝ≥0∞ :=
  liminf (fun j => Mmaj (L (m j)) (lam (m j)) g (φT (m j)) T x ω) atTop

theorem TorusSys.Phi_bound [IsProbabilityMeasure P] (h : TorusSys P ξ lam g φT C)
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {C6 Λ2 : ℝ} (hC6 : 0 ≤ C6)
    (h6 : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (L M) (lam M) g ≤
      ENNReal.ofReal C6) (hΛ : ∀ M, lam M ^ 2 ≤ Λ2) {m : ℕ → ℕ} (hm : StrictMono m)
    (hL : Tendsto L atTop atTop) (x : Site) {T : ℝ} (hT : 0 < T) :
    AEMeasurable (Phi φT lam g m T x) P ∧ ∫⁻ ω, Phi φT lam g m T x ω ∂P ≤ Bgrowth C C6 Λ2 g T := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_box hm hL x)
  have heq : Phi φT lam g m T x = fun ω => liminf (fun k => Mmaj (L (m (k + N))) (lam (m (k + N))) g
      (φT (m (k + N))) T x ω) atTop := by
    funext ω
    exact (liminf_nat_add (fun j => Mmaj (L (m j)) (lam (m j)) g (φT (m j)) T x ω) N).symm
  have hF : ∀ k, AEMeasurable (Mmaj (L (m (k + N))) (lam (m (k + N))) g (φT (m (k + N))) T x) P := fun k =>
    h.aemeasurable_Mmaj hξ _ (hN _ (Nat.le_add_left _ _)) hT
  rw [heq]
  refine ⟨AEMeasurable.liminf hF, ?_⟩
  refine (lintegral_liminf_le' hF).trans ?_
  refine (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k => ?_))
  exact h.lintegral_Mmaj_le hξ hC6 h6 hΛ _ (hN _ (Nat.le_add_left _ _)) hT

theorem TorusSys.growth_limit [IsProbabilityMeasure P] (h : TorusSys P ξ lam g φT C)
    (hξ : IsWhiteNoise latticeNoiseIntensity ξ P) {C6 Λ2 : ℝ} (hC6 : 0 ≤ C6)
    (h6 : ∀ M (z : TorusSite (L M)), ∫⁻ φ, ENNReal.ofReal (φ z ^ 6) ∂torusGibbs (L M) (lam M) g ≤
      ENNReal.ofReal C6) (hΛ : ∀ M, lam M ^ 2 ≤ Λ2) {m : ℕ → ℕ} (hm : StrictMono m)
    (hu : UniformAlong P φT m) (hL : Tendsto L atTop atTop) :
    ∀ᵐ ω ∂P, ∀ t, weightedPathSize (fun s => limY φT m s ω) t < ⊤ := by
  have hT1 : ∀ T : ℕ, (0 : ℝ) < (T : ℝ) + 1 := fun T => by positivity
  -- the pathwise bound by the Fatou majorant
  have hpath : ∀ᵐ ω ∂P, ∀ (T : ℕ) (x : Site), ⨆ s ∈ Set.Icc (0 : ℝ) ((T : ℝ) + 1),
      ENNReal.ofReal (limY φT m s ω x ^ 2) ≤ Phi φT lam g m ((T : ℝ) + 1) x ω := by
    have hc : ∀ᵐ ω ∂P, ∀ j, ∀ z : TorusSite (L (m j)), ContinuousOn (fun t => φT (m j) t ω z) (Set.Ici 0) :=
      ae_all_iff.mpr fun j => (h.sol (m j)).continuous.mono fun ω hω z => hω z
    filter_upwards [hu, hc] with ω hω hcω T x
    refine iSup₂_le fun s hs => ?_
    have hlim : Tendsto (fun j => ext (L (m j)) (φT (m j)) s ω x) atTop (𝓝 (limY φT m s ω x)) := by
      have := (hω x (T + 1)).tendsto_at (x := s) (by simpa using hs)
      exact this
    have hlim2 : Tendsto (fun j => ENNReal.ofReal (ext (L (m j)) (φT (m j)) s ω x ^ 2)) atTop
        (𝓝 (ENNReal.ofReal (limY φT m s ω x ^ 2))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((continuous_pow 2).tendsto _ |>.comp hlim)
    rw [← hlim2.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_box hm hL x] with j hj
    exact sup_le_majorant (lam (m j)) g (φT (m j)) (hcω j) (hT1 T) x hs
  -- the sum over sites
  have hsum : ∀ T : ℕ, ∀ᵐ ω ∂P, ∑' x : Site, ENNReal.ofReal (Real.exp (-siteNorm x)) *
      Phi φT lam g m ((T : ℝ) + 1) x ω < ⊤ := by
    intro T
    have hmeas : ∀ x : Site, AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (-siteNorm x)) *
        Phi φT lam g m ((T : ℝ) + 1) x ω) P := fun x =>
      ((h.Phi_bound hξ hC6 h6 hΛ hm hL x (hT1 T)).1).const_mul _
    have hw : ∑' x : Site, ENNReal.ofReal (Real.exp (-siteNorm x)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => (Real.exp_pos _).le) summable_exp_siteNorm]
      exact ENNReal.ofReal_lt_top
    have hint : ∫⁻ ω, ∑' x : Site, ENNReal.ofReal (Real.exp (-siteNorm x)) *
        Phi φT lam g m ((T : ℝ) + 1) x ω ∂P ≠ ⊤ := by
      rw [lintegral_tsum hmeas]
      have hB : Bgrowth C C6 Λ2 g ((T : ℝ) + 1) < ⊤ := ENNReal.ofReal_lt_top
      refine ne_of_lt (lt_of_le_of_lt (b := ∑' x : Site, ENNReal.ofReal (Real.exp (-siteNorm x)) *
        Bgrowth C C6 Λ2 g ((T : ℝ) + 1)) (ENNReal.tsum_le_tsum fun x => ?_) ?_)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (h.Phi_bound hξ hC6 h6 hΛ hm hL x (hT1 T)).2
      · rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top hw hB
    exact ae_lt_top' (AEMeasurable.tsum hmeas) hint
  filter_upwards [hpath, ae_all_iff.mpr hsum] with ω h1 h2 t
  obtain ⟨T, hT⟩ := exists_nat_ge t
  refine lt_of_le_of_lt ((weightedPathSize_mono (by linarith : t ≤ (T : ℝ) + 1)).trans ?_) (h2 T)
  unfold weightedPathSize
  exact ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (h1 T x)

end Phi44.Proofs.DynExist
