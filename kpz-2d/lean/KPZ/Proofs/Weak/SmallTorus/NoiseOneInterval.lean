module

public import KPZ.Statements.Sec08.Removal
public import KPZ.Statements.Weak.SmallTorus
import KPZ.Proofs.Sec08.RemovalRatio.Iteration
import KPZ.Proofs.Sec08.RemovalRatio.FreshStep
import KPZ.Proofs.Sec08.RemovalRatio.FreshInverse
import KPZ.Proofs.Sec08.RemovalRatio.FrozenMoments
import KPZ.Proofs.Sec08.RemovalRatio.Moments
import KPZ.Proofs.Sec08.RemovalRatio.Conditional
import KPZ.Proofs.Sec08.RemovalRatio.Freeze
import KPZ.Proofs.Sec08.RemovalRatio.Finiteness
import KPZ.Proofs.Sec08.RemovalRatio.StateTrim
import KPZ.Proofs.Sec08.RemovalRatio.Transition
import KPZ.Proofs.Sec08.RemovalRatio.Profile
import KPZ.Proofs.Sec08.RemovalChange.Weights
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Weak.SmallTorus.RatioFreshStep
import KPZ.Proofs.Weak.SmallTorus.TwoPaths
import KPZ.Proofs.Closed.MomentsPartInverse

/-!
# Paper 1, Lemma A.5 (Lemma 8.5 of the original paper), moments of the removal ratio

Copy of `lean/KPZ/Proofs/Sec08/RemovalRatio.lean` (original paper)
for tori of side `1 ≤ l` in place of `8 ≤ l`, in the namespace `KPZ.Removal.SmallTorus` under the
same names, for paper 1, Lemma A.5 (`l.removal`). The
hypothesis on `l` enters only through `KPZ.Weak.TwoPaths.Stmt` (paper 1, Lemma A.4 for `1 ≤ l`,
`0 < t ≤ 1`), applied at times `r ≤ 1` (original paper: `r ≤ 4`, with `Moments.partKernel.Stmt`).
Here the times are `r ≤ r₀ = (b - a)/4 ≤ 1` (`hr4`; the original paper weakened this to `r ≤ 4`).

Reveal the two exterior intervals at successive doubling scales in
the proof of Lemma 8.5. The two allowed parts of Lemma 8.4 control
the forward and inverse moments under each frozen prior.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZ.Removal.SmallTorus

private theorem lintegral_profile_ge_one (d : ℝ) (l : ℝ≥0∞) (r a b : ℝ)
    (μ : Measure Path) [IsProbabilityMeasure μ] :
    1 ≤ ∫⁻ p, pathProfilePair d l r a b p ∂(μ.prod μ) := by
  calc
    1 = ∫⁻ _ : Path × Path, (1 : ℝ≥0∞) ∂(μ.prod μ) := by rw [lintegral_one, measure_univ]
    _ ≤ _ := lintegral_mono fun p => (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans
      (pathProfilePair_ge_two d l r a b p)

/-- The ratio bound in Lemma 8.5, conditional on the exterior σ-algebra. -/
public theorem removal_partRatio_of (h1 : KPZ.Weak.TwoPaths.Stmt)
    (h2 : KPZ.Moments.partInverse.Stmt) : KPZ.Weak.NoiseOneInterval.Stmt := by
  intro η C₀ hC₀ p hp
  obtain ⟨C₂, hC₂, hInv₂⟩ := ratio_fresh_inverse h2 (by norm_num : 0 < (2 : ℝ))
  obtain ⟨Cₚ, hCₚ, hInvₚ⟩ := ratio_fresh_inverse h2 hp
  obtain ⟨A₁, hA₁, hDoubling₁⟩ := ratio_frozen_doubling h1 η C₀ hC₀ 1 le_rfl
  let e := (C₂ + 1) / 2
  have he : 0 ≤ e := by positivity
  let m := max (e + 1) (max 1 Cₚ)
  have hm : 1 ≤ m := (le_max_left 1 Cₚ).trans (le_max_right _ _)
  have hpm : Cₚ ≤ m := (le_max_right 1 Cₚ).trans (le_max_right _ _)
  have hem : e < m := (lt_add_one e).trans_le (le_max_left _ _)
  obtain ⟨A₂, hA₂, hDoubling₂⟩ := ratio_frozen_doubling h1 η C₀ hC₀ (2 * m) (by linarith)
  obtain ⟨A₃, hA₃, hMiddle⟩ := ratio_frozen_middle h1 η C₀ hC₀
  let D := (ENNReal.ofReal C₂ * A₁ ^ C₂ * A₂) ^ (1 / 2 : ℝ)
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hC₂.le hA₁)) hA₂)
  obtain ⟨U, hU, hIter⟩ := ratio_iterate hD he hem
  let V := A₃ + ENNReal.ofReal Cₚ * A₃ ^ Cₚ
  have hV : V ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA₃, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hCₚ.le hA₃)⟩
  let C := V * ((2 : ℝ≥0∞) ^ m + 2 * U)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top hV (ENNReal.add_ne_top.2
    ⟨ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num), ENNReal.mul_ne_top (by norm_num) hU⟩)
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  intro d v hw l hl hdl Ω mΩ P _ ξ hξ I s t hst hI _ ν hν a b hsa hab hbt hD4 H hνH hExt hInd
    G hG hmass hmassMid B hB
  have hl0 := (ENNReal.ofReal_pos.2 hw.d_pos).trans_le hdl
  let R₀ := Set.Icc a b
  let r₀ := (b - a) / 4
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀₁ : r₀ ≤ 1 := by dsimp [r₀]; linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r₀ / d ^ 2) (by norm_num : (1 : ℝ) < 2)
  let r (i : ℕ) := r₀ / (2 : ℝ) ^ (n - i)
  have hr (i : ℕ) : 0 < r i := div_pos hr₀ (by positivity)
  have hrle (i : ℕ) : r i ≤ r₀ := div_le_self hr₀.le (one_le_pow₀ (by norm_num))
  have hrn : r n = r₀ := by simp [r]
  have hrstart : r 0 ≤ d ^ 2 := by
    change r₀ / (2 : ℝ) ^ (n - 0) ≤ _
    rw [Nat.sub_zero]
    apply (div_le_iff₀ (by positivity)).2
    have := (div_lt_iff₀ (sq_pos_of_pos hw.d_pos)).1 hn
    linarith only [this]
  have hdouble (i : ℕ) (hi : i < n) : r (i + 1) = 2 * r i := by
    dsimp only [r]
    rw [show n - i = (n - (i + 1)) + 1 by omega, pow_succ]
    field_simp
  let a' (i : ℕ) := a + r i
  let b' (i : ℕ) := b - r i
  let h (i : ℕ) := (b' i - a' i) / 2
  let R (i : ℕ) := Set.Icc (a' i) (b' i)
  let H' (i : ℕ) := H.1 ⊔ noiseSigma ξ ((R i)ᶜ ×ˢ Set.univ)
  have hH' (i : ℕ) : H' i ≤ mΩ := sup_le H.2 (Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise)
  have hR (i : ℕ) : MeasurableSet (R i) := measurableSet_Icc
  have hRJ (i : ℕ) : R i ⊆ R₀ := Set.Icc_subset_Icc
    (le_add_of_nonneg_right (hr i).le) (sub_le_self _ (hr i).le)
  have ha' (i : ℕ) : s < a' i := hsa.trans_lt (lt_add_of_pos_right _ (hr i))
  have hb' (i : ℕ) : b' i < t := (sub_lt_self _ (hr i)).trans_le hbt
  have hh (i : ℕ) : 0 < h i := by
    dsimp only [h, a', b']
    have hi := hrle i
    dsimp [r₀] at hi
    linarith
  have hcut (i : ℕ) : a' i + 2 * h i = b' i := by dsimp [h]; ring
  have hcentre (i : ℕ) : a' i + h i = (a + b) / 2 := by dsimp [a', b', h]; ring
  have hInd' (i : ℕ) : Indep (H' i) (noiseSigma ξ (R i ×ˢ Set.univ)) P :=
    ratio_indep_reveal hξ.toIsWhiteNoise H.2 measurableSet_Icc (hR i) (hRJ i) hExt hInd
  obtain ⟨q, hGm, hGf⟩ := ratio_factor_insertion hst hG
  have hState (i : ℕ) :
      ∃ K : Kernel Ω Path, IsMarkovKernel K ∧ Measurable[H' i] (fun ω => K ω) ∧
        (∀ᵐ ω ∂P, K ω = reweightedLaw ((bridgeKernel s t ∘ₖ ν) ω) (fun X =>
          G X * ENNReal.ofReal (weight η d v ξ ((I \ R i) ∩ Set.Icc s t) X ω))) ∧
        (∀ᵐ ω ∂P, (K ω).map (Path.clamp (a' i) (a' i + 2 * h i)) =
          tiltedBridgeKernel (a' i) (h i) q ∘ₘ (K ω).map (fun X => (X (a' i), X (a' i + 2 * h i)))) ∧
        (∀ᵐ ω ∂P, pathMass η d v ξ (I \ R i) s t ν G ω ≠ 0 ∧
          pathMass η d v ξ (I \ R i) s t ν G ω ≠ ⊤) := by
    have hν' := hνH.mono (show H.1 ≤ H' i from le_sup_left) le_rfl
    have hExt' : noiseSigma ξ ((R i)ᶜ ×ˢ Set.univ) ≤ H' i := le_sup_right
    obtain ⟨K, hMark, hmK, heq⟩ := ratio_revealed_kernel hξ η hw.d_pos hw.v_pos.le hdl hst hI (hR i)
      ν (hH' i) hν' hExt' hGm
    have hfin := ratio_mass_retained hξ η hw.d_pos hw.v_pos hdl hst hI (hR i) ν (hH' i)
      hν' hExt' (hInd' i) hGm hmass
    obtain ⟨Gleft, Gright, hGleft, hGright, hf⟩ := hGf (ha' i).le (hb' i).le
      (le_add_of_nonneg_right (hr i).le) (sub_le_self _ (hr i).le) (hcentre i)
    have hGsplit : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
        G X = Gleft (Path.clamp s (a' i) X) * Gright (Path.clamp (a' i + 2 * h i) t X) *
          midpointInsertion q (a' i + h i) X := by
      refine Eventually.of_forall fun ω => ?_
      rw [hcut, Kernel.comp_apply]
      exact hf (ν ω)
    have hhbt : a' i + 2 * h i < t := (hcut i) ▸ hb' i
    have heq' := heq
    have hfin' := hfin
    dsimp only [R] at heq' hfin'
    rw [← hcut i] at heq' hfin'
    exact ⟨K, hMark, hmK, heq, ratio_state_trim hξ η hw.d_pos hw.v_pos.le hdl
      (ha' i) (hh i) hhbt hI ν q hGm hGleft hGright hGsplit K heq' hfin', hfin⟩
  choose K hMark hKm hKeq hKtrim hKfin using hState
  let F (i : ℕ) := pathProfilePair d l (r i) (a' i) (b' i)
  let J (i : ℕ) (ω : Ω) : ℝ≥0∞ := if i ≤ n then ∫⁻ p, F i p ∂(K i ω).prod (K i ω) else 0
  have hF (i : ℕ) : Measurable (F i) := measurable_pathProfilePair _ _ _ _ _
  have hJ (i : ℕ) : Measurable (J i) := by
    have := hMark i
    by_cases hi : i ≤ n
    · simpa only [J, ite_true, hi] using ratio_measurable_pair_observable (K i) (hF i)
    · simpa only [J, ite_eq_right hi] using (measurable_const (a := (0 : ℝ≥0∞)))
  have hinit : ∀ᵐ ω ∂P, J 0 ω = 2 := by
    have := hMark 0
    refine Eventually.of_forall fun ω => ?_
    have hf (p : Path × Path) : F 0 p = 2 := by
      simp only [F, pathProfilePair, profilePair, ratio_logProfile_eq_one hw.d_pos hrstart]
      norm_num
    simp only [J, Nat.zero_le, ite_true, hf, lintegral_const, measure_univ, mul_one]
  have hstep (i : ℕ) (E : Set Ω) (hE : MeasurableSet[H.1] E) :
      (∫⁻ ω in E, J (i + 1) ω ^ m ∂P) ≤ ∫⁻ ω in E, D * J i ω ^ e ∂P := by
    by_cases hi : i < n
    swap
    · have hnot : ¬ i + 1 ≤ n := by omega
      simp only [J, ite_eq_right hnot, ENNReal.zero_rpow_of_pos (by linarith : 0 < m),
        lintegral_zero, zero_le]
    have hi₀ : i ≤ n := hi.le
    have hi₁ : i + 1 ≤ n := hi
    let S := R i \ R (i + 1)
    let Cfresh := noiseSigma ξ (S ×ˢ Set.univ)
    let _ : MeasurableSpace Ω := mΩ
    have hS : MeasurableSet S := (hR i).diff (hR (i + 1))
    have hCfresh : Cfresh ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
    have hind : Indep (H' i) Cfresh P := indep_of_indep_of_le_right (hInd' i)
      (Foundations.Regional.noiseSigma_mono (Set.prod_mono Set.sdiff_subset (fun _ hx => hx)))
    have hsub : R (i + 1) ⊆ R i := by
      apply Set.Icc_subset_Icc <;>
        simp only [a', b', hdouble i hi] <;> linarith [hr i]
    have hSband : S ⊆ Set.Icc (a' i) (a' i + r i) ∪
        Set.Icc (a' i + 2 * h i - r i) (a' i + 2 * h i) := by
      intro x hx
      rw [hcut]
      have hbad : ¬ a' (i + 1) ≤ x ∨ ¬ x ≤ b' (i + 1) := not_and_or.mp hx.2
      have hleft : a' (i + 1) = a' i + r i := by simp only [a', hdouble i hi]; ring
      have hright : b' (i + 1) = b' i - r i := by simp only [b', hdouble i hi]; ring
      rcases hbad with hx' | hx'
      · exact Or.inl ⟨hx.1.1, hleft ▸ (lt_of_not_ge hx').le⟩
      · exact Or.inr ⟨hright ▸ (lt_of_not_ge hx').le, hx.1.2⟩
    obtain ⟨W, hW, hWfix, hWae⟩ := slab_version hξ η hw.d_pos hw.v_pos.le hdl hst (hI.inter hS)
      (R := S) (fun _ hx => hx.1.2) ν
    have hWm := ratio_regional_measurable hCfresh hW
    have htrans := ratio_transition hξ η hw.d_pos hw.v_pos.le hdl hst hI (hR i) (hR (i + 1)) hsub
      ν hGm hWm hWae (hKfin i) (hKfin (i + 1))
    have hdiag : ∀ᵐ ω ∂P, J (i + 1) ω =
        ∫⁻ p, F (i + 1) p ∂(reweightedLaw (K i ω) (fun X => W (X, ω))).prod
          (reweightedLaw (K i ω) (fun X => W (X, ω))) := by
      filter_upwards [htrans, hKeq i, hKeq (i + 1)] with ω ht hiK hi'K
      simp only [J, hi₁, ite_true, hiK, hi'K, ht.2]
    have hEm : MeasurableSet[H' i] E := (show H.1 ≤ H' i from le_sup_left) E hE
    rw [lintegral_congr_ae (ae_restrict_of_ae (hdiag.mono fun ω hω => congrArg (· ^ m) hω))]
    refine ratio_conditional_update (hH' i) hCfresh hind (K i) (hKm i) hW (hF (i + 1))
      (f := fun z => z.2 ^ m) (measurable_snd.pow_const m) hEm ?_
    have := hMark i
    filter_upwards [hKtrim i] with ω htrim
    let μ := K i ω
    let Q (ω' : Ω) := ∫⁻ X, W (X, ω') ∂μ
    let L (ω' : Ω) := reweightedLaw μ (fun X => W (X, ω'))
    let T (ω' : Ω) := ∫⁻ p, F (i + 1) p ∂(L ω').prod (L ω')
    let j := ∫⁻ p, F i p ∂(μ.prod μ)
    have hA := (hI.inter hS).inter (measurableSet_Icc (a := s) (b := t))
    have hAf : volume ((I ∩ S) ∩ Set.Icc s t) < ⊤ := ((Metric.isBounded_Icc s t).subset
      (Set.inter_subset_right : (I ∩ S) ∩ Set.Icc s t ⊆ _)).measure_lt_top
    have hgeom : 3 * r i ≤ h i := by
      have hhi := hrle (i + 1)
      rw [hdouble i hi] at hhi
      dsimp [h, a', b', r₀] at *
      linarith only [hhi]
    have hr4 : r i ≤ 1 := (hrle i).trans hr₀₁
    have hleft : a' (i + 1) = a' i + r i := by simp only [a', hdouble i hi]; ring
    have hright : b' (i + 1) = a' i + 2 * h i - r i := by
      rw [hcut]; simp only [b', hdouble i hi]; ring
    have hd₁ := hDoubling₁ hw hl hdl (hr i) hr4 hgeom q μ htrim hξ.toIsWhiteNoise hA hAf
      (Set.inter_subset_left.trans (Set.inter_subset_right.trans hSband)) hWm hWfix
    have hd₂ := hDoubling₂ hw hl hdl (hr i) hr4 hgeom q μ htrim hξ.toIsWhiteNoise hA hAf
      (Set.inter_subset_left.trans (Set.inter_subset_right.trans hSband)) hWm hWfix
    have hT (ω' : Ω) : 1 ≤ T ω' := by
      let _ := reweightedLaw_probability μ (fun X => W (X, ω'))
      exact lintegral_profile_ge_one _ _ _ _ _ _
    have hQsq : (∫⁻ ω', Q ω' ^ 2 ∂P) ≤ A₁ * j := by
      have hle : (∫⁻ ω', Q ω' ^ 2 ∂P) ≤ ∫⁻ ω', Q ω' ^ 2 * T ω' ∂P :=
        lintegral_mono fun ω' => le_mul_of_one_le_right' (hT ω')
      refine hle.trans ?_
      simpa only [F, hdouble i hi, hleft, hright, hcut, ENNReal.rpow_one, Q, L, T, j] using hd₁
    have hQinv := hInv₂ η hw.d_pos hw.v_pos hdl hξ hst (hI.inter hS) μ hWm hWfix
    have hI₂ : (∫⁻ ω', Q ω' ^ (-2 : ℝ) ∂P) ≤
        (ENNReal.ofReal C₂ * A₁ ^ C₂) * j ^ C₂ := by
      refine hQinv.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hQsq hC₂.le) _).trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hC₂.le, ← mul_assoc]
    have hQm : Measurable Q := hWm.lintegral_prod_left'
    let V' : Kernel Ω Path := ⟨L, measurable_reweightedLaw (Kernel.const Ω μ)
      (hWm.comp measurable_swap)⟩
    have : IsMarkovKernel V' := ⟨fun ω' => reweightedLaw_probability μ _⟩
    have hTm : Measurable T := ratio_measurable_pair_observable V' (hF (i + 1))
    have hQpos := ratio_freshMass_pos_finite μ hWm
      (ratio_freshMean hξ.toIsWhiteNoise η hw.d_pos hw.v_pos.le hdl hA hAf hWfix)
      (fun X => (hWfix X).mono fun _ he => he.trans_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne')
    have hI₃ : (∫⁻ ω', Q ω' ^ 2 * T ω' ^ (2 * m) ∂P) ≤ A₂ * j := by
      simpa only [F, hdouble i hi, hleft, hright, hcut, Q, L, T, j] using hd₂
    simpa only [J, hi₀, ite_true, D, e, T, L, j] using
      ratio_unweight_moment P hQm hTm hQpos m hC₂.le j hI₂ hI₃
  have hJfinal := hIter P H.1 H.2 J hJ hinit hstep n B hB
  let S := R n
  let Cfresh := noiseSigma ξ (S ×ˢ Set.univ)
  let _ : MeasurableSpace Ω := mΩ
  have hCfresh : Cfresh ≤ mΩ := Foundations.Regional.noiseSigma_le hξ.toIsWhiteNoise
  have hSn : S = middleHalf a b := by simp [S, R, a', b', hrn, r₀, middleHalf]
  have hhfinal : h n = r₀ := by dsimp only [h, a', b']; rw [hrn]; dsimp [r₀]; ring
  obtain ⟨W, hW, hWfix, hWae⟩ := slab_version hξ η hw.d_pos hw.v_pos.le hdl hst (hI.inter (hR n))
    (R := S) (fun _ hx => hx.1.2) ν
  have hWm := ratio_regional_measurable hCfresh hW
  have hWae' : ∀ᵐ ω ∂P, ∀ᵐ X ∂(bridgeKernel s t ∘ₖ ν) ω,
      W (X, ω) = ENNReal.ofReal (weight η d v ξ ((I ∩ (S \ ∅)) ∩ Set.Icc s t) X ω) := by
    simpa only [Set.sdiff_empty] using hWae
  have htrans := ratio_transition hξ η hw.d_pos hw.v_pos.le hdl hst hI (hR n) MeasurableSet.empty
    (Set.empty_subset S) ν hGm hWm hWae' (hKfin n) (by simpa only [Set.sdiff_empty] using hmass)
  have hratio : ∀ᵐ ω ∂P,
      pathMass η d v ξ I s t ν G ω / pathMass η d v ξ (I \ middleHalf a b) s t ν G ω =
        ∫⁻ X, W (X, ω) ∂K n ω := by
    filter_upwards [htrans, hKeq n] with ω ht hKω
    simpa only [← hSn, hKω, Set.sdiff_empty] using ht.1.symm
  have hBE : MeasurableSet[H' n] B := (show H.1 ≤ H' n from le_sup_left) B hB
  have hM :
      (∫⁻ ω in B, (pathMass η d v ξ I s t ν G ω /
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (2 : ℝ) +
        (pathMass η d v ξ I s t ν G ω /
        pathMass η d v ξ (I \ middleHalf a b) s t ν G ω) ^ (-p) ∂P) ≤
      ∫⁻ ω in B, V * J n ω ^ m ∂P := by
    rw [lintegral_congr_ae (ae_restrict_of_ae (hratio.mono fun ω hω =>
      congrArg (fun z : ℝ≥0∞ => z ^ (2 : ℝ) + z ^ (-p)) hω))]
    have := hMark n
    refine ratio_conditional_update (hH' n) hCfresh (hInd' n) (K n) (hKm n) hW
      (F := 1) measurable_const (f := fun z => z.1 ^ (2 : ℝ) + z.1 ^ (-p))
      ((measurable_fst.pow_const _).add (measurable_fst.pow_const _)) hBE ?_
    filter_upwards [hKtrim n] with ω htrim
    let μ := K n ω
    let Q (ω' : Ω) := ∫⁻ X, W (X, ω') ∂μ
    let j := ∫⁻ p, F n p ∂(μ.prod μ)
    have hQm : Measurable Q := hWm.lintegral_prod_left'
    have hA := (hI.inter (hR n)).inter (measurableSet_Icc (a := s) (b := t))
    have hAf : volume ((I ∩ S) ∩ Set.Icc s t) < ⊤ := ((Metric.isBounded_Icc s t).subset
      (Set.inter_subset_right : (I ∩ S) ∩ Set.Icc s t ⊆ _)).measure_lt_top
    have hAs : (I ∩ S) ∩ Set.Icc s t ⊆ Set.Icc (a' n) (a' n + 2 * h n) := by
      rw [hcut]
      exact Set.inter_subset_left.trans Set.inter_subset_right
    have hs := hMiddle hw hl hdl (hh n) (hhfinal ▸ hr₀₁) q μ htrim
      hξ.toIsWhiteNoise hA hAf hAs hWm hWfix
    have hQsq : (∫⁻ ω', Q ω' ^ 2 ∂P) ≤ A₃ * j := by
      rw [hcut n] at hs
      simpa only [Q, j, F, hhfinal, hrn] using hs
    have hQinv := hInvₚ η hw.d_pos hw.v_pos hdl hξ hst (hI.inter (hR n)) μ hWm hWfix
    have hI : (∫⁻ ω', Q ω' ^ (-p) ∂P) ≤ (ENNReal.ofReal Cₚ * A₃ ^ Cₚ) * j ^ Cₚ := by
      refine hQinv.trans ((mul_le_mul_right (ENNReal.rpow_le_rpow hQsq hCₚ.le) _).trans_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ hCₚ.le, ← mul_assoc]
    have hj : 1 ≤ j := lintegral_profile_ge_one _ _ _ _ _ _
    change (∫⁻ ω', Q ω' ^ (2 : ℝ) + Q ω' ^ (-p) ∂P) ≤ _
    simp_rw [ENNReal.rpow_two]
    rw [lintegral_add_left (hQm.pow_const (2 : ℕ))]
    have hpow : j ≤ j ^ m := by
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hj hm
    have hpw := ENNReal.rpow_le_rpow_of_exponent_le hj hpm
    refine (add_le_add (hQsq.trans (mul_le_mul_right hpow _))
      (hI.trans (mul_le_mul_right hpw _))).trans_eq ?_
    rw [← add_mul]
    simp only [V, J, Nat.le_refl, ite_true, j, μ]
  refine hM.trans ?_
  rw [lintegral_const_mul V ((hJ n).pow_const m)]
  refine (mul_le_mul_right hJfinal V).trans ?_
  rw [← mul_assoc]
  change C * P B ≤ _
  have hC' : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    exact (le_of_eq (ENNReal.ofReal_toReal hC).symm).trans
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  exact mul_le_mul_left hC' _

end KPZ.Removal.SmallTorus

namespace KPZ.Weak

/-- **Lemma A.5 of paper 1** (`l.removal`) on every torus of side `l ≥ 1`. -/
public theorem noiseOneInterval : NoiseOneInterval.Stmt :=
  KPZ.Removal.SmallTorus.removal_partRatio_of twoPaths KPZ.moments_partInverse

end KPZ.Weak
