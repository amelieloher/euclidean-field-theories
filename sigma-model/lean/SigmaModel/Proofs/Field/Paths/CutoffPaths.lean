module

public import SigmaModel.Proofs.Field.Paths.CellVersions
public import SigmaModel.Proofs.Field.Paths.CutoffPairing
public import SigmaModel.Proofs.Field.Paths.PathSeries
public import SigmaModel.Proofs.Bg.Paths.Bessel.Operators
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable

/-! `FieldCutoffPaths` (L8280–L8297), including the uniform second moment at L8295. -/

public section

open MeasureTheory Filter Set
open scoped ENNReal SchwartzMap

namespace SigmaModel.FieldPaths

open Bg Bg.DyadicNegativeSobolev

private theorem summable_step_bounds {α p K M : ℝ} (hα : 4 / p < α) :
    Summable (fun l : ℕ => K * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) *
      (2 * (M * ((2 : ℝ) ^ (4 / p)) ^ (l + 4) * (((l + 4 : ℕ) : ℝ) + 1)))) := by
  let G : ℝ := 2 ^ (4 / p)
  let r : ℝ := 2 ^ (-α + 4 / p)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs₀ := summable_geometric_of_lt_one hr.le hr₁
  have hs₁ := summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr.le])
  have hs : Summable fun l : ℕ => r ^ l * ((l : ℝ) + 5) := by
    have h := hs₁.add (hs₀.mul_left (5 : ℝ))
    exact h.congr fun l => by simp [mul_add, mul_comm]
  refine (hs.mul_left (K * (2 : ℝ) ^ (-α * 3) * (2 * M * G ^ 4))).congr fun l => ?_
  have hE : (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) =
      (2 : ℝ) ^ (-α * 3) * ((2 : ℝ) ^ (-α)) ^ l := by
    rw [Nat.cast_add, show -α * ((l : ℝ) + ↑(3 : ℕ)) = -α * 3 + -α * (l : ℝ) by
      push_cast; ring, Real.rpow_add (by norm_num)]
    congr 1
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hG : (2 : ℝ) ^ (-α) * G = r := (Real.rpow_add (by norm_num) _ _).symm
  rw [hE, pow_add, ← hG, mul_pow]
  push_cast
  change _ = K * (_ * _) * (2 * (M * (G ^ l * G ^ 4) * ((l : ℝ) + 4 + 1)))
  ring

private theorem normalized_cutoff {n : ℕ} (hn : 3 ≤ n) (h : E2 → ℝ) (hh : IsAnchorWeight h)
    {T ε ρ : ℝ} (hT : 0 < T) (hε : 0 < ε) (hρ : 0 < ρ)
    (χ : E2 → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    {a : E2} {L : ℝ} (hL : 0 < L) {ψ : 𝓢(E2, ℂ)} (hψ : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ fourierSquareInterior a L)
    (hs : ∀ x, ρ < ‖x‖ → χ x = 0) (hball : Metric.closedBall 0 ρ ⊆ fourierSquare a L)
    (hχ₁ : ∀ x, ‖χ x‖ ≤ 1) (hχL : ∀ x, ‖χ x‖ ≤ L)
    (hgeo : ∀ l (i : CellIndex (l + 3)) x y, x ∈ dyadicCell a L (l + 3) i →
      y ∈ dyadicCell a L (l + 3) i → χ x ≠ 0 → ψ y = 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (E : Ω → Amb n) (W : (ℝ × E2 → ℝ) → Ω → Amb n), IsLimitData P E W →
        ∃ Y : Ω → PathSpace n ε T,
          IsLimitPath P E W h χ Y ∧ AEMeasurable (fun o => (E o, Y o)) P ∧
          (∫⁻ o, ‖Y o‖ₑ ^ 2 ∂P) ≤ ENNReal.ofReal C := by
  classical
  let α := min ε (1 / 2)
  have hα : 0 < α := lt_min hε (by norm_num)
  have hα₁ : α < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hαε : α ≤ ε := min_le_left _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (2 + 2 / α)
  have hm₂ : 2 ≤ m := by
    have hm' : (2 : ℝ) ≤ m := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hα]
    exact_mod_cast hm'
  let p : ℝ := 2 * m
  have hp : 0 < p := by dsimp [p]; exact_mod_cast (show 0 < 2 * m by omega)
  have hpα : 4 / p < α := by
    apply (div_lt_iff₀ hp).2
    have h := (div_lt_iff₀ hα).1 (show 2 / α < (m : ℝ) by linarith)
    dsimp [p]
    linarith
  obtain ⟨S, hS⟩ := BesselLocalize.proof n a L ε hL hε.le ψ hψ hψs
  obtain ⟨F, hF, _, hFc⟩ := PeriodicFourier.proof n a L ε hL hε.le
  obtain ⟨B, hB, hstep⟩ := fourier_step_difference_bound (n := n) (a := a) hL hα hα₁ hαε
  have hχm : MemLp χ 2 volume := hχ.memLp_of_hasCompactSupport hχc
  obtain ⟨M, hM, hcell⟩ := cell_versions hn h hh hT hρ m hm₂ a hL χ hχ hχm hχ₁ hχL hs
  let V := (2 : ℝ) ^ (4 / p)
  let R (l : ℕ) : ℝ := M * V ^ l * ((l : ℝ) + 1)
  let K := max 1 ‖S‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hKS : ‖S‖ ≤ K := le_max_right _ _
  have hR (l : ℕ) : 0 < R l := by dsimp [R, V]; positivity
  have hRmono : Monotone R := by
    intro i j hij
    have hV : 1 ≤ V := Real.one_le_rpow (by norm_num) (by positivity)
    dsimp [R]
    gcongr
  let a₀ := K * R 3
  let b (l : ℕ) := K * B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) * (2 * R (l + 4))
  have ha₀ : 0 ≤ a₀ := by dsimp [a₀]; positivity
  have hb (l : ℕ) : 0 ≤ b l := by dsimp [b]; positivity
  have hbs : Summable b := summable_step_bounds (K := K * B) (M := M) hpα
  refine ⟨(a₀ + ∑' l, b l) ^ 2 + 1, by positivity, ?_⟩
  intro Ω _ P _ E W hd
  obtain ⟨U, hU, hUt, hUz, hUb⟩ := hcell Ω P E W hd
  have hcoh := cell_versions_coherent hd hh hρ hL hχm hs U hUt
  let Z := fun l o => squarePath a hL (fun i => complexPath (U (l + 3) i o))
  let H := S.comp F
  let φ : C(Lp (ComplexValues n) 2 (fourierSquareMeasure a L), HNeg n ε) :=
    ⟨H, H.continuous⟩
  let X : ℕ → Ω → PathSpace n ε T := fun l o => φ.comp (Z l o)
  have hZ (l : ℕ) : AEStronglyMeasurable (Z l) P :=
    aestronglyMeasurable_squarePath a hL _ (fun i =>
      complexPath_continuous.comp_aestronglyMeasurable (hU _ i).aestronglyMeasurable)
  have hX (l : ℕ) : AEStronglyMeasurable (X l) P :=
    φ.continuous_postcomp.comp_aestronglyMeasurable (hZ l)
  have hZb (l : ℕ) : eLpNorm (Z l) 2 P ≤ ENNReal.ofReal (R (l + 3)) :=
    squarePath_bound a hL _ (hU (l + 3)) (hR _).le (hUb (l + 3))
  have hX₀ : eLpNorm (X 0) 2 P ≤ ENNReal.ofReal a₀ := by
    have hn (o : Ω) : ‖X 0 o‖ ≤ K * ‖Z 0 o‖ := by
      refine path_norm_le_mul _ _ hK.le fun t => ?_
      change ‖S (F (Z 0 o t))‖ ≤ K * ‖Z 0 o t‖
      calc
        _ ≤ ‖S‖ * ‖F (Z 0 o t)‖ := S.le_opNorm _
        _ ≤ K * (1 * ‖Z 0 o t‖) := mul_le_mul hKS
          ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hF (norm_nonneg _)))
          (norm_nonneg _) hK.le
        _ = _ := by rw [one_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hX 0)
      (Filter.Eventually.of_forall hn) 2).trans ((mul_le_mul' le_rfl (hZb 0)).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hK.le]
  have hdiff (l : ℕ) :
      eLpNorm (fun o => X (l + 1) o - X l o) 2 P ≤ ENNReal.ofReal (b l) := by
    let k := K * B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ))
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hn : ∀ᵐ o ∂P, ‖X (l + 1) o - X l o‖ ≤ k * ‖Z (l + 1) o - Z l o‖ := by
      filter_upwards [hcoh] with o ho
      refine path_norm_le_mul _ _ hk fun t => ?_
      change ‖S (F (Z (l + 1) o t)) - S (F (Z l o t))‖ ≤
        k * ‖Z (l + 1) o t - Z l o t‖
      rw [← map_sub, ← map_sub]
      have hZdiff : ‖F (Z (l + 1) o t - Z l o t)‖ ≤
          B * (2 : ℝ) ^ (-α * ((l + 3 : ℕ) : ℝ)) * ‖Z (l + 1) o t - Z l o t‖ := by
        simp only [Z, squarePath_apply, complexPath_apply]
        apply hstep F hFc (l + 3)
        intro i
        rw [ho (l + 3) i t]
        simp only [← complexify_apply, map_sum, map_smul]
      calc
        _ ≤ ‖S‖ * ‖F (Z (l + 1) o t - Z l o t)‖ := S.le_opNorm _
        _ ≤ K * (B * 2 ^ (-α * ((l + 3 : ℕ) : ℝ)) * ‖Z (l + 1) o t - Z l o t‖) :=
          mul_le_mul hKS hZdiff (norm_nonneg _) hK.le
        _ = _ := by dsimp [k]; ring
    have hz : eLpNorm (fun o => Z (l + 1) o - Z l o) 2 P ≤
        ENNReal.ofReal (2 * R (l + 4)) := by
      change eLpNorm (Z (l + 1) - Z l) 2 P ≤ ENNReal.ofReal (2 * R (l + 4))
      refine (eLpNorm_sub_le (by norm_num)).trans ?_
      have hh := (hZb l).trans (ENNReal.ofReal_le_ofReal (hRmono (show l + 3 ≤ l + 4 by omega)))
      refine (add_le_add (hZb (l + 1)) hh).trans_eq ?_
      rw [← ENNReal.ofReal_add (hR _).le (hR _).le, two_mul]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((hX _).sub (hX _)) hn 2).trans
      ((mul_le_mul' le_rfl hz).trans_eq ?_)
    rw [← ENNReal.ofReal_mul hk]
  obtain ⟨Y, hY, hlim, hYm⟩ := path_limit_of_summable_differences P X ha₀ hX₀ b hb hbs hdiff
  have hpair (l : ℕ) (o : Ω) (t : Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) :
      (X l o t).toDistr g =
        ∫ x, g x • spatialStep a L (l + 3) (fun i => toC (U (l + 3) i o t)) x := by
    let v (i : CellIndex (l + 3)) := toC (U (l + 3) i o t)
    let f := spatialStep a L (l + 3) v
    have hfQ x (hx : f x ≠ 0) : x ∈ fourierSquare a L :=
      not_not.mp fun hn => hx (spatialStep_off_square hL v hn)
    have hfψ x (hx : f x ≠ 0) : ψ x = 1 := by
      have hxQ := hfQ x hx
      rw [← cell_iUnion a L hL (l + 3)] at hxQ
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxQ
      have hv : v i ≠ 0 := (spatialStep_of_mem hL v hi) ▸ hx
      by_contra hn
      have hz : ∀ y ∈ dyadicCell a L (l + 3) i, χ y = 0 :=
        fun y hy => not_not.mp fun hy' => hn (hgeo l i y x hy hi hy')
      apply hv
      change toC (U (l + 3) i o t) = 0
      rw [hUz _ _ hz o, ContinuousMap.zero_apply, ← complexify_apply, map_zero]
    have hz (k : Fin 2 → ℤ) : F (Z l o t) k = weightedSquareCoeff a L ε f k := by
      simp only [Z, squarePath_apply, complexPath_apply, squareStepCLM_apply]
      exact hFc f (spatialStep_memLp hL v) k
    exact localize_pairing hL hε.le hψ hψs S hS (spatialStep_memLp_volume hL v)
      hfψ hfQ _ hz g
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  exact ⟨Y, identify_cutoff hn hd hh hT hρ hL χ hχ hχc hχ₁ hs hball X Y hlim U hUt hpair,
    hd.measurable_dir.aemeasurable.prodMk hY.aemeasurable,
    hYm.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

end SigmaModel.FieldPaths

namespace SigmaModel

open FieldPaths

theorem FieldCutoffPaths.proof : FieldCutoffPaths.Stmt := by
  intro n hn h hh T ε hT hε χ hχ hχc
  obtain ⟨ρ, a, L, ψ, hρ, hL, hψ, hψs, hs, hball, hgeo⟩ := cutoff_geometry χ hχc
  obtain ⟨B, hB⟩ := hχc.isCompact.exists_bound_of_continuousOn hχ.continuous.continuousOn
  have hbound (x : E2) : ‖χ x‖ ≤ |B| := by
    by_cases hx : χ x = 0
    · simp [hx]
    · exact (hB x (subset_closure hx)).trans (le_abs_self _)
  let c := (1 + |B|) * (1 + L⁻¹)
  have hc : 0 < c := by dsimp [c]; positivity
  let χ₀ : E2 → ℝ := c⁻¹ • χ
  have hχ₀ : Continuous χ₀ := hχ.continuous.const_smul _
  have hχ₀c : HasCompactSupport χ₀ := hχc.of_isClosed_subset isClosed_closure <|
    closure_mono fun x hx => fun h => hx (by simp [χ₀, h])
  have hχ₀s x (hx : ρ < ‖x‖) : χ₀ x = 0 := by simp [χ₀, hs x hx]
  have hχ₀₁ x : ‖χ₀ x‖ ≤ 1 := by
    change ‖c⁻¹ * χ x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, div_le_iff₀ hc, one_mul]
    exact (hbound x).trans (by
      dsimp [c]
      nlinarith only [abs_nonneg B, inv_nonneg.mpr hL.le,
        mul_nonneg (abs_nonneg B) (inv_nonneg.mpr hL.le)])
  have hχ₀L x : ‖χ₀ x‖ ≤ L := by
    change ‖c⁻¹ * χ x‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_eq_div, div_le_iff₀ hc]
    have he : L * c = (1 + |B|) * (L + 1) := by
      dsimp [c]
      field_simp [hL.ne']
    rw [he]
    exact (hbound x).trans (by nlinarith only [hL, abs_nonneg B, mul_nonneg hL.le (abs_nonneg B)])
  have hgeo₀ l i x y hx hy (hn : χ₀ x ≠ 0) : ψ y = 1 :=
    hgeo l i x y hx hy (fun hz => hn (by simp [χ₀, hz]))
  obtain ⟨C, hC, H⟩ := normalized_cutoff hn h hh hT hε hρ χ₀ hχ₀ hχ₀c hL hψ hψs
    hχ₀s hball hχ₀₁ hχ₀L hgeo₀
  refine ⟨c ^ 2 * C, by positivity, ?_⟩
  intro Ω _ P _ E W hd
  obtain ⟨Y, hY, hm, hYm⟩ := H Ω P E W hd
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let Y' := fun o => (c : ℂ) • Y o
  have hY'm : AEMeasurable Y' P :=
    (continuous_const_smul (c : ℂ) : Continuous ((c : ℂ) • · : PathSpace n ε T → _)).measurable
      |>.comp_aemeasurable hm.snd
  refine ⟨Y', ?_, hd.measurable_dir.aemeasurable.prodMk hY'm, ?_⟩
  · intro t g
    obtain ⟨_, _, HP⟩ := FieldPast.proof h hh T ρ hT.le hρ
    have hscale (f : E2 → ℝ) (hf : Continuous f) :
        limitField E W h t (fun x => f x * χ x) =ᵐ[P]
          fun o => c • limitField E W h t (fun x => f x * χ₀ x) o := by
      let A := fun x => f x * χ₀ x
      have hA : MemLp A 2 volume := (hf.mul hχ₀).memLp_of_hasCompactSupport
        (hχ₀c.mul_left (f := f))
      have hAs x (hx : ρ < ‖x‖) : A x = 0 := by simp [A, hχ₀s x hx]
      have he : (fun x => f x * χ x) = c • A := by
        funext x
        dsimp [A, χ₀]
        rw [show c * (f x * (c⁻¹ * χ x)) = (c * c⁻¹) * (f x * χ x) by ring,
          mul_inv_cancel₀ hc.ne', one_mul]
      rw [he]
      exact limitField_smul hd (integrable_supported hA hAs) (HP _ hA hAs t t.2).1 c
    filter_upwards [hY t g, hscale (fun x => (g x).re) (Complex.continuous_re.comp g.continuous),
      hscale (fun x => (g x).im) (Complex.continuous_im.comp g.continuous)] with o ho hr hi
    rw [hr, hi]
    change (((c : ℂ) • Y o t).toDistr) g = _
    rw [BesselPotentialSpace.toDistr_smul, smul_apply, ho, smul_add]
    simp only [← complexify_apply, map_smul]
    apply PiLp.ext
    intro j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul]
    let r := complexify n (limitField E W h t (fun x => (g x).re * χ₀ x) o) j
    let i := complexify n (limitField E W h t (fun x => (g x).im * χ₀ x) o) j
    let c' : ℂ := c
    change c' * r + c' * (Complex.I * i) = c' * r + Complex.I * (c' * i)
    ring
  · have hYm' (o : Ω) : ‖Y' o‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖Y o‖ₑ ^ 2 := by
      dsimp only [Y']
      rw [enorm_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le,
        mul_pow, ENNReal.ofReal_pow hc.le]
    simp_rw [hYm']
    rw [lintegral_const_mul'' _ (hm.snd.enorm.pow_const 2), ENNReal.ofReal_mul (sq_nonneg c)]
    exact mul_le_mul' le_rfl hYm

end SigmaModel
