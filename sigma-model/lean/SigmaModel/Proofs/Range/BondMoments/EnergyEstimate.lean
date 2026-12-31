module

public import SigmaModel.Proofs.Range.BondMoments.Cylinder
public import SigmaModel.Proofs.Point.SlowTests.Cylinder

/-! RelaxBondTestEnergy, P2:L6379–6389. Construct the actual centred graph pairs. -/

public section

open MeasureTheory Classical
open scoped ENNReal InnerProductSpace

namespace SigmaModel.RelaxBondTestEnergy

variable {n R : ℕ} [NeZero R]

private theorem two_moment {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [CompactSpace Ω] [BorelSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {v : Ω → E}
    (hv : Continuous v) {M : ℝ} (hM : 0 ≤ M)
    (hm : eLpNorm v 4 μ ≤ ENNReal.ofReal M) :
    (∫ q, ‖v q‖ ^ 2 ∂μ) ≤ M ^ 2 := by
  have hm2 := (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := v)
    (show (2 : ℝ≥0∞) ≤ 4 by norm_num)).trans hm
  have hi : MemLp v 2 μ := hv.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)] at hm2
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two] at hm2
  rw [← Real.sqrt_eq_rpow] at hm2
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm2
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal hM] at h
  exact (Real.sq_sqrt (integral_nonneg (μ := μ) (fun q => sq_nonneg ‖v q‖))).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

private theorem raw_norm (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (β : ℝ) (f : Site R R → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal M) :
    ‖ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f)‖ ≤ M^2 := by
  have hv : Continuous (relaxBondV (n := n) β f) := by
    unfold relaxBondV
    fun_prop
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ _)]
  have he : eLpNorm (relaxBondEnergy (n := n) β f) 2 μ =
      eLpNorm (fun q => ‖relaxBondV (n := n) β f q‖ ^ 2) 2 μ := by
    apply eLpNorm_congr_norm_ae (relaxBondEnergy β f).continuous.aestronglyMeasurable
      (hv.norm.pow 2).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun q => by simp [relaxBondEnergy]
  rw [he]
  have h := eLpNorm_norm_rpow (μ := μ) (p := 2) (q := 2) _
    hv.aestronglyMeasurable (by norm_num)
  norm_num [ENNReal.rpow_natCast] at h
  rw [h]
  have hh := pow_le_pow_left' hm 2
  rw [← ENNReal.ofReal_pow hM] at hh
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (sq_nonneg _))

omit [NeZero R] in
private theorem chord_norm_rot (β : ℝ) (a b : Site R R)
    (g : Amb n ≃ₗᵢ[ℝ] Amb n) (q : Config (Site R R) n) :
    ‖chord β a b (rotConfig g q)‖ = ‖chord β a b q‖ := by
  rw [chord_eq, chord_eq]
  change ‖√β • (g (q a) - g (q b))‖ = _
  rw [← map_sub, ← map_smul, g.norm_map]

private theorem bondPair (μ : Measure (Config (Site R R) n)) [IsProbabilityMeasure μ]
    (β : ℝ) (hβ : 0 ≤ β) (a b : Site R R) (f : Site R R → ℝ)
    (hf : ∀ q : Config (Site R R) n, relaxBondV β f q = chord β a b q)
    {M : ℝ} (hM : 0 ≤ M)
    (hm : eLpNorm (relaxBondV (n := n) β f) 4 μ ≤ ENNReal.ofReal M) :
    ∃ F : RangeState μ, IsInvariantTest μ {a,b} F ∧ F ∈ gradGraph μ ∧
      F.fst = relaxBondW μ β f ∧ ‖F.fst‖ ≤ 2*M^2 ∧ ‖F.snd‖ ^ 2 ≤ 8*β*M^2 := by
  let c := ∫ q, ‖chord (n := n) β a b q‖ ^ 2 ∂μ
  let L := bondCylinder (n := n) β c a b
  let F := PointSlow.cylinderPair μ L
  have hv := chord_continuous (n := n) β a b
  have hm' : eLpNorm (chord (n := n) β a b) 4 μ ≤ ENNReal.ofReal M := by
    rwa [show chord (n := n) β a b = relaxBondV β f from (funext hf).symm]
  have hc : c ≤ M^2 := two_moment hv hM hm'
  have hc0 : 0 ≤ c := integral_nonneg fun q => sq_nonneg _
  have hraw : ∀ q : Config (Site R R) n, relaxBondEnergy β f q =
      (‖chord β a b q‖ ^ 2 : ℝ) := by
    intro q
    change (↑(‖relaxBondV β f q‖ ^ 2) : ℂ) = _
    rw [hf]
  have hmean : (∫ q, relaxBondEnergy β f q ∂μ) = (c : ℂ) := by
    rw [show (relaxBondEnergy β f : Config (Site R R) n → ℂ) =
      fun q => ((‖chord β a b q‖ ^ 2 : ℝ) : ℂ) from funext hraw, integral_complex_ofReal]
  have hval : F.fst = relaxBondW μ β f := by
    apply Lp.ext
    unfold relaxBondW
    filter_upwards [PointSlow.cylinderPair_val μ L,
      Lp.coeFn_sub (ContinuousMap.toLp 2 μ ℂ (relaxBondEnergy β f))
        (Lp.const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (relaxBondEnergy β f),
      Lp.coeFn_const 2 μ (∫ q, relaxBondEnergy β f q ∂μ)] with q h1 h2 h3 h4
    rw [h1, h2]
    rw [Pi.sub_apply, h3, h4, Function.const_apply, hmean, hraw]
    simp only [L, bondCylinder_val, Complex.ofReal_sub]
  have hsites : L.sites = ({a,b} : Finset (Site R R)) := by
    simp only [L, bondCylinder_sites]
    ext x
    simp
  refine ⟨F, ⟨L, ?_, ?_, ?_, ?_, PointSlow.cylinderPair_val μ L,
    PointSlow.cylinderPair_grad μ L⟩, PointSlow.cylinderPair_mem μ L, hval, ?_, ?_⟩
  · rw [hsites]
  · intro q
    rw [show L.val q = _ from bondCylinder_val β c a b q, Complex.ofReal_im]
  · intro g q
    simp only [L, bondCylinder_val, chord_norm_rot]
  · simp only [L, bondCylinder_val]
    have hi : Integrable (fun q => ‖chord (n := n) β a b q‖ ^ 2) μ :=
      (hv.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_complex_ofReal, integral_sub hi (integrable_const c)]
    simp [c]
  · rw [hval, relaxBondW, hmean]
    refine (norm_sub_le _ _).trans ?_
    have hconst : ‖Lp.const (E := ℂ) 2 μ (c : ℂ)‖ = c := by
      rw [Lp.norm_const _ _ _ (by norm_num), Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc0]
      simp
    rw [hconst]
    linarith [raw_norm μ β f hM hm]
  · rw [PointSlow.cylinderPair_energy, hsites]
    have he (q : Config (Site R R) n) :
        ∑ x ∈ ({a,b} : Finset (Site R R)), ‖L.grad q x‖ ^ 2 ≤
          8 * β * ‖chord β a b q‖ ^ 2 := by
      calc
        _ ≤ ∑ x ∈ ({a,b} : Finset (Site R R)), 4 * β * ‖chord β a b q‖ ^ 2 :=
          Finset.sum_le_sum fun x hx => by
            have hbnd := bondCylinder_grad_sq_le β c hβ a b q x
            split_ifs at hbnd with hx'
            · exact hbnd
            · exact (hx' (by simpa only [Finset.mem_insert, Finset.mem_singleton] using
                (show x = a ∨ x = b by simpa only [Finset.mem_insert,
                  Finset.mem_singleton] using hx))).elim
        _ ≤ _ := by
          by_cases hab : a = b
          · simp [hab]
            nlinarith [mul_nonneg hβ (sq_nonneg ‖chord β b b q‖)]
          · simp [hab]
            ring_nf
            exact le_rfl
    have hI := integral_mono (μ := μ)
      ((continuous_finsetSum _ fun x _ => (ModelClosable.continuous_grad L x).norm.pow 2
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (hv.norm.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) he
    change (∫ q, ∑ x ∈ ({a,b} : Finset (Site R R)), ‖L.grad q x‖ ^ 2 ∂μ) ≤
      (∫ q, (8 * β) * ‖chord β a b q‖ ^ 2 ∂μ) at hI
    rw [integral_const_mul] at hI
    exact hI.trans (mul_le_mul_of_nonneg_left hc (by positivity))

private theorem array_chord (β : ℝ) (a b : Site R R) (q : Config (Site R R) n) :
    relaxBondV β (fun x => (if x = a then 1 else 0) - (if x = b then 1 else 0)) q =
      chord β a b q := by
  rw [relaxBondV, chord_eq]
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem f_chord (β : ℝ) (q : Config (Site R R) n) :
    relaxBondV β (relaxBondF R) q = chord β 0 (step R R 1) q := by
  exact array_chord β _ _ q

private theorem g_chord (β : ℝ) (q : Config (Site R R) n) :
    relaxBondV β (relaxBondG R) q = chord β (step R R 0) (step R R 0 + step R R 1) q := by
  rw [show relaxBondG R = fun x =>
      (if x = step R R 0 then 1 else 0) -
        (if x = step R R 0 + step R R 1 then 1 else 0) by
    funext x
    simp [relaxBondG, relaxBondF, sub_eq_iff_eq_add, add_comm]]
  exact array_chord β _ _ q

end RelaxBondTestEnergy

open RelaxBondTestEnergy in
theorem RelaxBondTestEnergy.from_moments (hm : RelaxBondMoments.Stmt) :
    RelaxBondTestEnergy.Stmt := by
  intro n hn a ha
  obtain ⟨K, hK, hm⟩ := hm n hn a ha 4 (by norm_num)
  obtain ⟨β₀, hβ₀, hm⟩ := hm 1 le_rfl
  let M := K * √(Real.log 3)
  have hM : 0 < M := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp [M]
    positivity
  refine ⟨16 * M^2, β₀, by positivity, hβ₀, ?_⟩
  intro β hβ R _ hR haR μ _
  have hβ' := hβ₀.trans_le hβ
  have hF : eLpNorm (relaxBondV (n := n) β (relaxBondF R)) 4 μ ≤ ENNReal.ofReal M := by
    rw [show relaxBondV (n := n) β (relaxBondF R) = _ from funext (f_chord β)]
    rw [show chord (n := n) β 0 (step R R 1) = _ from funext (chord_eq β _ _)]
    have h := hm β hβ R hR haR 0 1
    norm_num [M, μ] at h ⊢
    exact h
  have hG : eLpNorm (relaxBondV (n := n) β (relaxBondG R)) 4 μ ≤ ENNReal.ofReal M := by
    rw [show relaxBondV (n := n) β (relaxBondG R) = _ from funext (g_chord β)]
    rw [show chord (n := n) β (step R R 0) (step R R 0 + step R R 1) = _ from
      funext (chord_eq β _ _)]
    have h := hm β hβ R hR haR (step R R 0) 1
    norm_num [M, μ] at h ⊢
    exact h
  obtain ⟨F, hFi, hFg, hFv, hFn, hFe⟩ :=
    bondPair μ β hβ'.le 0 (step R R 1) (relaxBondF R) (f_chord β) hM.le hF
  obtain ⟨G, hGi, hGg, hGv, hGn, hGe⟩ :=
    bondPair μ β hβ'.le (step R R 0) (step R R 0 + step R R 1) (relaxBondG R)
      (g_chord β) hM.le hG
  exact ⟨F, G, hFi, hGi, hFg, hGg, hFv, hGv, by linarith [sq_nonneg M],
    by linarith [sq_nonneg M], by linarith only [hFe, hGe]⟩

end SigmaModel
