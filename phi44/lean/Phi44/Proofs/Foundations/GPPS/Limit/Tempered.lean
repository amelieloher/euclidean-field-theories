module

public import Phi44.Statements.S9.GibbsMoments
import Phi44.Proofs.Foundations.GPPS.Limit.Kernel
import Phi44.Proofs.Foundations.GPPS.Limit.Box
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The uniform Gaussian moment of tempered states -/

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace Phi44.Proofs.GPPSLimit

private theorem abs_le_of_mem_box {r : ℕ} {x : Site} (hx : x ∈ box r) (k : Fin 4) :
    |x k| ≤ (r : ℤ) := abs_le.mpr (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) k))

public theorem exterior_mem_box {r : ℕ} {z : Site} (hz : IsExteriorNeighbour (box r) z) :
    z ∈ box (r + 1) := by
  obtain ⟨_, k, hk⟩ := hz
  rw [box, Fintype.mem_piFinset]
  intro i
  have hunit : |unitVec k i| ≤ (1 : ℤ) := by
    by_cases h : i = k
    · subst i; simp [unitVec]
    · simp [unitVec, Pi.single_eq_of_ne h]
  apply Finset.mem_Icc.mpr
  apply abs_le.mp
  rcases hk with h | h
  · have hh := abs_le_of_mem_box h i
    change |z i + unitVec k i| ≤ (r : ℤ) at hh
    rw [Nat.cast_add, Nat.cast_one]
    rw [← add_sub_cancel_right (z i) (unitVec k i)]
    exact (abs_sub ..).trans (add_le_add hh hunit)
  · have hh := abs_le_of_mem_box h i
    change |z i - unitVec k i| ≤ (r : ℤ) at hh
    rw [Nat.cast_add, Nat.cast_one]
    rw [← sub_add_cancel (z i) (unitVec k i)]
    exact (abs_add_le ..).trans (add_le_add hh hunit)

private theorem box_mem_siteBall {r : ℕ} {x : Site} (hx : x ∈ box r) :
    x ∈ siteBall (2 * r) := by
  have hab (i : Fin 4) := abs_le_of_mem_box hx i
  rw [siteBall, mem_filter]
  constructor
  · rw [box, Fintype.mem_piFinset]
    intro i
    refine Finset.mem_Icc.mpr (abs_le.mp ((hab i).trans ?_))
    push_cast
    omega
  · dsimp only [siteNorm]
    have h (i : Fin 4) : (x i : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := by
      have hh : |(x i : ℝ)| ≤ r := by
        rw [← Int.cast_abs]
        exact (Int.cast_le (R := ℝ)).mpr (hab i)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg (α := ℝ) r)).2 hh
    have hs : (∑ i, (x i : ℝ) ^ 2) ≤ 4 * (r : ℝ) ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin 4, (r : ℝ) ^ 2 := sum_le_sum fun i _ => h i
        _ = _ := by simp
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_le_left (by positivity)]
    nlinarith only [hs]

private theorem box_card (r : ℕ) : (box r).card = (2 * r + 1) ^ 4 := by
  have h : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by rw [Int.card_Icc]; omega
  simp only [box, Fintype.card_piFinset, h, prod_const, card_univ, Fintype.card_fin]

private noncomputable def exteriorBound (C : ℝ) (r : ℕ) : ℝ :=
  (1 + |C|) * (4 * (r : ℝ) + 5) ^ 4

private theorem exterior_bound_ok (η : Field) {C : ℝ}
    (hC : ∀ r : ℕ, ∑ z ∈ siteBall r, η z ^ 2 ≤ C * (siteBall r).card) (r : ℕ) :
    ExteriorBoundedBy (box r) η (exteriorBound C r) := by
  intro z hz
  let k := 2 * (r + 1)
  have hmem : z ∈ siteBall k := box_mem_siteBall (exterior_mem_box hz)
  have hs := (single_le_sum (f := fun x => η x ^ 2) (fun _ _ => sq_nonneg _) hmem).trans (hC k)
  have hcard : ((siteBall k).card : ℝ) ≤ (4 * (r : ℝ) + 5) ^ 4 := by
    have hh := card_le_card (filter_subset _ (box k) : siteBall k ⊆ box k)
    rw [box_card] at hh
    have hk : (2 * (k : ℝ) + 1) = 4 * (r : ℝ) + 5 := by dsimp [k]; push_cast; ring
    rw [← hk]
    exact_mod_cast hh
  have hs' : η z ^ 2 ≤ |C| * (4 * (r : ℝ) + 5) ^ 4 :=
    hs.trans (mul_le_mul (le_abs_self _) hcard (by positivity) (abs_nonneg _))
  have hpoly : 1 ≤ (4 * (r : ℝ) + 5) ^ 4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) r])
  have hab : |η z| ≤ 1 + η z ^ 2 := by nlinarith only [sq_nonneg (|η z| - 1), sq_abs (η z), abs_nonneg (η z)]
  exact hab.trans (by unfold exteriorBound; nlinarith only [hs', hpoly])

private theorem distance_from_fixed_site (r : ℕ) (x : Site) :
    r - l1Dist x 0 ≤ distToExterior (box r) x := by
  have hnonempty : {n | ∃ z, z ∉ box r ∧ l1Dist x z = n}.Nonempty := by
    let z : Site := fun _ => (r : ℤ) + 1
    refine ⟨l1Dist x z, z, ?_, rfl⟩
    intro hz
    have hh := abs_le_of_mem_box hz 0
    dsimp only [z] at hh
    rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℤ) + 1)] at hh
    omega
  unfold distToExterior
  refine le_csInf hnonempty ?_
  rintro n ⟨z, hz, rfl⟩
  by_contra! hsmall
  apply hz
  rw [box, Fintype.mem_piFinset]
  intro k
  have h (u v : Site) : (u k - v k).natAbs ≤ l1Dist u v :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (u i - v i).natAbs) (Finset.mem_univ k)
  have hc : (↑(x k - z k).natAbs : ℤ) ≤ l1Dist x z := by exact_mod_cast h x z
  have hx : (↑(x k - (0 : Site) k).natAbs : ℤ) ≤ l1Dist x 0 := by exact_mod_cast h x 0
  rw [Int.natCast_natAbs, abs_le] at hc hx
  simp only [Pi.zero_apply, sub_zero] at hx
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private theorem exterior_bound_decay_at (C : ℝ) (x : Site) :
    Tendsto (fun r : ℕ => exteriorBound C r ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (box r) x)
      atTop (𝓝 0) := by
  let R := l1Dist x 0
  let B : ℝ := ((1 + |C|) ^ 2 * 9 ^ 8) * 2 ^ R
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)).const_mul B
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop R] with r hr hR
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpow : (2⁻¹ : ℝ) ^ distToExterior (box r) x ≤ (2⁻¹ : ℝ) ^ (r - R) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (distance_from_fixed_site r x)
  have hρ : exteriorBound C r ^ 2 ≤ (1 + |C|) ^ 2 * (9 * (r : ℝ)) ^ 8 := by
    rw [exteriorBound, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 8) (by positivity)
  have hq : (2⁻¹ : ℝ) ^ (r - R) = (2 : ℝ) ^ R / (2 : ℝ) ^ r := by
    rw [inv_pow]
    conv_rhs => rw [← Nat.sub_add_cancel hR, pow_add]
    field_simp
  have hh := mul_le_mul hρ hpow (by positivity) (by positivity)
  convert hh using 1
  rw [hq, mul_pow]
  unfold B
  ring

private noncomputable def goodRadius (r : ℕ) (x : Site) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ distToExterior (box r) x)

private theorem goodRadius_factor (r : ℕ) (x : Site) :
    goodRadius r x ^ 2 * (2⁻¹ : ℝ) ^ distToExterior (box r) x = 1 := by
  unfold goodRadius
  rw [Real.sq_sqrt (by positivity), inv_pow, mul_inv_cancel₀ (by positivity)]

private theorem measurable_exteriorBounded (U : Finset Site) (ρ : ℝ) :
    MeasurableSet {φ : Field | ExteriorBoundedBy U φ ρ} := by
  classical
  have he : {φ : Field | ExteriorBoundedBy U φ ρ} =
      ⋂ z : Site, {φ | IsExteriorNeighbour U z → |φ z| ≤ ρ} := by
    ext φ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ExteriorBoundedBy]
  rw [he]
  refine MeasurableSet.iInter fun z => ?_
  by_cases hz : IsExteriorNeighbour U z
  · simpa only [hz, true_implies] using
      measurableSet_le (show Measurable (fun φ : Field => |φ z|) by fun_prop)
        (measurable_const (a := ρ))
  · simp only [hz, false_implies, Set.ofPred_true]
    exact MeasurableSet.univ

private theorem exteriorBounded_glue (U : Finset Site) (ρ : ℝ) (η : Field) (z : U → ℝ) :
    ExteriorBoundedBy U (glue U z η) ρ ↔ ExteriorBoundedBy U η ρ := by
  unfold ExteriorBoundedBy
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro hx
  rw [glue, dite_eq_right hx.1]

/-- Every tempered zero-field Gibbs measure has a site-uniform quadratic
exponential moment (phi44.tex, Lemma 9.2, Step 1, lines 2769–2771). -/
public theorem tempered_quadratic_exponential (hm : GibbsMoments.Stmt)
    {g : ℝ} (hg : 0 < g) (lam : ℝ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {μ : Measure Field}, IsTemperedGibbs g lam 0 μ → ∀ x : Site,
      (∫⁻ φ, ENNReal.ofReal (Real.exp (φ x ^ 2)) ∂μ) ≤ B := by
  let Ω : Set (ℝ × ℝ) := {(lam, 0)}
  obtain ⟨C, hfinite, -⟩ := hm g hg Ω isCompact_singleton
  let B := ENNReal.ofReal (Real.exp (C + 1))
  refine ⟨B, ENNReal.ofReal_lt_top, fun {μ} hμ x => ?_⟩
  let : IsProbabilityMeasure μ := hμ.1.1
  let f (φ : Field) := ENNReal.ofReal (Real.exp (φ x ^ 2))
  let S (r : ℕ) : Set Field := {φ | ExteriorBoundedBy (box r) φ (goodRadius r x)}
  let F (r : ℕ) := (S r).indicator f
  have hmS (r : ℕ) : MeasurableSet (S r) := measurable_exteriorBounded _ _
  have hf : Measurable f := by unfold f; fun_prop
  have hgrow : ∀ᵐ φ ∂μ, ∀ᶠ r in atTop, φ ∈ S r := by
    filter_upwards [hμ.2] with φ hφ
    obtain ⟨Cφ, hCφ⟩ := hφ
    filter_upwards [(exterior_bound_decay_at Cφ x).eventually (gt_mem_nhds zero_lt_one)] with r hr
    have hρ : exteriorBound Cφ r ≤ goodRadius r x := by
      have hp : (0 : ℝ) < (2⁻¹ : ℝ) ^ distToExterior (box r) x := by positivity
      have hr' : exteriorBound Cφ r ^ 2 ≤ goodRadius r x ^ 2 :=
        le_of_mul_le_mul_right (hr.le.trans_eq (goodRadius_factor r x).symm) hp
      exact (sq_le_sq₀ (by unfold exteriorBound; positivity) (Real.sqrt_nonneg _)).mp hr'
    exact fun z hz => (exterior_bound_ok φ hCφ r z hz).trans hρ
  have hlim : (fun φ => liminf (fun r => F r φ) atTop) =ᵐ[μ] f := by
    filter_upwards [hgrow] with φ hφ
    rw [liminf_congr (hφ.mono fun r hr => Set.indicator_of_mem hr f), liminf_const]
  have hB : ∀ᶠ r in atTop, (∫⁻ φ, F r φ ∂μ) ≤ B := by
    filter_upwards [eventually_mem_box x] with r hr
    have hD : (SiteData.uniform lam 0 : SiteData Site).IsIn Ω :=
      ⟨fun _ => Set.mem_singleton _, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hlocal (η : Field) (hη : η ∈ S r) :
        (∫⁻ φ, f φ ∂specification g lam 0 (box r) η) ≤ B := by
      have hh := (hfinite _ hD (box r) {x} (singleton_subset_iff.mpr hr) _ η hη).2
      simpa only [dataSpecification_uniform, Finset.sum_singleton, Finset.card_singleton,
        Nat.cast_one, mul_one, goodRadius_factor] using hh
    rw [dlr_lintegral hμ.1 (box r) (hf.indicator (hmS r))]
    calc
      _ ≤ ∫⁻ _ : Field, B ∂μ := by
        apply lintegral_mono
        intro η
        change (∫⁻ φ, (S r).indicator f φ ∂specification g lam 0 (box r) η) ≤ B
        rw [specification_lintegral_indicator _ _ _ _ _ (hmS r)
          (exteriorBounded_glue (box r) (goodRadius r x) η) hf]
        by_cases hη : η ∈ S r
        · exact (Set.indicator_of_mem hη _).trans_le (hlocal η hη)
        · rw [Set.indicator_of_notMem hη]
          exact bot_le
      _ = B := by simp
  rw [← lintegral_congr_ae hlim]
  exact (lintegral_liminf_le fun r => hf.indicator (hmS r)).trans
    (liminf_le_of_frequently_le' hB.frequently)

/-- The event that a spin in the box enlarged by one layer exceeds the
positive exterior used at radius r. -/
@[expose] public def badBoundary (r : ℕ) : Set Field :=
  ⋃ x ∈ box (r + 1), {φ | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|}

/-- The boundary event is measurable. -/
public theorem measurable_badBoundary (r : ℕ) : MeasurableSet (badBoundary r) := by
  apply MeasurableSet.biUnion (box (r + 1)).countable_toSet
  exact fun x _ => measurableSet_lt measurable_const (by fun_prop)

/-- A union bound over the enlarged box suffices for the vanishing
boundary error in phi44.tex lines 2773–2778. -/
public theorem tempered_badBoundary_tendsto
    (hm : GibbsMoments.Stmt) {g : ℝ} (hg : 0 < g) {lam : ℝ} {μ : Measure Field}
    (hμ : IsTemperedGibbs g lam 0 μ) :
    Tendsto (fun r => μ.real (badBoundary r)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbound⟩ := tempered_quadratic_exponential hm hg lam
  have hone (r : ℕ) (x : Site) :
      μ {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|} ≤
        B * ENNReal.ofReal (Real.exp (-Real.sqrt r)) := by
    let f (φ : Field) := ENNReal.ofReal (Real.exp (φ x ^ 2))
    let a := ENNReal.ofReal (Real.exp (Real.sqrt r))
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hsq : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt r := by
      rw [← Real.rpow_natCast ((r : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        Real.sqrt_eq_rpow]
      norm_num
    have hs : {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|} ⊆ {φ | a ≤ f φ} := by
      intro φ hφ
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      rw [← hsq, ← sq_abs (φ x)]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hφ.le _
    have hf : Measurable f := by unfold f; fun_prop
    have hb := meas_ge_le_lintegral_div (μ := μ) hf.aemeasurable ha0 ENNReal.ofReal_ne_top
    refine (measure_mono hs).trans (hb.trans ?_)
    rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
    gcongr
    exact hbound hμ x
  have htail (r : ℕ) : μ.real (badBoundary r) ≤
      ((box (r + 1)).card : ℝ) * B.toReal * Real.exp (-Real.sqrt r) := by
    have hu := (measure_biUnion_finset_le (μ := μ) (box (r + 1))
      (fun x => {φ : Field | (r : ℝ) ^ (1 / 4 : ℝ) < |φ x|})).trans
        (Finset.sum_le_sum fun x _ => hone r x)
    change μ (badBoundary r) ≤ _ at hu
    rw [Finset.sum_const, nsmul_eq_mul] at hu
    have ht : ((box (r + 1)).card : ℝ≥0∞) * (B * ENNReal.ofReal (Real.exp (-Real.sqrt r))) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hB.ne ENNReal.ofReal_ne_top)
    have h := ENNReal.toReal_mono ht hu
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_assoc,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)] using h
  have hsqrt := Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 8 1 zero_lt_one).comp hsqrt).const_mul
    (5 ^ 4 * B.toReal)
  simp only [Function.comp_apply, neg_mul, one_mul, mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  refine (htail r).trans ?_
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hc : ((box (r + 1)).card : ℝ) ≤ (5 * (r : ℝ)) ^ 4 := by
    rw [box_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hs : (Real.sqrt r) ^ (8 : ℝ) = (r : ℝ) ^ 4 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ (5 * (r : ℝ)) ^ 4 * B.toReal * Real.exp (-Real.sqrt r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg)
        (Real.exp_nonneg _)
    _ = _ := by rw [hs, mul_pow]; ring

end Phi44.Proofs.GPPSLimit
