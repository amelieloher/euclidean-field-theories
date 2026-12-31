module

public import SigmaModel.Proofs.Euclid.ParamMoments.UniformLp
public import SigmaModel.Statements.Euclid.Response
public import SigmaModel.Statements.Euclid.Parameters
public import SigmaModel.Statements.Euclid.Gibbs
public import SigmaModel.Statements.Euclid.Flow
public import SigmaModel.Proofs.Bg.Gauss2.Homotopy.Jets
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Uniform zeroth-order moments

Compact parameter sets and synchronous contraction, P2:L2635.
For EuclidParamUniformMoments and EuclidParamMeanLimit.
-/

public section

open MeasureTheory Finset Filter
open scoped ENNReal NNReal Topology

namespace SigmaModel.ParamMoments

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {d : ℕ}

private theorem constant_mixed {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f)
    (J : List (κ ⊕ EuclidCoord ι d)) :
    ∃ g : EuclidCoords ι d → ℝ, Bg.HasPolynomialJets g ∧
      euclidMixed (fun (_ : κ → ℝ) => f) J = fun _ => g := by
  induction J with
  | nil => exact ⟨f, hf, rfl⟩
  | cons a J ih =>
    obtain ⟨g, hg, heq⟩ := ih
    cases a with
    | inl k =>
      refine ⟨fun _ => 0, Bg.Homotopy.jets_const 0, ?_⟩
      funext θ z
      simp [euclidMixed, heq, Bg.coordDeriv]
    | inr c =>
      refine ⟨Bg.coordDeriv c g, Bg.Homotopy.jets_coordDeriv hg c, ?_⟩
      funext θ z
      simp [euclidMixed, heq]

theorem constantParamTest {U : Set (κ → ℝ)} (hU : IsOpen U)
    {f : EuclidCoords ι d → ℝ} (hf : Bg.HasPolynomialJets f) :
    EuclidParamTest U (fun _ => f) := by
  refine ⟨hU, (hf.1.comp contDiff_snd).contDiffOn, fun θ hθ => ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU θ hθ
  refine ⟨r, hr, hrU, fun J => ?_⟩
  obtain ⟨g, hg, heq⟩ := constant_mixed hf J
  obtain ⟨C, k, hC, hb⟩ := hg.2 0
  exact ⟨C, k, hC, fun t _ z => by
    simpa [heq, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb z⟩

/-- The ordinary Euclidean norm, expressed on the coordinate array. -/
@[expose] def hilbertNorm (z : EuclidCoords ι d) : ℝ :=
  ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (EuclidCoord ι d))‖

omit [DecidableEq ι] in
theorem hilbertNorm_nonneg (z : EuclidCoords ι d) : 0 ≤ hilbertNorm z := norm_nonneg _

omit [DecidableEq ι] in
theorem continuous_hilbertNorm : Continuous (hilbertNorm : EuclidCoords ι d → ℝ) := by
  unfold hilbertNorm
  fun_prop

omit [DecidableEq ι] in
theorem norm_le_hilbertNorm (z : EuclidCoords ι d) : ‖z‖ ≤ hilbertNorm z :=
  (pi_norm_le_iff_of_nonneg (hilbertNorm_nonneg z)).mpr fun c =>
    PiLp.norm_apply_le (WithLp.toLp 2 z : EuclideanSpace ℝ (EuclidCoord ι d)) c

omit [DecidableEq ι] in
private theorem hilbertNorm_pow (n : ℕ) (z : EuclidCoords ι d) :
    hilbertNorm z ^ (2 * n) = (∑ c, z c ^ 2) ^ n := by
  rw [pow_mul, hilbertNorm, PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

omit [DecidableEq ι] in
private theorem quadratic_jets (n : ℕ) :
    Bg.HasPolynomialJets (fun z : EuclidCoords ι d => (∑ c, z c ^ 2) ^ n) := by
  have hs : Bg.HasPolynomialJets (fun z : EuclidCoords ι d => ∑ c, z c ^ 2) := by
    convert Bg.Homotopy.jets_sum (ι := EuclidCoord ι d)
      (univ : Finset (EuclidCoord ι d)) (fun c _ =>
        Bg.Homotopy.jets_mul (Bg.Homotopy.jets_proj c) (Bg.Homotopy.jets_proj c)) using 1
    funext z
    simp [Finset.sum_apply, pow_two]
  induction n with
  | zero => simpa using (Bg.Homotopy.jets_const (ι := EuclidCoord ι d) 1)
  | succ n ih =>
    convert Bg.Homotopy.jets_mul ih hs using 1
    funext z
    simp [pow_succ]

theorem lawNorm_memLp (hn : EuclidNormalize.Stmt) {W : EuclidCoords ι d → ℝ}
    {γ b : ℝ} (hb : 0 < b) (hW : EuclidPotential W γ) (p : ℝ≥0) :
    MemLp hilbertNorm p (euclidLaw b W) := by
  have hprob := (hn d γ b W hb hW).2.2.1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (p : ℝ) ≤ 2 * n := by
    obtain ⟨n, hn⟩ := exists_nat_ge (p : ℝ)
    exact ⟨n, by linarith⟩
  have hi := (‹EuclidNormalize.Stmt› d γ b W hb hW).2.2.2 _ (quadratic_jets n) 1
  have hm : AEStronglyMeasurable (hilbertNorm : EuclidCoords ι d → ℝ) (euclidLaw b W) :=
    continuous_hilbertNorm.aestronglyMeasurable
  by_cases hzero : p = 0
  · simp [hzero, hm]
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hzero (by exact_mod_cast (le_antisymm (by simpa using hn) p.coe_nonneg))
  let q : ℝ≥0 := (2 * n : ℕ)
  have hq : p ≤ q := by exact_mod_cast hn
  have hq0 : (q : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt ((zero_lt_iff.mpr hzero).trans_le hq))
  apply MemLp.mono_exponent (q := (q : ℝ≥0∞)) _ (by exact_mod_cast hq)
  apply (memLp_norm_rpow_iff hm hq0 ENNReal.coe_ne_top).mp
  rw [ENNReal.div_self hq0 ENNReal.coe_ne_top]
  have heq : (fun z : EuclidCoords ι d => ‖hilbertNorm z‖ ^ (q : ℝ≥0∞).toReal) =
      (fun z => (∑ c, z c ^ 2) ^ n) := by
    funext z
    rw [ENNReal.coe_toReal, Real.norm_eq_abs, abs_of_nonneg (hilbertNorm_nonneg z)]
    change hilbertNorm z ^ ((2 * n : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, hilbertNorm_pow]
  rw [heq]
  exact hi

theorem lawNorm_bound (hn : EuclidNormalize.Stmt) (he : EuclidExpectationDerivative.Stmt)
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {U K : Set (κ → ℝ)} {γ b : ℝ}
    (hb : 0 < b) (hW : EuclidFamily U W γ) (hK : IsCompact K) (hKU : K ⊆ U)
    (p : ℝ≥0) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ θ ∈ K, eLpNorm hilbertNorm p (euclidLaw b (W θ)) ≤ C := by
  obtain ⟨n, hnNat⟩ := exists_nat_ge (p : ℝ)
  let q : ℝ≥0 := (2 * (n + 1) : ℕ)
  have hq : p ≤ q := by
    dsimp [q]
    exact_mod_cast (show (p : ℝ) ≤ (2 * (n + 1) : ℕ) by push_cast; linarith)
  have hqpos : 0 < q := zero_lt_one.trans_le (hp.trans hq)
  let F : EuclidCoords ι d → ℝ := fun z => (∑ c, z c ^ 2) ^ (n + 1)
  have hF := constantParamTest (κ := κ) hW.1.1 (quadratic_jets (ι := ι) (d := d) (n+1))
  have hs := (he d γ b U W (fun _ => F) hb hW hF).1.continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hs.mono hKU)
  refine ⟨ENNReal.ofReal ((max C 0) ^ (q : ℝ)⁻¹), ENNReal.ofReal_lt_top, fun θ hθ => ?_⟩
  have hpot := hW.2.1 θ (hKU hθ)
  have := (hn d γ b (W θ) hb hpot).2.2.1
  have hm := lawNorm_memLp hn hb hpot q
  have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := euclidLaw b (W θ))
    (f := hilbertNorm) (p := (p : ℝ≥0∞)) (q := (q : ℝ≥0∞)) (by exact_mod_cast hq)
  apply hle.trans
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  change lpNorm hilbertNorm q (euclidLaw b (W θ)) ≤ _
  rw [lpNorm_nnreal_eq_integral_norm_rpow hqpos.ne' hm.aestronglyMeasurable]
  have heq : (fun z : EuclidCoords ι d => ‖hilbertNorm z‖ ^ (q : ℝ)) = F := by
    funext z
    rw [Real.norm_eq_abs, abs_of_nonneg (hilbertNorm_nonneg z)]
    change hilbertNorm z ^ ((2 * (n + 1) : ℕ) : ℝ) = _
    rw [Real.rpow_natCast, hilbertNorm_pow]
  rw [heq]
  apply Real.rpow_le_rpow (integral_nonneg (fun z => by dsimp [F]; positivity)) _
    (inv_nonneg.mpr q.coe_nonneg)
  exact (le_abs_self _).trans ((hC θ hθ).trans (le_max_left _ _))

omit [DecidableEq ι] in
theorem hilbertNorm_add_le (x y : EuclidCoords ι d) :
    hilbertNorm (x + y) ≤ hilbertNorm x + hilbertNorm y := by
  exact norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (EuclidCoord ι d)) (WithLp.toLp 2 y)

omit [DecidableEq ι] in
theorem hilbertNorm_sub_le (x y : EuclidCoords ι d) :
    hilbertNorm (x - y) ≤ hilbertNorm x + hilbertNorm y := by
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (EuclidCoord ι d)) (WithLp.toLp 2 y)

private theorem flow_measurable {N : EuclidNoise ι d} {W : EuclidCoords ι d → ℝ}
    {X : EuclidFlow N} (hX : X.IsSolution N W) (t : ℝ) :
    let _ := N.space
    Measurable (fun p : EuclidCoords ι d × N.Ω => X p.2 p.1 t) := by
  let _ := N.space
  exact hX.1.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))

theorem flowNorm_bound (hn : EuclidNormalize.Stmt) (he : EuclidExpectationDerivative.Stmt)
    (hi : EuclidFlowInvariant.Stmt) (hc : EuclidFlowContraction.Stmt)
    {W : (κ → ℝ) → EuclidCoords ι d → ℝ} {U K : Set (κ → ℝ)} {γ b : ℝ}
    {N : EuclidNoise ι d} {X : EuclidParamFlow κ N}
    (hb : 0 < b) (hN : N.IsBrownian b) (hW : EuclidFamily U W γ)
    (hX : X.IsSolution N U W) (hK : IsCompact K) (hKU : K ⊆ U)
    (base : κ → ℝ) (hbase : base ∈ U) :
    let _ := N.space
    UniformLp ((euclidLaw b (W base)).prod N.law)
      (fun (i : K × Set.Ici (0 : ℝ)) (z : EuclidCoords ι d × N.Ω) =>
        hilbertNorm (X i.1.1 z.2 z.1 i.2.1)) := by
  let _ := N.space
  let μ := euclidLaw b (W base)
  have hμ : IsProbabilityMeasure μ := (hn d γ b _ hb (hW.2.1 base hbase)).2.2.1
  have hν := hN.1
  refine ⟨fun i => (continuous_hilbertNorm.measurable.comp
    (flow_measurable (hX.2.1 i.1.1 (hKU i.1.2)) i.2.1)).aestronglyMeasurable,
    fun p hp => ?_⟩
  obtain ⟨C, hC, hCb⟩ := lawNorm_bound hn he hb hW hK hKU p hp
  have hμb := lawNorm_memLp hn hb (hW.2.1 base hbase) p
  refine ⟨eLpNorm hilbertNorm p μ + C + C,
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hμb.eLpNorm_lt_top, hC⟩, hC⟩, fun i => ?_⟩
  let θ := i.1.1
  let t := i.2.1
  have ht : 0 ≤ t := i.2.2
  have hpot := hW.2.1 θ (hKU i.1.2)
  have hsol := hX.2.1 θ (hKU i.1.2)
  let ρ := euclidLaw b (W θ)
  have hρ : IsProbabilityMeasure ρ := (hn d γ b _ hb hpot).2.2.1
  let joint := (μ.prod ρ).prod N.law
  let f : (EuclidCoords ι d × EuclidCoords ι d) × N.Ω → EuclidCoords ι d × N.Ω :=
    fun z => (z.1.1, z.2)
  let g : (EuclidCoords ι d × EuclidCoords ι d) × N.Ω → EuclidCoords ι d × N.Ω :=
    fun z => (z.1.2, z.2)
  have hf : MeasurePreserving f joint (μ.prod N.law) :=
    measurePreserving_fst.prod (MeasurePreserving.id _)
  have hg : MeasurePreserving g joint (ρ.prod N.law) :=
    measurePreserving_snd.prod (MeasurePreserving.id _)
  let Y : EuclidCoords ι d × N.Ω → EuclidCoords ι d := fun z => X θ z.2 z.1 t
  have hY : Measurable Y := flow_measurable hsol t
  have hstat : MeasurePreserving Y (ρ.prod N.law) ρ :=
    ⟨hY, hi d γ b _ N _ hb hN hpot hsol t ht⟩
  have hz : MeasurePreserving (fun z => (f z).1) joint μ :=
    measurePreserving_fst.comp hf
  have hu : MeasurePreserving (fun z => (g z).1) joint ρ :=
    measurePreserving_fst.comp hg
  have hmf := continuous_hilbertNorm.measurable.comp hY
  have hmh : Measurable (hilbertNorm : EuclidCoords ι d → ℝ) :=
    continuous_hilbertNorm.measurable
  have h1 := eLpNorm_map_measure (μ := joint) (p := (p : ℝ≥0∞))
    (g := hilbertNorm ∘ Y) (hmf.aestronglyMeasurable) hf.measurable.aemeasurable
  rw [hf.map_eq] at h1
  change eLpNorm (hilbertNorm ∘ Y) p (μ.prod N.law) ≤ _
  rw [h1]
  have h2 := eLpNorm_map_measure (μ := joint) (p := (p : ℝ≥0∞))
    (g := hilbertNorm) hmh.aestronglyMeasurable hz.measurable.aemeasurable
  rw [hz.map_eq] at h2
  have h3 := eLpNorm_map_measure (μ := joint) (p := (p : ℝ≥0∞))
    (g := hilbertNorm) hmh.aestronglyMeasurable hu.measurable.aemeasurable
  rw [hu.map_eq] at h3
  have h4 := eLpNorm_map_measure (μ := joint) (p := (p : ℝ≥0∞))
    (g := hilbertNorm) hmh.aestronglyMeasurable (hstat.comp hg).measurable.aemeasurable
  rw [(hstat.comp hg).map_eq] at h4
  have hle : ∀ z, ‖((hilbertNorm ∘ Y) ∘ f) z‖ ≤
      ‖((hilbertNorm ∘ (fun z => (f z).1)) +
        (hilbertNorm ∘ (fun z => (g z).1)) + (hilbertNorm ∘ (Y ∘ g))) z‖ := by
    intro z
    have hγ := hpot.1
    have hexp : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) ht)
    have hctr := hc d γ b _ N _ hb hN hpot hsol z.2 z.1.1 z.1.2 t ht
    change hilbertNorm (Y (f z) - Y (g z)) ≤ _ at hctr
    have hctr' := hctr.trans (mul_le_of_le_one_left (hilbertNorm_nonneg _) hexp)
    have htri := hilbertNorm_add_le (Y (f z) - Y (g z)) (Y (g z))
    rw [sub_add_cancel] at htri
    have h := htri.trans (add_le_add (hctr'.trans (hilbertNorm_sub_le _ _)) le_rfl)
    simpa only [Function.comp_apply, Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg
      (hilbertNorm_nonneg _), abs_of_nonneg (add_nonneg (add_nonneg
        (hilbertNorm_nonneg _) (hilbertNorm_nonneg _)) (hilbertNorm_nonneg _))] using h
  apply (eLpNorm_mono_ae (hmf.comp hf.measurable).aestronglyMeasurable
    (Eventually.of_forall hle)).trans
  have hp' : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  refine (eLpNorm_add_le hp').trans ?_
  rw [← h4]
  refine (add_le_add ((eLpNorm_add_le hp').trans ?_) (hCb θ i.1.2))
  rw [← h2, ← h3]
  exact add_le_add le_rfl (hCb θ i.1.2)

end

end SigmaModel.ParamMoments


