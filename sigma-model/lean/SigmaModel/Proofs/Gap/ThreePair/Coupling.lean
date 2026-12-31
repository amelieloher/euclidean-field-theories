module

public import SigmaModel.Defs.Del.Costs
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.Variance

/-!
# Two fields joined by a common history (for `GapThreePair`, P2:L6189–6197)

The abstract part of Step 1 of p.gap.last. Two outputs with a common history law `κ` are restored
with the same history `γ`. Each mean over the common law differs from the mean over the own
history law `P` by the bias, and `κ ≤ C • P`, so the pair of restored fields divided by `C` is
admissible in the disk cost without omissions.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.GapThreePair

open Del Compact

/-- Jensen's inequality for the square of the norm, for a bounded measurable function under a
probability measure. -/
private theorem norm_integral_sq_le {Γ : Type*} [MeasurableSpace Γ] (μ : Measure Γ)
    [IsProbabilityMeasure μ] {h : Γ → ℂ} (hm : Measurable h) {M : ℝ} (hM : ∀ γ, ‖h γ‖ ≤ M) :
    ENNReal.ofReal (‖∫ γ, h γ ∂μ‖ ^ 2) ≤ ∫⁻ γ, ENNReal.ofReal (‖h γ‖ ^ 2) ∂μ := by
  have hL : MemLp (fun γ => ‖h γ‖) 2 μ :=
    MemLp.of_bound hm.norm.aestronglyMeasurable M
      (.of_forall fun γ => by simpa only [norm_norm] using hM γ)
  have hv := variance_nonneg (fun γ => ‖h γ‖) μ
  rw [variance_eq_sub hL] at hv
  simp only [Pi.pow_apply] at hv
  have h1 : ‖∫ γ, h γ ∂μ‖ ^ 2 ≤ ∫ γ, ‖h γ‖ ^ 2 ∂μ :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm h) 2).trans (by linarith)
  refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_
  exact ofReal_integral_eq_lintegral_ofReal hL.integrable_sq (.of_forall fun _ => sq_nonneg _)

private theorem sq_three (x y z : ℂ) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le (a := x) (b := y) (c := z)) 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖y‖ - ‖z‖), sq_nonneg (‖x‖ - ‖z‖)]

variable {R n : ℕ} [NeZero R]

private theorem measurableSet_agreesOff (A : Finset (Site R R)) :
    MeasurableSet {z : Spins R n × Spins R n | agreesOff A z.1 z.2} := by
  have e : {z : Spins R n × Spins R n | agreesOff A z.1 z.2} =
      ⋂ x ∈ (Aᶜ : Finset (Site R R)), {z | z.1 x = z.2 x} := by
    ext z
    simp [agreesOff]
  rw [e]
  exact Finset.measurableSet_biInter _ fun x _ => measurableSet_eq_fun
    ((measurable_pi_apply x).comp measurable_fst) ((measurable_pi_apply x).comp measurable_snd)

variable {Γ : Type*} [MeasurableSpace Γ]

omit [NeZero R] in
/-- A marginal of the restored pair is bounded by `C` times the reconstructed law, when the
common law is bounded by `C` times the own history law. -/
private theorem marginal_le {ν lam : Measure (Spins R n)}
    {pair : Measure (Spins R n × Spins R n)} [SFinite pair]
    {κ : Kernel (Spins R n × Spins R n) Γ} [IsMarkovKernel κ]
    {T : Spins R n → Γ → Spins R n} (hT : Measurable (Function.uncurry T))
    {P : Spins R n → Measure Γ}
    (hP : ∀ G : Spins R n → ℝ≥0∞, Measurable G → Measurable fun q => ∫⁻ γ, G (T q γ) ∂P q)
    (hrec : ∀ G : Spins R n → ℝ≥0∞, Measurable G →
      ∫⁻ q, ∫⁻ γ, G (T q γ) ∂P q ∂ν = ∫⁻ q, G q ∂lam)
    {p : Spins R n × Spins R n → Spins R n} (hp : Measurable p) (hmap : pair.map p = ν)
    {c : ℝ≥0∞} (hle : ∀ᵐ w ∂pair, κ w ≤ c • P (p w)) :
    (pair ⊗ₘ κ).map (fun z => T (p z.1) z.2) ≤ c • lam := by
  have hm : Measurable fun z : (Spins R n × Spins R n) × Γ => T (p z.1) z.2 :=
    hT.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  refine Measure.le_iff.2 fun S hS => ?_
  have hG : Measurable (S.indicator (1 : Spins R n → ℝ≥0∞)) := measurable_one.indicator hS
  have hsplit := Measure.lintegral_compProd (μ := pair) (κ := κ)
    (f := fun z => S.indicator (1 : Spins R n → ℝ≥0∞) (T (p z.1) z.2)) (hG.comp hm)
  rw [Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one hS,
    ← lintegral_indicator_one hS, lintegral_map hG hm, hsplit, ← hrec _ hG, ← hmap,
    lintegral_map (hP _ hG) hp, ← lintegral_const_mul _ (show Measurable fun w =>
      ∫⁻ γ, S.indicator (1 : Spins R n → ℝ≥0∞) (T (p w) γ) ∂P (p w) from (hP _ hG).comp hp)]
  refine lintegral_mono_ae (hle.mono fun w hw => ?_)
  refine (lintegral_mono' hw le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- The estimate of Step 1 of p.gap.last, P2:L6189–6196. Here `g` is the mean of `F` over the
histories, `Rm` the removal cost, `T q γ` the field restored from `q` by the history `γ`, `lam`
the law reconstructed from `ν`, and `κ` the common history law of a pair. -/
theorem pairCost_le {ν lam : Measure (Spins R n)} (hν : IsFiniteMeasure ν)
    {μ : Finset (Site R R) → Measure (Spins R n)} (hμ : μ ∅ = lam)
    {pair : Measure (Spins R n × Spins R n)}
    (h1 : pair.map Prod.fst = ν) (h2 : pair.map Prod.snd = ν)
    {κ : Kernel (Spins R n × Spins R n) Γ} (hκ : IsMarkovKernel κ)
    {T : Spins R n → Γ → Spins R n} (hT : Measurable (Function.uncurry T))
    {P : Spins R n → Measure Γ}
    (hP : ∀ G : Spins R n → ℝ≥0∞, Measurable G → Measurable fun q => ∫⁻ γ, G (T q γ) ∂P q)
    (hrec : ∀ G : Spins R n → ℝ≥0∞, Measurable G →
      ∫⁻ q, ∫⁻ γ, G (T q γ) ∂P q ∂ν = ∫⁻ q, G q ∂lam)
    {F g : Spins R n → ℂ} (hF : Measurable F) {M : ℝ} (hFb : ∀ q, ‖F q‖ ≤ M)
    (hg : ∀ q, g q = ∫ γ, F (T q γ) ∂P q)
    {Rm : Spins R n → ℝ} (hRm : Measurable Rm) {C : ℝ} (hC : 0 < C)
    {A : Finset (Site R R)} {o : Site R R} {r : ℕ} (hA : A ⊆ neighbourhood {o} r)
    (hcommon : ∀ᵐ w ∂pair, (∀ᵐ γ ∂κ w, agreesOff A (T w.1 γ) (T w.2 γ)) ∧
      ∀ x, x = w.1 ∨ x = w.2 → κ w ≤ ENNReal.ofReal C • P x ∧
        ‖(∫ γ, F (T x γ) ∂κ w) - ∫ γ, F (T x γ) ∂P x‖ ^ 2 ≤ C * Rm x) :
    pairCost g pair ≤ ENNReal.ofReal (6 * C) *
      ((∫⁻ q, ENNReal.ofReal (Rm q) ∂ν) + diskCostAt μ F r o) := by
  have : IsFiniteMeasure pair := ⟨by
    have h := Measure.map_apply (μ := pair) measurable_fst MeasurableSet.univ
    rw [h1, Set.preimage_univ] at h
    exact h ▸ measure_lt_top ν _⟩
  have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.2 hC).ne'
  have hct : ENNReal.ofReal C ≠ ∞ := ENNReal.ofReal_ne_top
  have hm1 : Measurable fun z : (Spins R n × Spins R n) × Γ => T z.1.1 z.2 :=
    hT.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm2 : Measurable fun z : (Spins R n × Spins R n) × Γ => T z.1.2 z.2 :=
    hT.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hΦ : Measurable fun z : (Spins R n × Spins R n) × Γ => (T z.1.1 z.2, T z.1.2 z.2) :=
    hm1.prodMk hm2
  -- the pair of restored fields
  set rest := (pair ⊗ₘ κ).map (fun z => (T z.1.1 z.2, T z.1.2 z.2)) with hrest
  have hFd : Measurable fun z : Spins R n × Spins R n => ENNReal.ofReal (‖F z.1 - F z.2‖ ^ 2) :=
    (((hF.comp measurable_fst).sub (hF.comp measurable_snd)).norm.pow_const 2).ennreal_ofReal
  set H : Spins R n × Spins R n → ℝ≥0∞ := fun w =>
    ∫⁻ γ, ENNReal.ofReal (‖F (T w.1 γ) - F (T w.2 γ)‖ ^ 2) ∂κ w with hH
  have hHm : Measurable H :=
    Measurable.lintegral_kernel_prod_right' (κ := κ) (hFd.comp hΦ)
  have hcost : ∫⁻ w, H w ∂pair = pairCost F rest := by
    have h := Measure.lintegral_compProd (μ := pair) (κ := κ)
      (f := fun z => ENNReal.ofReal (‖F (T z.1.1 z.2) - F (T z.1.2 z.2)‖ ^ 2)) (hFd.comp hΦ)
    rw [pairCost, hrest, lintegral_map hFd hΦ]
    exact h.symm
  -- it is admissible in the disk cost, after division by `C`
  have hdisk : DiskPair μ r o ((ENNReal.ofReal C)⁻¹ • rest) := by
    refine ⟨Measure.ae_smul_measure ?_ _, ∅, ∅, ?_, ?_⟩
    · have hS := measurableSet_agreesOff (n := n) (neighbourhood {o} r)
      rw [hrest, ae_map_iff hΦ.aemeasurable hS]
      refine Measure.ae_compProd_of_ae_ae (hΦ hS) (hcommon.mono fun w hw => ?_)
      exact hw.1.mono fun γ hγ x hx => hγ x fun h => hx (hA h)
    · refine Measure.le_iff.2 fun S hS => ?_
      rw [Measure.map_apply measurable_fst hS, Measure.smul_apply, smul_eq_mul, hμ]
      refine (ENNReal.inv_mul_le_iff hc0 hct).2 ?_
      rw [← Measure.map_apply measurable_fst hS, hrest, Measure.map_map measurable_fst hΦ]
      exact marginal_le hT hP hrec measurable_fst h1
        (hcommon.mono fun w hw => (hw.2 w.1 (Or.inl rfl)).1) S
    · refine Measure.le_iff.2 fun S hS => ?_
      rw [Measure.map_apply measurable_snd hS, Measure.smul_apply, smul_eq_mul, hμ]
      refine (ENNReal.inv_mul_le_iff hc0 hct).2 ?_
      rw [← Measure.map_apply measurable_snd hS, hrest, Measure.map_map measurable_snd hΦ]
      exact marginal_le hT hP hrec measurable_snd h2
        (hcommon.mono fun w hw => (hw.2 w.2 (Or.inr rfl)).1) S
  have hQ : ∫⁻ w, H w ∂pair ≤ ENNReal.ofReal C * diskCostAt μ F r o := by
    have h : pairCost F ((ENNReal.ofReal C)⁻¹ • rest) ≤ diskCostAt μ F r o :=
      le_iSup₂_of_le _ hdisk le_rfl
    rw [pairCost, lintegral_smul_measure, smul_eq_mul, ENNReal.inv_mul_le_iff hc0 hct] at h
    rwa [hcost]
  -- the pointwise estimate
  set ρ : Spins R n → ℝ≥0∞ := fun q => ENNReal.ofReal (Rm q) with hρ
  have hρm : Measurable ρ := hRm.ennreal_ofReal
  have hpt : ∀ᵐ w ∂pair, ENNReal.ofReal (‖g w.1 - g w.2‖ ^ 2) ≤
      3 * ENNReal.ofReal C * (ρ w.1 + ρ w.2) + 3 * H w := by
    refine hcommon.mono fun w hw => ?_
    have hmT (x : Spins R n) : Measurable fun γ => F (T x γ) :=
      hF.comp (hT.comp measurable_prodMk_left)
    have hint (x : Spins R n) : Integrable (fun γ => F (T x γ)) (κ w) :=
      Integrable.of_bound (hmT x).aestronglyMeasurable M (.of_forall fun _ => hFb _)
    have bias (x : Spins R n) (hx : x = w.1 ∨ x = w.2) :
        ENNReal.ofReal (‖(∫ γ, F (T x γ) ∂κ w) - g x‖ ^ 2) ≤ ENNReal.ofReal C * ρ x := by
      rw [hρ, ← ENNReal.ofReal_mul hC.le, hg]
      exact ENNReal.ofReal_le_ofReal (hw.2 x hx).2
    have mid : ENNReal.ofReal (‖(∫ γ, F (T w.1 γ) ∂κ w) - ∫ γ, F (T w.2 γ) ∂κ w‖ ^ 2) ≤
        H w := by
      rw [← integral_sub (hint _) (hint _)]
      exact norm_integral_sq_le (κ w) ((hmT _).sub (hmT _)) (M := M + M)
        fun γ => (norm_sub_le _ _).trans (add_le_add (hFb _) (hFb _))
    set a := ∫ γ, F (T w.1 γ) ∂κ w
    set b := ∫ γ, F (T w.2 γ) ∂κ w
    have hs : ‖g w.1 - g w.2‖ ^ 2 ≤
        3 * (‖a - g w.1‖ ^ 2 + ‖a - b‖ ^ 2 + ‖b - g w.2‖ ^ 2) := by
      have h := sq_three (g w.1 - a) (a - b) (b - g w.2)
      rw [norm_sub_rev (g w.1) a] at h
      rwa [show g w.1 - a + (a - b) + (b - g w.2) = g w.1 - g w.2 by ring] at h
    refine (ENNReal.ofReal_le_ofReal hs).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (mul_le_mul_right (add_le_add (add_le_add (bias _ (Or.inl rfl)) mid)
      (bias _ (Or.inr rfl))) 3).trans_eq ?_
    ring
  -- integration over the pair
  have hρ1 : ∫⁻ w, ρ w.1 ∂pair = ∫⁻ q, ρ q ∂ν := by
    rw [← h1, lintegral_map hρm measurable_fst]
  have hρ2 : ∫⁻ w, ρ w.2 ∂pair = ∫⁻ q, ρ q ∂ν := by
    rw [← h2, lintegral_map hρm measurable_snd]
  have hρ1m : Measurable fun w : Spins R n × Spins R n => ρ w.1 := hρm.comp measurable_fst
  have hρs : Measurable fun w : Spins R n × Spins R n => ρ w.1 + ρ w.2 :=
    hρ1m.add (hρm.comp measurable_snd)
  have hint : pairCost g pair ≤ 3 * ENNReal.ofReal C * ((∫⁻ q, ρ q ∂ν) + ∫⁻ q, ρ q ∂ν) +
      3 * ∫⁻ w, H w ∂pair := by
    refine (lintegral_mono_ae hpt).trans_eq ?_
    rw [lintegral_add_left (hρs.const_mul _), lintegral_const_mul _ hρs,
      lintegral_const_mul _ hHm, lintegral_add_left hρ1m, hρ1, hρ2]
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_right hQ 3)).trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
  set c := ENNReal.ofReal C
  set X := ∫⁻ q, ρ q ∂ν
  set Y := diskCostAt μ F r o
  calc 3 * c * (X + X) + 3 * (c * Y) = 6 * c * X + 3 * c * Y := by ring
    _ ≤ 6 * c * X + 6 * c * Y := by gcongr; norm_num
    _ = 6 * c * (X + Y) := by ring

end SigmaModel.GapThreePair
