module

public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Statements.Hist.Rates
public import SigmaModel.Proofs.Hist.BirthRates.Rates
public import SigmaModel.Proofs.Hist.InverseEnergy.Proof
public import SigmaModel.Proofs.Hist.InverseExists.Proof
public import SigmaModel.Proofs.Hist.BirthScore.Proof
public import SigmaModel.Proofs.Hist.RateRows.Proof
public import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
public import SigmaModel.Proofs.Hist.Balance.Generator
public import SigmaModel.Proofs.Hist.Balance.Insertion
public import SigmaModel.Proofs.Hist.ScoreCovariance.Palm
public import SigmaModel.Proofs.Prob.Schur.CauchySchwarz

/-!
# HistoryScoreCovariance (lemma l.hist.inverse/score, P2:L2009, L2129–2134)

Write the test as `-𝒢 G` plus its mean. The insertion balance turns the covariance with the
score into the pairing of the birth score with the insertion differences of `G`
(P2:L2129–2133). Cauchy–Schwarz with reciprocal spatial weights, the birth score bound and
`𝒟_t(G) ≤ 4 𝒟_t(F)` conclude.

The inverse, its energy bound, the birth score bound, the birth rates and the balance are
`HistoryInverseExists`, `HistoryInverseEnergy`, `HistoryBirthScore`, `HistoryBirthRates` and
`HistoryInsertionBalance`.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Hist
open scoped ENNReal ComplexConjugate

namespace SigmaModel.HistoryScoreCovariance

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  (d : StepData X Y (Site R R) J n)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- For a valid collection, inserting a removed member restores it. -/
private theorem insert_erase {γ : d.Collection} (hγ : Collection.Valid d.cap γ) {j : J}
    {g : d.Word} (hj : γ j = Sum.inr g) :
    Collection.insert (Collection.erase γ j) g = γ := by
  classical
  obtain ⟨-, hjg, hmin⟩ := hγ.1 j g hj
  have h : g.1.failures.Nonempty := ⟨j, hjg⟩
  have he : g.1.failures.min' h = j :=
    le_antisymm (Finset.min'_le _ _ hjg) (Finset.le_min' _ _ _ hmin)
  simp only [Collection.insert, dite_eq_left h, he, Collection.erase, Function.update_idem]
  rw [← hj, Function.update_eq_self]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem sum_members {β : Type*} [AddCommMonoid β] (γ : d.Collection) (f : J → β)
    (hf : ∀ j u, γ j = Sum.inl u → f j = 0) : ∑ j ∈ members γ, f j = ∑ j, f j := by
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  rcases h : γ j with u | g
  · exact hf j u h
  · exact absurd (by simp [members, h]) hj

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- The deletion sum of a function of the collection before and after one insertion. -/
private theorem deleteSum_insert {β : Type*} [AddCommMonoid β] {γ : d.Collection}
    (hγ : Collection.Valid d.cap γ) (Φ : d.Collection → d.Collection → d.Word → β)
    (f : J → β) (hl : ∀ j u, γ j = Sum.inl u → f j = 0)
    (hr : ∀ j g, γ j = Sum.inr g → f j = Φ (Collection.erase γ j) γ g) :
    deleteSum d (fun z : d.Collection × d.Word => Φ z.1 (Collection.insert z.1 z.2) z.2) γ =
      ∑ j ∈ members γ, f j := by
  rw [sum_members d γ f hl, deleteSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h : γ j with u | g
  · exact (hl j u h).symm
  · simp only [Sum.elim_inr, insert_erase d hγ h, hr j g h]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [LinearOrder J] [NeZero R] in
private theorem measurable_spatialWeight (x : Site R R) (u : ℝ) :
    Measurable fun z : d.Collection × d.Word => spatialWeight d x u z.2 :=
  measurable_prod_sigma fun s => measurable_const
    (a := Real.exp (-u * (s.1.biUnion fun j => (d.rules j).patch).sup (siteDist x)))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J]
  [NeZero R] in
private theorem spatialWeight_le_one (x : Site R R) {u : ℝ} (hu : 0 ≤ u) (g : d.Word) :
    spatialWeight d x u g ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) (Nat.cast_nonneg _))

/-- The data of the insertion identity at one endpoint and one direction. -/
structure Setting (E : Set d.Word) (r : State X Y n) where
  s : d.Collection → ℝ
  G : d.Collection → ℂ
  F : d.Collection → ℂ
  bs : d.Collection → d.Word → ℝ
  t : d.Word → ℝ
  K : ℝ
  A : ℝ
  refFinite : IsFiniteMeasure (historyReference (rules := d.rules) (budget := d.budget) d.cap)
  prob : IsProbabilityMeasure (d.π E r)
  active : ∀ᵐ γ ∂d.π E r, d.active E r γ
  balanced : Balanced d E r
  rate_meas : Measurable fun z : d.Collection × d.Word => d.rate E r z.1 z.2
  rate_le : ∀ γ g, d.rate E r γ g ≤ 1
  s_meas : Measurable s
  s_sq : Integrable (fun γ => s γ ^ 2) (d.π E r)
  bs_eq : ∀ γ g, d.admits E r γ g → s (Collection.insert γ g) - s γ = bs γ g
  t_meas : Measurable fun z : d.Collection × d.Word => t z.2
  t_pos : ∀ g, 0 < t g
  t_le : ∀ g, t g ≤ 1
  G_meas : Measurable G
  G_le : ∀ γ, ‖G γ‖ ≤ K
  F_meas : Measurable F
  F_int : Integrable F (d.π E r)
  inverse : ∀ γ, d.active E r γ → -d.generator E r G γ = F γ - ∫ γ', F γ' ∂d.π E r
  A_nonneg : 0 ≤ A
  birth : ∫⁻ γ, ∫⁻ g, ENNReal.ofReal (d.rate E r γ g * bs γ g ^ 2 / t g)
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap ∂d.π E r ≤
    ENNReal.ofReal A

namespace Setting

variable {d}
variable {E : Set d.Word} {r : State X Y n} (S : Setting d E r)

/-- The product of the history law and the word reference. -/
noncomputable abbrev base (_S : Setting d E r) : Measure (d.Collection × d.Word) :=
  (d.π E r).prod (historyReference (rules := d.rules) (budget := d.budget) d.cap)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem baseFinite : IsFiniteMeasure S.base := by
  have := S.refFinite
  have := S.prob
  infer_instance

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem K_nonneg : 0 ≤ S.K := (norm_nonneg _).trans (S.G_le empty)

/-- The insertion difference of the inverse. -/
def diff (z : d.Collection × d.Word) : ℂ := S.G (Collection.insert z.1 z.2) - S.G z.1

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem diff_meas : Measurable S.diff :=
  (S.G_meas.comp (measurable_insert d)).sub (S.G_meas.comp measurable_fst)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem diff_le (z) : ‖S.diff z‖ ≤ 2 * S.K :=
  (norm_sub_le _ _).trans (by
    have h1 := S.G_le (Collection.insert z.1 z.2)
    have h2 := S.G_le z.1
    linarith)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem rate_bs (z : d.Collection × d.Word) :
    d.rate E r z.1 z.2 * S.bs z.1 z.2 =
      d.rate E r z.1 z.2 * (S.s (Collection.insert z.1 z.2) - S.s z.1) := by
  by_cases h : d.rate E r z.1 z.2 = 0
  · rw [h, zero_mul, zero_mul]
  · rw [S.bs_eq _ _ (admits_of_rate_ne_zero d h)]

/-- `√(rate / t) |birth score|`. -/
noncomputable def left (z : d.Collection × d.Word) : ℝ :=
  Real.sqrt (d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2)

/-- `√(rate t) |Δ G|`. -/
noncomputable def right (z : d.Collection × d.Word) : ℝ :=
  Real.sqrt (d.rate E r z.1 z.2 * S.t z.2) * ‖S.diff z‖

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem left_sq_meas : Measurable fun z : d.Collection × d.Word =>
    d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2 := by
  have h : (fun z : d.Collection × d.Word => d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2) =
      fun z => d.rate E r z.1 z.2 * (S.s (Collection.insert z.1 z.2) - S.s z.1) ^ 2 / S.t z.2 := by
    funext z
    by_cases h : d.rate E r z.1 z.2 = 0
    · simp [h]
    · rw [S.bs_eq _ _ (admits_of_rate_ne_zero d h)]
  rw [h]
  exact (S.rate_meas.mul (((S.s_meas.comp (measurable_insert d)).sub
    (S.s_meas.comp measurable_fst)).pow_const 2)).div S.t_meas

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem left_sq_nonneg (z : d.Collection × d.Word) :
    0 ≤ d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2 :=
  div_nonneg (mul_nonneg (rate_nonneg d E r _ _) (sq_nonneg _)) (S.t_pos _).le

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem left_sq (z : d.Collection × d.Word) :
    S.left z ^ 2 = d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2 :=
  Real.sq_sqrt (S.left_sq_nonneg z)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem left_memLp : MemLp S.left 2 S.base ∧ ∫ z, S.left z ^ 2 ∂S.base ≤ S.A := by
  have := S.refFinite
  have := S.prob
  have hm := S.left_sq_meas.aestronglyMeasurable (μ := S.base)
  have h0 : ∀ᵐ z ∂S.base, 0 ≤ d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2 :=
    .of_forall S.left_sq_nonneg
  have hl : ∫⁻ z, ENNReal.ofReal (d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2) ∂S.base ≤
      ENNReal.ofReal S.A := by
    rw [lintegral_prod _ S.left_sq_meas.ennreal_ofReal.aemeasurable]
    exact S.birth
  have hi : Integrable (fun z => d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2) S.base :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq S.left_sq_meas.sqrt.aestronglyMeasurable).mpr
    (hi.congr (.of_forall fun z => (S.left_sq z).symm)), ?_⟩
  simp_rw [S.left_sq]
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact ENNReal.toReal_le_of_le_ofReal S.A_nonneg hl

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem right_meas : Measurable S.right :=
  (S.rate_meas.mul S.t_meas).sqrt.mul S.diff_meas.norm

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem right_sq (z : d.Collection × d.Word) :
    S.right z ^ 2 = d.rate E r z.1 z.2 * (S.t z.2 * ‖S.diff z‖ ^ 2) := by
  rw [right, mul_pow, Real.sq_sqrt (mul_nonneg (rate_nonneg d E r _ _) (S.t_pos _).le)]
  ring

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem right_memLp : MemLp S.right 2 S.base := by
  have := S.baseFinite
  refine MemLp.of_bound S.right_meas.aestronglyMeasurable (2 * S.K) (.of_forall fun z => ?_)
  have h1 : Real.sqrt (d.rate E r z.1 z.2 * S.t z.2) ≤ 1 :=
    Real.sqrt_le_one.mpr ((mul_le_mul (S.rate_le _ _) (S.t_le _) (S.t_pos _).le
      zero_le_one).trans_eq (one_mul 1))
  rw [Real.norm_of_nonneg (by unfold right; positivity)]
  exact (mul_le_mul h1 (S.diff_le z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- Integrability for the insertion measure is integrability of `rate • H`. -/
theorem integrable_birth {H : d.Collection × d.Word → ℂ}
    (hH : Integrable (fun z => (d.rate E r z.1 z.2 : ℂ) * H z) S.base) :
    Integrable H (birthMeasure d E r) ∧
      ∫ z, H z ∂birthMeasure d E r = ∫ z, (d.rate E r z.1 z.2 : ℂ) * H z ∂S.base := by
  have hm : Measurable fun z : d.Collection × d.Word =>
      ENNReal.ofReal (d.rate E r z.1 z.2) := S.rate_meas.ennreal_ofReal
  have hlt : ∀ᵐ z ∂S.base, ENNReal.ofReal (d.rate E r z.1 z.2) < ∞ :=
    .of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun z => (ENNReal.ofReal (d.rate E r z.1 z.2)).toReal • H z) =
      fun z => (d.rate E r z.1 z.2 : ℂ) * H z := by
    funext z
    rw [ENNReal.toReal_ofReal (rate_nonneg d E r _ _), Complex.real_smul]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hm hlt).mpr (he ▸ hH), ?_⟩
  unfold birthMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm hlt, he]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem s_int : Integrable S.s (d.π E r) := by
  have := S.prob
  exact ((memLp_two_iff_integrable_sq S.s_meas.aestronglyMeasurable).mpr S.s_sq).integrable
    one_le_two

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- `rate · s(Γ) · ΔG`. -/
theorem old_int :
    Integrable (fun z => (d.rate E r z.1 z.2 : ℂ) * ((S.s z.1 : ℂ) * S.diff z)) S.base := by
  have := S.refFinite
  have := S.prob
  have hg : Integrable (fun z : d.Collection × d.Word => 2 * S.K * |S.s z.1|) S.base :=
    (S.s_int.abs.comp_fst _).const_mul _
  refine hg.mono' ((Complex.measurable_ofReal.comp S.rate_meas).mul
    ((Complex.measurable_ofReal.comp (S.s_meas.comp measurable_fst)).mul
      S.diff_meas)).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (rate_nonneg d E r _ _)]
  calc d.rate E r z.1 z.2 * (|S.s z.1| * ‖S.diff z‖)
      ≤ 1 * (|S.s z.1| * (2 * S.K)) :=
        mul_le_mul (S.rate_le _ _) (mul_le_mul_of_nonneg_left (S.diff_le z) (abs_nonneg _))
          (by positivity) zero_le_one
    _ = 2 * S.K * |S.s z.1| := by ring

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem norm_birth_le (z : d.Collection × d.Word) :
    ‖(d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z)‖ ≤ S.left z * S.right z := by
  have h0 := rate_nonneg d E r z.1 z.2
  have ht := S.t_pos z.2
  have he : S.left z * Real.sqrt (d.rate E r z.1 z.2 * S.t z.2) =
      d.rate E r z.1 z.2 * |S.bs z.1 z.2| := by
    rw [left, ← Real.sqrt_mul (S.left_sq_nonneg z)]
    have : d.rate E r z.1 z.2 * S.bs z.1 z.2 ^ 2 / S.t z.2 *
        (d.rate E r z.1 z.2 * S.t z.2) = (d.rate E r z.1 z.2 * |S.bs z.1 z.2|) ^ 2 := by
      rw [mul_pow, sq_abs]
      field_simp
    rw [this, Real.sqrt_sq (mul_nonneg h0 (abs_nonneg _))]
  rw [right, ← mul_assoc (S.left z), he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, mul_assoc]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem birth_int :
    Integrable (fun z => (d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z))
      S.base := by
  have hm : AEStronglyMeasurable
      (fun z => (d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z)) S.base := by
    have he : (fun z => (d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z)) =
        fun z => ((d.rate E r z.1 z.2 *
          (S.s (Collection.insert z.1 z.2) - S.s z.1) : ℝ) : ℂ) * S.diff z := by
      funext z
      rw [← S.rate_bs z, Complex.ofReal_mul, mul_assoc]
    rw [he]
    exact ((Complex.measurable_ofReal.comp (S.rate_meas.mul
      ((S.s_meas.comp (measurable_insert d)).sub (S.s_meas.comp measurable_fst)))).mul
      S.diff_meas).aestronglyMeasurable
  have h : Integrable (fun z => S.left z * S.right z) S.base :=
    S.left_memLp.1.integrable_mul S.right_memLp
  exact h.mono' hm (.of_forall S.norm_birth_le)

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- P2:L2129–2133. The covariance is the pairing of the birth score with `ΔG`. -/
theorem cov_eq :
    histCov (d.π E r) (fun γ => (S.s γ : ℂ)) S.F =
      ∫ z, (d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z) ∂S.base := by
  have := S.refFinite
  have := S.prob
  have hs : Integrable (fun γ => (S.s γ : ℂ)) (d.π E r) := S.s_int.ofReal
  set m := ∫ γ, S.F γ ∂d.π E r with hm
  set ms := ∫ γ, (S.s γ : ℂ) ∂d.π E r with hms
  have hcm : conj ms = ms := by
    rw [hms, integral_complex_ofReal, Complex.conj_ofReal]
  -- the new and old parts
  set Hn : d.Collection × d.Word → ℂ :=
    fun z => (S.s (Collection.insert z.1 z.2) : ℂ) * S.diff z with hHn
  have hsum : (fun z => (d.rate E r z.1 z.2 : ℂ) * Hn z) = fun z =>
      (d.rate E r z.1 z.2 : ℂ) * ((S.s z.1 : ℂ) * S.diff z) +
      (d.rate E r z.1 z.2 : ℂ) * ((S.bs z.1 z.2 : ℂ) * S.diff z) := by
    funext z
    have h := congrArg (fun a : ℝ => (a : ℂ)) (S.rate_bs z)
    simp only [Complex.ofReal_mul, Complex.ofReal_sub] at h
    simp only [hHn]
    linear_combination (-S.diff z) * h
  have hni : Integrable (fun z => (d.rate E r z.1 z.2 : ℂ) * Hn z) S.base := by
    rw [hsum]
    exact S.old_int.add S.birth_int
  have hHm : Measurable Hn :=
    (Complex.measurable_ofReal.comp (S.s_meas.comp (measurable_insert d))).mul S.diff_meas
  obtain ⟨hb1, hb2⟩ := S.integrable_birth hni
  obtain ⟨hp1, hp2⟩ := palm_complex d S.balanced hHm hb1
  have hqi : Integrable (fun γ => ∫ g, (d.rate E r γ g : ℂ) * ((S.s γ : ℂ) * S.diff (γ, g))
      ∂historyReference (rules := d.rules) (budget := d.budget) d.cap) (d.π E r) :=
    S.old_int.integral_prod_left
  have hpt : ∀ᵐ γ ∂d.π E r, (S.s γ : ℂ) * (S.F γ - m) =
      deleteSum d Hn γ - ∫ g, (d.rate E r γ g : ℂ) * ((S.s γ : ℂ) * S.diff (γ, g))
        ∂historyReference (rules := d.rules) (budget := d.budget) d.cap := by
    filter_upwards [S.active] with γ hγ
    have hdel : deleteSum d Hn γ =
        ∑ j ∈ members γ, (S.s γ : ℂ) * (S.G γ - S.G (Collection.erase γ j)) := by
      refine deleteSum_insert d hγ.2.1
        (fun η η' _ => (S.s η' : ℂ) * (S.G η' - S.G η)) _ (fun j u h => ?_) fun j g _ => rfl
      have : Collection.erase γ j = γ := by
        unfold Collection.erase
        rw [show (Sum.inl () : Unit ⊕ d.Word) = γ j by rw [h], Function.update_eq_self]
      rw [this, sub_self, mul_zero]
    have hint : (∫ g, (d.rate E r γ g : ℂ) * ((S.s γ : ℂ) * S.diff (γ, g))
          ∂historyReference (rules := d.rules) (budget := d.budget) d.cap) =
        (S.s γ : ℂ) * ∫ g, (d.rate E r γ g : ℂ) * d.delta E r S.G γ g
          ∂historyReference (rules := d.rules) (budget := d.budget) d.cap := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g => ?_)
      simp only [rate_mul_delta, diff]
      ring
    rw [← S.inverse γ hγ, hdel, hint, ← Finset.mul_sum]
    unfold StepData.generator
    rw [ite_eq_left hγ, neg_add, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
    ring
  have hF : Integrable (fun γ => S.F γ - m) (d.π E r) := S.F_int.sub (integrable_const _)
  have hsF : Integrable (fun γ => (S.s γ : ℂ) * (S.F γ - m)) (d.π E r) :=
    (hp1.sub hqi).congr (hpt.mono fun _ h => h.symm)
  have hF0 : ∫ γ, (S.F γ - m) ∂d.π E r = 0 := by
    rw [integral_sub S.F_int (integrable_const _), integral_const, probReal_univ, one_smul,
      ← hm, sub_self]
  have h1 : histCov (d.π E r) (fun γ => (S.s γ : ℂ)) S.F =
      ∫ γ, (S.s γ : ℂ) * (S.F γ - m) ∂d.π E r := by
    unfold histCov
    rw [← hm, ← hms]
    have he : (fun γ => conj ((S.s γ : ℂ) - ms) * (S.F γ - m)) =
        fun γ => (S.s γ : ℂ) * (S.F γ - m) - ms * (S.F γ - m) := by
      funext γ
      rw [map_sub, Complex.conj_ofReal, hcm, sub_mul]
    rw [he, integral_sub hsF (hF.const_mul _), integral_const_mul, hF0, mul_zero, sub_zero]
  rw [h1, integral_congr_ae hpt, integral_sub hp1 hqi, hp2, hb2,
    ← integral_prod _ S.old_int, hsum, integral_add S.old_int S.birth_int, add_sub_cancel_left]

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
/-- P2:L2134 with step 3: the weighted energy of the inverse in insertion form. -/
theorem right_energy :
    ∫ z, S.right z ^ 2 ∂S.base = d.form E r S.t S.G := by
  have := S.refFinite
  have := S.prob
  set H : d.Collection × d.Word → ℂ := fun z => ((S.t z.2 * ‖S.diff z‖ ^ 2 : ℝ) : ℂ) with hH
  have hHm : Measurable H :=
    Complex.measurable_ofReal.comp (S.t_meas.mul (S.diff_meas.norm.pow_const 2))
  have he : (fun z => (d.rate E r z.1 z.2 : ℂ) * H z) = fun z => ((S.right z ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [S.right_sq, hH, Complex.ofReal_mul]
  have hi : Integrable (fun z => (d.rate E r z.1 z.2 : ℂ) * H z) S.base := by
    rw [he]
    exact S.right_memLp.integrable_sq.ofReal
  obtain ⟨hb1, hb2⟩ := S.integrable_birth hi
  obtain ⟨-, hp2⟩ := palm_complex d S.balanced hHm hb1
  have hform : ∫ γ, deleteSum d H γ ∂d.π E r = (d.form E r S.t S.G : ℂ) := by
    unfold StepData.form
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [S.active] with γ hγ
    have h := deleteSum_insert d hγ.2.1
      (fun η η' g => ((S.t g * ‖S.G η' - S.G η‖ ^ 2 : ℝ) : ℂ))
      (fun j => ((match γ j with
        | Sum.inl _ => 0
        | Sum.inr g => S.t g * ‖S.G γ - S.G (Collection.erase γ j)‖ ^ 2 : ℝ) : ℂ))
      (fun j u h => by simp [h]) (fun j g h => by simp [h])
    rw [Complex.ofReal_sum]
    exact h
  rw [hform, hb2, he, integral_complex_ofReal] at hp2
  exact (Complex.ofReal_injective hp2).symm

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem norm_cov_sq_le :
    ‖histCov (d.π E r) (fun γ => (S.s γ : ℂ)) S.F‖ ^ 2 ≤ S.A * d.form E r S.t S.G := by
  have h1 : ‖histCov (d.π E r) (fun γ => (S.s γ : ℂ)) S.F‖ ≤
      ∫ z, S.left z * S.right z ∂S.base := by
    rw [S.cov_eq]
    exact norm_integral_le_of_norm_le (S.left_memLp.1.integrable_mul S.right_memLp)
      (.of_forall S.norm_birth_le)
  have h2 := (le_abs_self _).trans
    (ProbSchur.abs_integral_mul_le_sqrt S.left_memLp.1 S.right_memLp)
  have hl : 0 ≤ ∫ z, S.left z ^ 2 ∂S.base := integral_nonneg fun _ => sq_nonneg _
  have hr : 0 ≤ ∫ z, S.right z ^ 2 ∂S.base := integral_nonneg fun _ => sq_nonneg _
  calc ‖histCov (d.π E r) (fun γ => (S.s γ : ℂ)) S.F‖ ^ 2
      ≤ (Real.sqrt (∫ z, S.left z ^ 2 ∂S.base) *
          Real.sqrt (∫ z, S.right z ^ 2 ∂S.base)) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    _ = (∫ z, S.left z ^ 2 ∂S.base) * ∫ z, S.right z ^ 2 ∂S.base := by
        rw [mul_pow, Real.sq_sqrt hl, Real.sq_sqrt hr]
    _ ≤ S.A * d.form E r S.t S.G := by
        rw [S.right_energy] at hr ⊢
        exact mul_le_mul_of_nonneg_right S.left_memLp.2 hr

end Setting

end SigmaModel.HistoryScoreCovariance

namespace SigmaModel

open HistoryScoreCovariance

/-- l.hist.inverse/score, P2:L2009, L2129–2134. -/
theorem HistoryScoreCovariance.proof : HistoryScoreCovariance.Stmt := by
  have hExist : HistoryInverseExists.Stmt :=
    HistoryInverseExists.proof_of HistoryNormalisation.proof HistoryBirthRates.proof
      (HistoryRateRows.proof_of HistoryBirthRates.proof HistoryWordSum.proof)
      HistoryGeneratorBalance.proof
  have hEnergy := HistoryInverseEnergy.proof
  have hBirth := HistoryBirthScore.proof
  have hRates := HistoryBirthRates.proof
  have hBalance := HistoryInsertionBalance.proof
  intro n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₁, hb₁, h1⟩ := hExist n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨b₂, -, h2⟩ := hEnergy n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B, c, b₃, hB, hc, -, h3⟩ := hBirth n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  obtain ⟨B', c', b₄, -, hc', -, h4⟩ := hRates n hn α hα C P c₀ cPath sStar hC hc₀ hcP
  refine ⟨4 * B, c, max (max b₁ b₂) (max b₃ b₄), by positivity, hc,
    hb₁.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hp hs hinc E hE r hr z v hv u hu hu' F hFm hFb
  simp only [max_le_iff] at hb
  obtain ⟨⟨hd₁, hd₂⟩, hd₃, hd₄⟩ := hb
  have hform : ∀ G : d.Collection → ℂ,
      0 ≤ d.form E r (spatialWeight d (d.blockOf z) u) G := by
    intro G
    refine integral_nonneg fun γ => Finset.sum_nonneg fun j _ => ?_
    cases γ j
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rcases law_cases d E r with h0 | ⟨hprob, hact⟩
  · have : histCov (d.π E r) (fun γ => (d.score E r z v γ : ℂ)) F = 0 := by
      simp [histCov, h0]
    rw [this, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (hform F)
  obtain ⟨G, hG, -⟩ := (h1 R hR X Y J d hd₁ hp hs hinc E hE).1 r hr F hFm hFb
  have henergy := (h2 R hR X Y J d hd₂ hp hs hinc E hE r hr F G hFm hFb hG).1
    (d.blockOf z) u hu hu'
  obtain ⟨hGm, ⟨K, -, hGb⟩, -, hGinv, -⟩ := hG
  obtain ⟨hsm, hsi, hsd, hsl⟩ := h3 R hR X Y J d hd₃ hp hs hinc E hE r hr z v hv u hu hu'
  obtain ⟨hrate, hrm, -⟩ := h4 R hR X Y J d hd₄ hp hs hinc E hE r hr
  obtain ⟨M, -, hFM⟩ := hFb
  have hb1 : 1 ≤ d.b := hp.positive.2.1
  let S : Setting d E r :=
    { s := d.score E r z v
      G := G
      F := F
      bs := d.birthScore E r z v
      t := spatialWeight d (d.blockOf z) u
      K := K
      A := B * Real.exp (-c * d.b)
      refFinite := isFiniteMeasure_historyReference d hp.normalized
      prob := hprob
      active := hact
      balanced := balanced d hBalance hn hC hc₀ hcP hR hp hs hE hr hrm
      rate_meas := hrm
      rate_le := fun γ g => by
        refine (hrate γ g).2.trans (Real.exp_le_one_iff.mpr ?_)
        have : 0 ≤ 2 * c' * d.b := by have := hc'.le; positivity
        nlinarith [Nat.cast_nonneg (α := ℝ) g.1.count]
      s_meas := hsm
      s_sq := hsi
      bs_eq := hsd
      t_meas := measurable_spatialWeight d _ _
      t_pos := fun _ => Real.exp_pos _
      t_le := spatialWeight_le_one d _ hu
      G_meas := hGm
      G_le := hGb
      F_meas := hFm
      F_int := .of_bound hFm.aestronglyMeasurable M (.of_forall hFM)
      inverse := hGinv
      A_nonneg := by positivity
      birth := hsl }
  refine S.norm_cov_sq_le.trans ?_
  calc B * Real.exp (-c * d.b) * d.form E r (spatialWeight d (d.blockOf z) u) G
      ≤ B * Real.exp (-c * d.b) *
          (4 * d.form E r (spatialWeight d (d.blockOf z) u) F) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = 4 * B * Real.exp (-c * d.b) * d.form E r (spatialWeight d (d.blockOf z) u) F := by
        ring

end SigmaModel
