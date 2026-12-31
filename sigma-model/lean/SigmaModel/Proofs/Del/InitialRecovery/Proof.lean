module

public import SigmaModel.Statements.Del.Recovery
public import SigmaModel.Defs.Del.History
public import SigmaModel.Defs.Hist.Observation
import SigmaModel.Proofs.Del.InitialRecovery.Bias
import SigmaModel.Proofs.Del.InitialRecovery.Removal
import SigmaModel.Proofs.Del.FinalHistories.Bias
import SigmaModel.Proofs.Hist.Moments.Closed.HistoryMoments
import SigmaModel.Proofs.Hist.LocalAgreement.Retained
import SigmaModel.Proofs.Ends.Weights.Compare
import SigmaModel.Proofs.Compact.PassExtension.Geometry
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import Mathlib.Probability.Kernel.WithDensity

/-!
# l.del.initial with the reserved penalty positive (P2:L3870–3894, L3997–4001, L4530–4532)

`of_reserved` is `SigmaModel.DelInitialRecovery.Stmt` with one further hypothesis,
`∀ s ≥ t.ε, 0 < t.B t.δ s`: the reserved bond penalty is positive from the chord `ε` on.
The order of choices of the paper (P2:L984–988) provides it, `Tests.Valid` does not
(`Gap.lean`), and the exterior bound and the bias estimate rest on it through p.cpt.omit
(P2:L3888). The statement `DelInitialRecovery.Stmt` itself is not proved.
-/

public section

namespace SigmaModel.DelInitialRecovery

open MeasureTheory ProbabilityTheory SigmaModel.Compact SigmaModel.Hist SigmaModel.Grad
  SigmaModel.Del
open scoped ENNReal ContDiff

/-! ### The geometry of the square and its neighbourhood -/

section Geometry

variable {R : ℕ} [NeZero R] (o : Site R R) (radius : ℕ)

private theorem dist_ball {x : Site R R} (h : x ∈ ball o radius) :
    siteDist o x ≤ 2 * radius := by
  have h := (CompactPass.mem_ball_iff o x radius).1 h
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  unfold siteDist
  omega

private theorem dist_near {x : Site R R} (h : x ∈ Compact.neighbourhood (ball o radius) 1) :
    siteDist o x ≤ 2 * radius + 1 := by
  unfold Compact.neighbourhood at h
  obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp h).2
  rw [Bg.PathGeometry.dist_comm] at hxy
  have h1 := Bg.PathGeometry.dist_triangle o y x
  have h2 := dist_ball o radius hy
  omega

private theorem card_near :
    (Compact.neighbourhood (ball o radius) 1).card ≤ (4 * radius + 3) ^ 2 := by
  refine (Finset.card_le_card fun x hx => CompactReplacementWeights.mem_ball_of_dist
    (dist_near o radius hx)).trans ?_
  exact (CompactReplacementWeights.card_ball_le o _).trans_eq (by ring)

private theorem ball_subset_near :
    ball o radius ⊆ Compact.neighbourhood (ball o radius) 1 := by
  intro x hx
  unfold Compact.neighbourhood
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, ?_⟩
  simp [siteDist]

private theorem bonds_near (e : Bond R) (h : e.1 ∈ ball o radius ∨ e.tip ∈ ball o radius) :
    e.1 ∈ Compact.neighbourhood (ball o radius) 1 ∧
      e.tip ∈ Compact.neighbourhood (ball o radius) 1 := by
  have key (y z : Site R R) (hy : y = e.1 ∨ y = e.tip) (hz : z = e.1 ∨ z = e.tip)
      (hzA : z ∈ ball o radius) : y ∈ Compact.neighbourhood (ball o radius) 1 := by
    unfold Compact.neighbourhood
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hzA, siteDist_ends e hy hz⟩
  rcases h with h | h
  · exact ⟨key _ _ (.inl rfl) (.inl rfl) h, key _ _ (.inr rfl) (.inl rfl) h⟩
  · exact ⟨key _ _ (.inl rfl) (.inr rfl) h, key _ _ (.inr rfl) (.inr rfl) h⟩

private theorem sup_dist_le {S : Finset (Site R R)}
    (h : (S ∩ Compact.neighbourhood (ball o radius) 1).Nonempty) :
    S.sup (siteDist o) ≤ (2 * radius + 1) + setDiameter S := by
  obtain ⟨w, hw⟩ := h
  rw [Finset.mem_inter] at hw
  refine Finset.sup_le fun z hz => ?_
  have h1 := Bg.PathGeometry.dist_triangle o w z
  have h2 := dist_near o radius hw.2
  have h3 : siteDist w z ≤ setDiameter S :=
    (Finset.le_sup (f := fun y => siteDist w y) hz).trans
      (Finset.le_sup (f := fun x => S.sup fun y => siteDist x y) hw.1)
  omega

end Geometry

/-- `N B e^{-cb} ≤ 1/2` for large `b`. -/
private theorem small_of_large {N B c b : ℝ} (hc : 0 < c) (h : 2 * (N * B) / c ≤ b) :
    N * (B * Real.exp (-c * b)) ≤ 1 / 2 := by
  have h1 : 2 * (N * B) ≤ Real.exp (c * b) := by
    have h2 := (div_le_iff₀ hc).mp h
    have h3 := Real.add_one_le_exp (c * b)
    linarith
  rw [neg_mul, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-! ### The kernel -/

section Kernel

variable {R n : ℕ} [NeZero R] [LinearOrder (InitialLabel R)]
  {d : StepData (Site R R) Empty (Site R R) (InitialLabel R) n}

private theorem exists_kernel (L : Laws d) (Q : Finset (Site R R)) :
    ∃ κ : Kernel (Spins R n) d.Collection, IsMarkovKernel κ ∧
      ∀ q, κ q = d.π (avoiding d Q) (spinState q) := by
  have : IsFiniteMeasure (d.weights (avoiding d Q)).reference := L.finite
  have : IsFiniteMeasure (d.weights ∅).reference := L.finite
  have hspin : Measurable fun q : Spins R n => spinState q :=
    measurable_id.prodMk measurable_const
  have hZ : Measurable fun r => d.Z (avoiding d Q) r :=
    (L.weight Q).stronglyMeasurable.integral_prod_right'.measurable
  set f : Spins R n → d.Collection → ℝ≥0∞ := fun q γ =>
    ENNReal.ofReal (d.weight (avoiding d Q) (spinState q) γ / d.Z (avoiding d Q) (spinState q))
    with hf
  have hfm : Measurable (Function.uncurry f) :=
    (((L.weight Q).comp ((hspin.comp measurable_fst).prodMk measurable_snd)).div
      (hZ.comp (hspin.comp measurable_fst))).ennreal_ofReal
  set κ := (Kernel.const (Spins R n) (d.weights ∅).reference).withDensity f with hκ
  have happ (q : Spins R n) : κ q = d.π (avoiding d Q) (spinState q) := by
    rw [hκ, Kernel.withDensity_apply _ hfm]
    rfl
  exact ⟨κ, ⟨fun q => (happ q).symm ▸ L.probQ Q (spinState q)⟩, happ⟩

/-- The restored density is at most `μ_R`: the integrated full law is the omitted marked law. -/
private theorem lintegral_full_le (Fk : GradInitialFacts d)
    (ν : Measure (Spins R n)) (μ : Measure (Spins R n)) {c : ℝ} {m : ℕ} (hc : 0 ≤ c)
    (hb : 0 ≤ d.b) (hom : OmissionBounds d (ν.bind (gradInitialKernel d)) μ c m)
    {B : Set (Spins R n)} (hB : MeasurableSet B) :
    (∫⁻ q, d.π ∅ (spinState q) {γ | restored d q γ ∈ B} ∂ν) ≤ μ B := by
  have hu : Measurable fun z : State (Site R R) Empty n × d.Collection =>
      (Collection.undo z.2 z.1).1 := Fk.undo
  have h1 : (∫⁻ q, d.π ∅ (spinState q) {γ | restored d q γ ∈ B} ∂ν) =
      d.restoredFine (ν.bind (gradInitialKernel d)) B := by
    unfold StepData.restoredFine
    rw [Measure.map_apply hu hB, Measure.bind_apply (hu hB) Fk.kernel.aemeasurable]
    refine lintegral_congr fun q => ?_
    change _ = ((d.π ∅ (spinState q)).map (Prod.mk (spinState q))) _
    rw [Measure.map_apply measurable_prodMk_left (hu hB)]
    rfl
  rw [h1]
  refine (hom.2.1 B).trans ?_
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_))
  have := mul_nonneg (mul_nonneg hc hb) (Nat.cast_nonneg (α := ℝ) m)
  linarith

end Kernel

/-! ### The theorem -/

/-- **l.del.initial** (P2:L3870–3894, L3997–4001, L4530–4532): `DelInitialRecovery.Stmt` for
tests whose reserved bond penalty is positive from the chord `ε` on. -/
theorem of_reserved : ∀ n : ℕ, 3 ≤ n → ∀ t : Tests, t.Valid →
    (∀ s ≥ t.ε, 0 < t.B t.δ s) →
    ∀ (C : ℝ) (P : ℕ) (c₀ cPath : ℝ), 1 ≤ C → 0 < c₀ → 0 < cPath →
    ∃ u₀ c : ℝ, 0 < u₀ ∧ 0 < c ∧
    ∀ u : ℝ, 0 < u → u ≤ u₀ →
    ∀ radius : ℕ, ∃ C_P b₀ : ℝ, 0 < C_P ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := n) t →
    ∀ d : NoNoise R n (InitialLabel R), b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    ∀ o : Site R R,
    let A := ball o radius
    let E := avoiding d (neighbourhood A 1)
    let μ := torusLaw d.b R R n
    let U := initialEnergy d.b (fun q => d.Z ∅ (spinState q))
    ∃ κ : Kernel (Spins R n) d.Collection, IsMarkovKernel κ ∧
      (∀ q, Ecut t.rate q < 8*t.T →
        κ q = d.π E (spinState q) ∧ κ q ≤ 2 • d.π ∅ (spinState q) ∧
        ∀ᵐ γ ∂κ q, ∀ x ∈ A, restored d q γ x = q x) ∧
      (∀ q q', Ecut t.rate q < 8*t.T → Ecut t.rate q' < 8*t.T →
        agreesOff A q q' → κ q = κ q' ∧
        ∀ᵐ γ ∂κ q, agreesOff A (restored d q γ) (restored d q' γ)) ∧
      (∀ D : Finset (Site R R), ∀ B : Set (Spins R n), MeasurableSet B →
        (∫⁻ q, κ q {γ | restored d q γ ∈ B} ∂omittedLaw t d.b U D) ≤ 2*μ B) ∧
      ∀ D : Finset (Site R R), ∀ f : Spins R n → ℂ,
        Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
        (∫ q, ‖(∫ γ, f (restored d q γ) ∂κ q) - initialTest d f q‖^2
          ∂omittedLaw t d.b U D) ≤
          C_P * Real.exp (-c*d.b) * ∑ x, Real.exp (-u*siteDist o x) *
            ∫ q, complexSiteSq f q x ∂μ := by
  intro n hn t ht hres C P c₀ cPath hC hc₀ hcP
  obtain ⟨b₁, hb₁, hin⟩ := initial_incoming n
  obtain ⟨B, c, b₂, hB, hc, -, hmom⟩ :=
    HistoryMoments.proof n hn 1 one_pos C (P + 1) c₀ cPath 1 hC hc₀ hcP 1 le_rfl
  obtain ⟨b₃, -, hcov⟩ :=
    DelFinalHistories.covariance_bias n hn 1 one_pos C (P + 1) c₀ cPath 1 hC hc₀ hcP
  obtain ⟨Br, b₄, hBr, -, hrem⟩ :=
    omitted_site_cost n hn t ht hres C c₀ cPath hC hc₀ hcP (P + 1)
  obtain ⟨cOm, bOm, hcOm, -, hom⟩ :=
    historyInitialOmissionAssembly HistoryInitialKernel.proof HistorySiteOmission.proof
      CompactReservedBonds.proof n hn t ht hres C P c₀ cPath hC hc₀ hcP
  refine ⟨1 / 16, c, by norm_num, hc, fun u hu hu16 radius => ?_⟩
  set N : ℝ := (((4 * radius + 3) ^ 2 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  have hNB : 0 < N * B := mul_pos hNpos hB
  refine ⟨16 * Real.exp (u * (2 * radius + 1 : ℕ)) * (N * B) * Br,
    max b₁ (max b₂ (max b₃ (max b₄ (max bOm (2 * (N * B) / c))))),
    mul_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hNB) hBr,
    hb₁.trans (le_max_left _ _), ?_⟩
  intro R hR _ _ hguard d hb rp rs hstep o A E μ U
  simp only [max_le_iff] at hb
  obtain ⟨hb1, hb2, hb3, hb4, hbOm, hbsmall⟩ := hb
  have hbone : 1 ≤ d.b := hb₁.trans hb1
  have hbpos : 0 < d.b := zero_lt_one.trans_le hbone
  have hch : d.chart = Set.univ := hstep.2.2.1
  have hmem (r : State (Site R R) Empty n) : r ∈ d.chart := by rw [hch]; trivial
  have rp' := ruleProperties_mono rp (Nat.le_succ P)
  have rs' := ruleSmooth_mono rs (zero_le_one.trans hC) hbone (Nat.le_succ P)
  have hI : Incoming d C (P + 1) 1 1 := hin R d t hstep hb1 C (P + 1) hC (Nat.succ_pos P)
  have L : Laws d := laws hn hR hC hc₀ hcP rp' rs' hch
  set Q := Compact.neighbourhood A 1 with hQ
  have hAQ : A ⊆ Q := ball_subset_near o radius
  set η : ℝ := N * (B * Real.exp (-c * d.b)) with hη
  have hηle : η ≤ 1 / 2 := small_of_large hc hbsmall
  have hsum (v : ℝ) (hv : v ≤ 1) (r : State (Site R R) Empty n) :
      (∫ γ, shapeSum d (atSet d Q v) γ ∂d.π ∅ r) ≤ η := by
    refine (integral_atSet_le L Q hv r (M := B * Real.exp (-c * d.b)) fun x => ?_).trans ?_
    · exact hmom R hR (Site R R) Empty (InitialLabel R) d hb2 rp' rs' hI ∅ MeasurableSet.empty
        r (hmem r) x
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_near o radius))
        (mul_nonneg hB.le (Real.exp_pos _).le)
  have htwo (r : State (Site R R) Empty n) : d.π (avoiding d Q) r ≤ 2 • d.π ∅ r :=
    π_le_two L Q r (half_le_missing L Q zero_le_one r ((hsum 1 le_rfl r).trans hηle))
  obtain ⟨κ, hκm, hκ⟩ := exists_kernel L Q
  refine ⟨κ, hκm, fun q _ => ?_, fun q q' _ _ hqq => ?_, fun D S hS => ?_, fun D f _ hfs => ?_⟩
  · refine ⟨hκ q, (hκ q).le.trans (htwo _), ?_⟩
    rw [hκ q]
    filter_upwards [L.activeQ Q (spinState q)] with γ hγ x hx
    have h := undo_agree_on rp' hγ.2.1 (fun g hg => (hγ.2.2 g hg).1) (spinState q)
    have hx' : d.blockOf (Sum.inl x) ∈ Q := by
      change d.block x ∈ Q
      rw [hstep.1]
      exact hAQ hx
    exact (h (Sum.inl x) hx').symm
  · have hrr : d.Agree (Finset.univ \ A) (spinState q) (spinState q') := by
      rintro (x | y) hz
      · change d.block x ∈ _ at hz
        rw [hstep.1] at hz
        exact hqq x (Finset.mem_sdiff.mp hz).2
      · exact y.elim
    refine ⟨?_, .of_forall fun γ x hx => ?_⟩
    · rw [hκ q, hκ q']
      exact π_local rp' hstep hAQ (bonds_near o radius) hrr
    · refine HistoryLocalAgreement.undo_agree rp' γ hrr (Sum.inl x) ?_
      change d.block x ∈ _
      rw [hstep.1]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
  · have Fk := gradInitialFacts d HistoryNormalisation.proof hn hR hC hc₀ hcP rp' rs' hch
    refine (lintegral_mono fun q => ?_).trans
      ((lintegral_const_mul' 2 (fun q => d.π ∅ (spinState q) {γ | restored d q γ ∈ S})
        ENNReal.ofNat_ne_top).le.trans (mul_le_mul' le_rfl ?_))
    · have h := htwo (spinState q) {γ | restored d q γ ∈ S}
      rw [Measure.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] at h
      rwa [hκ q]
    · exact lintegral_full_le Fk _ _ hcOm.le hbpos.le
        (hom R hR hguard d hbOm rp rs hstep D) hS
  · obtain ⟨hint, hle⟩ := hrem R hR hguard d hb4 rp' rs' hstep f hfs u hu.le o D
    have hfc : Continuous f := gradContinuous_of_smooth hfs
    obtain ⟨M, hM⟩ := hfc.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace f)
    have hpoint (q : Spins R n) :
        ‖(∫ γ, f (restored d q γ) ∂κ q) - initialTest d f q‖ ^ 2 ≤
          16 * Real.exp (u * (2 * radius + 1 : ℕ)) * η * initialRemoval d u (some o) f q := by
      have hF : Measurable fun γ => f (restored d q γ) :=
        hfc.measurable.comp (L.undo.comp measurable_prodMk_left)
      have hFb : boundedTest fun γ => f (restored d q γ) :=
        ⟨max M 0, le_max_right _ _, fun γ => (hM _).trans (le_max_left _ _)⟩
      rw [hκ q]
      exact bias_sq_le L o hu.le (m := 2 * radius + 1)
        (fun g hg => sup_dist_le o radius hg) hηle (hsum u (by linarith) (spinState q)) hF hFb
        fun h hh hhb => hcov R hR (Site R R) Empty (InitialLabel R) d hb3 rp' rs' hI ∅
          MeasurableSet.empty (spinState q) (hmem _) _ h hF hFb hh hhb o u hu.le hu16
    have hK : 0 ≤ 16 * Real.exp (u * (2 * radius + 1 : ℕ)) * η := by
      have : 0 ≤ η := mul_nonneg hNpos.le (mul_nonneg hB.le (Real.exp_pos _).le)
      positivity
    refine (integral_mono_of_nonneg (.of_forall fun q => sq_nonneg _) (hint.const_mul _)
      (.of_forall hpoint)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hle hK).trans ?_
    set S := ∑ x, Real.exp (-u * siteDist o x) * ∫ q, complexSiteSq f q x ∂torusLaw d.b R R n
      with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ =>
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun q => gradSiteSq_nonneg f q x)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_self hBr.le hbone) hS0) hK).trans_eq ?_
    rw [hη]
    ring

/-- **l.del.initial**, P2:L3870–3894. -/
theorem proof : DelInitialRecovery.Stmt := of_reserved

end SigmaModel.DelInitialRecovery
