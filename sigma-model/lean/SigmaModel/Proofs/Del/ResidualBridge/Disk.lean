module

public import SigmaModel.Proofs.Stiff.DiskRepresentation.Integral
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import SigmaModel.Proofs.Bg.Sphere.HarmonicsZonal.ChartGeometry
public import SigmaModel.Defs.Grad.Lift

/-!
# DelResidualBridge: the residual law in projection coordinates (P2:L2783–2796, L3771)

The integral of any function of the spins against `compactResidual` is the integral of the
function of the projection coordinates at the centres against the disk law. This extends the
identity for the regular factor of `DiskRepresentation` to tests.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.DiskRepresentation
open MeasureTheory Set Metric Finset
open scoped RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- Frames of the tangent spaces at any field of unit spins. -/
theorem exists_frames {X : Type} (S : Config X (d+1)) :
    ∃ e : X → Amb d →ₗᵢ[ℝ] Amb (d+1), ∀ x a, ⟪(S x : Amb (d+1)), e x a⟫ = 0 := by
  have h (x : X) : ∃ e : Amb d →ₗᵢ[ℝ] Amb (d+1), ∀ a, ⟪(S x : Amb (d+1)), e a⟫ = 0 := by
    have hdim : Module.finrank ℝ (Bg.SpinTangent (S x)) = d := by
      have h := Bg.HarmonicsZonal.tangent_finrank (S x)
      omega
    let b := (stdOrthonormalBasis ℝ (Bg.SpinTangent (S x))).reindex (finCongr hdim)
    refine ⟨(Bg.SpinTangent (S x)).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun a => ?_⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm a).property
  choose e he using h
  exact ⟨e, he⟩

/-- A block mean of spins near the coarse spins of their blocks does not vanish. -/
private theorem mean_ne_zero {φ : ℝ → ℝ} (hφ : IsBump φ) (hg : g.Legal) (hL : 10 ≤ g.L)
    (V : Config g.Y (d+1)) (q : Config g.X (d+1))
    (h : ∀ x, ‖(q x : Amb (d+1)) - V (g.index x)‖ ≤ 1/2) (Y : g.Y) : g.mean φ q Y ≠ 0 := by
  have hsum : ∑ x, g.Q φ Y x = 1 := CompactGridFacts.Q_sum hφ hg hL Y
  have he : g.mean φ q Y - V Y = ∑ x, g.Q φ Y x • ((q x : Amb (d+1)) - V Y) := by
    simp only [Grid.mean, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]
  have hbound (x : g.X) : ‖g.Q φ Y x • ((q x : Amb (d+1)) - V Y)‖ ≤ g.Q φ Y x * (1/2) := by
    have h0 := CompactGridFacts.Q_nonneg hφ g Y x
    rw [norm_smul, Real.norm_of_nonneg h0]
    by_cases hi : g.index x = Y
    · exact mul_le_mul_of_nonneg_left (hi ▸ h x) h0
    · have hz : g.Q φ Y x = 0 := by simp [Grid.Q, Grid.raw, hi]
      rw [hz, zero_mul, zero_mul]
  have hle : ‖g.mean φ q Y - V Y‖ ≤ 1/2 := by
    rw [he]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => hbound x).trans_eq ?_)
    rw [← Finset.sum_mul, hsum, one_mul]
  intro h0
  have h1 : ‖(V Y : Amb (d+1))‖ = 1 := by simp
  rw [h0, zero_sub, norm_neg, h1] at hle
  norm_num at hle

/-- The setting of the disk representation from the geometry of the centres. -/
theorem setting_of {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (hg : g.Legal) (hL : 10 ≤ g.L) (hφ : IsBump D.φ)
    (horth : ∀ x a, ⟪(D.centres V x : Amb (d+1)), e x a⟫ = 0) (hvalid : D.tests.Valid)
    (hτ1 : D.tests.τ ≤ 1/4) (hσ : D.tests.σ ≤ D.tests.τ / 128) (hb : 0 < D.b)
    (hV : V ∈ chart (4 * D.tests.τ))
    (hnear : ∀ x, ‖(D.centres V x : Amb (d+1)) - V (g.index x)‖ ≤ 1/4)
    (hbond : ∀ (x : g.X) μ, ‖(D.centres V (x + step g.fine g.fine μ) : Amb (d+1)) -
      D.centres V x‖ ≤ D.tests.τ / 4)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hist : ∃ Ch ch vh : ℝ, 0 ≤ vh ∧ D.HistoryControl Ch ch vh) : Setting D V e := by
  have hτ : 0 < D.tests.τ := hvalid.2.2.2.2.1
  refine
    { orth := horth
      valid := hvalid
      σ_le := by linarith
      b_pos := hb
      chartV := hV
      near := fun q hq => ⟨fun b => ?_, fun Y => ?_⟩
      smoothU := hU
      history := hist }
  · have h1 := hq b.1
    have h2 := hq b.tip
    have h3 : ‖(D.centres V b.tip : Amb (d+1)) - D.centres V b.1‖ ≤ D.tests.τ / 4 :=
      hbond b.1 b.2
    rw [norm_sub_rev] at h2 h3
    have s1 := norm_sub_le_norm_sub_add_norm_sub (q b.1 : Amb (d+1))
      (D.centres V b.1 : Amb (d+1)) (q b.tip : Amb (d+1))
    have s2 := norm_sub_le_norm_sub_add_norm_sub (D.centres V b.1 : Amb (d+1))
      (D.centres V b.tip : Amb (d+1)) (q b.tip : Amb (d+1))
    change ‖(q b.1 : Amb (d+1)) - q b.tip‖ < D.tests.τ
    linarith
  · refine mean_ne_zero hφ hg hL V q (fun x => ?_) Y
    have s := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
      (D.centres V x : Amb (d+1)) (V (g.index x) : Amb (d+1))
    have h1 := hq x
    have h2 := hnear x
    linarith

/-- The potential of the disk law at one coarse field. -/
@[expose] noncomputable def diskPot (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (z : EuclidCoords g.X d) : ℝ :=
  diskBase D V (fun x => e x) (Function.Embedding.refl g.X) z +
    ∑ x, diskSite D.tests D.b (euclidSite z x)

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

private theorem sigma_facts (H : Setting D V e) :
    0 < D.tests.σ ∧ 0 ≤ 1 - 2 * D.tests.σ ^ 2 ∧ diskRadius D.tests.σ < 1 := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have h := H.σ_le
  refine ⟨hσ, by nlinarith, ?_⟩
  exact (diskRadius_le_two_mul hσ.le).trans_lt (by linarith)

theorem diskPot_eq (z : EuclidCoords g.X d) :
    diskPot D V e z = core D V e (fun x => euclidSite z x) +
      ∑ x, diskSite D.tests D.b (euclidSite z x) := by
  classical
  unfold diskPot
  rw [diskBase_eq]
  simp only [Function.Embedding.refl_apply]
  rw [Finset.sum_eq_zero (fun x _ => ite_eq_left ⟨x, rfl⟩), add_zero]

private theorem exp_diskPot (z : EuclidCoords g.X d) :
    Real.exp (-D.b * diskPot D V e z) = weight D V e (fun x => euclidSite z x) := by
  rw [diskPot_eq]
  rfl

theorem continuousOn_diskPot (H : Setting D V e) :
    ContinuousOn (diskPot D V e) (diskDomain D.tests.σ) := by
  obtain ⟨-, hσ2, -⟩ := sigma_facts H
  refine (contDiffOn_diskBase H _).continuousOn.add (continuousOn_finsetSum _ fun x _ => ?_)
  have hs : Continuous (fun z : EuclidCoords g.X d => euclidSite z x) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))
  exact (continuousOn_diskSite H.valid D.b hσ2).comp hs.continuousOn fun z hz => hz x

theorem integrableOn_diskPot (H : Setting D V e) :
    IntegrableOn (fun z => Real.exp (-D.b * diskPot D V e z)) (diskDomain D.tests.σ) := by
  obtain ⟨-, hσ2, -⟩ := sigma_facts H
  obtain ⟨K, hK⟩ := diskBase_bounds H (Function.Embedding.refl g.X)
  have hopen := isOpen_diskDomain (ι := g.X) (d := d) D.tests.σ
  have : IsFiniteMeasure (volume.restrict (diskDomain (ι := g.X) (d := d) D.tests.σ)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact volume_diskDomain_lt_top _⟩
  refine Integrable.of_bound ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (continuousOn_diskPot H))).aestronglyMeasurable hopen.measurableSet)
    (Real.exp (D.b * K)) ?_
  refine (ae_restrict_iff' hopen.measurableSet).2 (Filter.Eventually.of_forall fun z hz => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_mul, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ H.b_pos.le
  have h1 := neg_le_of_abs_le (hK z hz).1
  have h2 : 0 ≤ ∑ x, diskSite D.tests D.b (euclidSite z x) :=
    Finset.sum_nonneg fun x _ => diskSite_nonneg H.valid H.b_pos.le hσ2 (hz x)
  unfold diskPot
  linarith

theorem diskPartition_diskPot_pos (H : Setting D V e) :
    0 < diskPartition D.tests.σ D.b (diskPot D V e) := by
  obtain ⟨hσ, -, hr1⟩ := sigma_facts H
  have hopen := isOpen_diskDomain (ι := g.X) (d := d) D.tests.σ
  have hne : (diskDomain (ι := g.X) (d := d) D.tests.σ).Nonempty := by
    refine ⟨0, fun x => ?_⟩
    have h0 : euclidSite (0 : EuclidCoords g.X d) x = 0 := by
      ext a
      rfl
    rw [h0, norm_zero]
    refine diskRadius_pos hσ ?_
    linarith [H.σ_le]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) (integrableOn_diskPot H)).2 ?_
  have hs : Function.support (fun z => Real.exp (-D.b * diskPot D V e z)) = Set.univ :=
    Function.support_eq_univ fun _ => (Real.exp_pos _).ne'
  rw [hs, Set.univ_inter]
  exact hopen.measure_pos volume hne

/-- The integral over the disks, in the site coordinates. -/
private theorem setIntegral_disk (Φ : (g.X → Amb d) → ℝ) :
    ∫ z in diskDomain D.tests.σ, Real.exp (-D.b * diskPot D V e z) *
        Φ (fun x => euclidSite z x) =
      ∫ u : g.X → Amb d,
        (univ.pi fun _ => ball (0 : Amb d) (diskRadius D.tests.σ)).indicator
          (fun u => weight D V e u * Φ u) u := by
  rw [← integral_indicator (isOpen_diskDomain _).measurableSet]
  conv_rhs => rw [volume_pi]
  rw [← ConditionalWallLimit.measurePreserving_sites.integral_comp
    ConditionalWallLimit.measurableEmbedding_sites]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hmem : z ∈ diskDomain D.tests.σ ↔ (fun x => euclidSite z x) ∈
      univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ) := by
    rw [Set.mem_univ_pi]
    exact forall_congr' fun x => by rw [mem_ball_zero_iff]
  dsimp only
  by_cases hz : z ∈ diskDomain D.tests.σ
  · rw [indicator_of_mem hz, indicator_of_mem (hmem.mp hz), exp_diskPot]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hmem.mpr hz)]

theorem diskPartition_diskPot (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) :
    diskPartition D.tests.σ D.b (diskPot D V e) = gridIntegral D V e := by
  have h := setIntegral_disk (D := D) (V := V) (e := e) fun _ => 1
  simp only [mul_one] at h
  exact h

/-- The fine integrand lives on the spins close to the centres. -/
private theorem near_of_integrand_ne_zero (H : Setting D V e) {q : Config g.X (d+1)}
    (h : g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V ≠ 0) (x : g.X) :
    ‖(q x : Amb (d+1)) - D.centres V x‖ < 2 * D.tests.σ := by
  have hσ := (sigma_facts H).1
  have hξ : D.tests.ξ (residualChord q (D.centres V) x) ≠ 0 := by
    have hp := right_ne_zero_of_mul h
    exact Finset.prod_ne_zero_iff.mp hp x (Finset.mem_univ x)
  unfold Tests.ξ at hξ
  split_ifs at hξ with hr
  · refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    unfold residualChord at hr
    linarith
  · exact absurd rfl hξ

/- The pointwise identity of `DiskRepresentation/Integral.lean` (private there). -/
private theorem integrand_on_disk (H : Setting D V e) {u : g.X → Amb d}
    (hu : ∀ x, ‖u x‖ < diskRadius D.tests.σ) :
    normalizedExtension
        (fun q => g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V)
        (spins D V e u) * ∏ x, (Real.sqrt (1 - ‖u x‖ ^ 2))⁻¹ = weight D V e u := by
  obtain ⟨hσ, hσ2, hr1⟩ := sigma_facts H
  have hbox : u ∈ box g d D.tests.σ := fun x =>
    (hu x).trans_le ((diskRadius_le_two_mul hσ.le).trans (by linarith))
  obtain ⟨q, hq, hqc, -⟩ := exists_config H hbox
  have hu1 (x : g.X) : ‖u x‖ < 1 := (hu x).trans hr1
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  have hs (x : g.X) : 1 - Real.sqrt (1 - ‖u x‖ ^ 2) < 2 * D.tests.σ ^ 2 :=
    (norm_lt_diskRadius_iff hσ2 _).mp (hu x)
  have hs0 (x : g.X) : 0 ≤ 1 - Real.sqrt (1 - ‖u x‖ ^ 2) :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
  have hchord (x : g.X) : residualChord q (D.centres V) x =
      Real.sqrt (2 * (1 - Real.sqrt (1 - ‖u x‖ ^ 2))) := by
    unfold residualChord
    rw [show (q x : Amb (d+1)) = spins D V e u x from congrFun hq x]
    exact norm_spinAt_sub (e x) (hS x) (H.orth x) (hu1 x).le
  have hZ : 0 < D.Z (q, V) := by
    obtain ⟨_, _, _, _, hh⟩ := H.history
    exact hh.2.2.1 (q, V) ⟨hqc, H.chartV⟩
  have hsite : ∑ x, diskSite D.tests D.b (u x) =
      ∑ x, (D.tests.ζ * D.tests.B (D.tests.kpen * D.tests.δ) (residualChord q (D.centres V) x) +
        D.tests.wall (1 - Real.sqrt (1 - ‖u x‖ ^ 2)) / D.b) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hchord]
    rfl
  have hxi (x : g.X) : D.tests.ξ (residualChord q (D.centres V) x) =
      Real.exp (-D.tests.wall (1 - Real.sqrt (1 - ‖u x‖ ^ 2))) := by
    rw [hchord, xi_chord _ (hs0 x), ite_eq_left (hs x)]
  have harea : ∏ x, (Real.sqrt (1 - ‖u x‖ ^ 2))⁻¹ =
      Real.exp (-(∑ x, Real.log (1 - ‖u x‖ ^ 2)) / 2) := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 : 0 < 1 - ‖u x‖ ^ 2 :=
      sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hu1 x) two_ne_zero)
    rw [neg_div, ← Real.log_sqrt h1.le, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr h1)]
  have hb : D.b ≠ 0 := H.b_pos.ne'
  have hexp : -D.b * (core D V e u + ∑ x, diskSite D.tests D.b (u x)) =
      -D.b * (D.incoming.U q + g.Wzero D.φ q V + D.tests.Dres q (D.centres V)) +
        Real.log (D.Z (q, V)) +
        (∑ x, -D.tests.wall (1 - Real.sqrt (1 - ‖u x‖ ^ 2))) +
        -(∑ x, Real.log (1 - ‖u x‖ ^ 2)) / 2 := by
    rw [hsite]
    unfold core Tests.Dres
    rw [← hq, CompactLocalCentres.normalizedExtension_coe, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_neg_distrib]
    field_simp
    ring
  rw [← hq, CompactLocalCentres.normalizedExtension_coe, harea]
  unfold weight Grid.regularIntegrand
  rw [hexp, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hZ, Real.exp_sum]
  simp only [hxi]

private theorem normalizedExtension_mul (F G : Config g.X (d+1) → ℝ) (v : g.X → Amb (d+1)) :
    normalizedExtension (fun q => F q * G q) v =
      normalizedExtension F v * normalizedExtension G v := by
  unfold normalizedExtension
  split_ifs
  · rfl
  · rw [mul_zero]

/-- A test against the fine integrand is the same integral over the disks. -/
private theorem integral_test_eq (H : Setting D V e) (F : Config g.X (d+1) → ℝ) :
    ∫ q, F q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
        ∂productUnif g.X (d+1) =
      ((((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X)⁻¹ *
        ∫ z in diskDomain D.tests.σ, Real.exp (-D.b * diskPot D V e z) *
          normalizedExtension F (spins D V e (fun x => euclidSite z x)) := by
  obtain ⟨hσ, hσ2, hr1⟩ := sigma_facts H
  set f : Config g.X (d+1) → ℝ := fun q =>
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V with hf
  set Φ : Config g.X (d+1) → ℝ := fun q => F q * f q with hΦ
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  have hinner (q : Config g.X (d+1)) (h : Φ q ≠ 0) (x : g.X) :
      0 < ⟪(D.centres V x : Amb (d+1)), (q x : Amb (d+1))⟫ := by
    have h1 := near_of_integrand_ne_zero H (right_ne_zero_of_mul h) x
    have h2 := pow_lt_pow_left₀ h1 (norm_nonneg _) two_ne_zero
    have h3 : ‖(q x : Amb (d+1))‖ = 1 := by simp
    rw [norm_sub_sq_real, h3, hS, real_inner_comm] at h2
    have h4 : D.tests.σ ^ 2 ≤ (1/128) ^ 2 := pow_le_pow_left₀ hσ.le H.σ_le 2
    nlinarith
  have hcv : ∫ s : g.X → Amb d, (univ.pi fun _ : g.X => ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension Φ (spins D V e s) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) s =
      (((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X *
        ∫ q, Φ q ∂productUnif g.X (d+1) := by
    rw [volume_pi, ← ConditionalWallLimit.measurePreserving_sites.integral_comp
      ConditionalWallLimit.measurableEmbedding_sites]
    exact ConditionalWallLimit.integral_tangent_coords
      (fun x => (D.centres V x : Amb (d+1))) e hS H.orth Φ hinner
  have hpt (s : g.X → Amb d) :
      (univ.pi fun _ : g.X => ball (0 : Amb d) 1).indicator
        (fun s => normalizedExtension Φ (spins D V e s) *
          ∏ x, (Real.sqrt (1 - ‖s x‖^2))⁻¹) s =
      (univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ)).indicator
        (fun u => weight D V e u * normalizedExtension F (spins D V e u)) s := by
    have hsub : (univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ)) ⊆
        univ.pi fun _ => ball (0 : Amb d) 1 :=
      Set.pi_mono fun _ _ => ball_subset_ball hr1.le
    by_cases hs : s ∈ univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ)
    · rw [indicator_of_mem (hsub hs), indicator_of_mem hs, hΦ, normalizedExtension_mul,
        mul_assoc, integrand_on_disk H fun x => by simpa using hs x (mem_univ x), mul_comm]
    rw [indicator_of_notMem hs]
    refine indicator_apply_eq_zero.mpr fun h1 => ?_
    have hs1 (x : g.X) : ‖s x‖ < 1 := by simpa using h1 x (mem_univ x)
    obtain ⟨x, hx⟩ : ∃ x, diskRadius D.tests.σ ≤ ‖s x‖ := by
      by_contra h
      push Not at h
      exact hs fun x _ => by simpa using h x
    have hn (y : g.X) : ‖spins D V e s y‖ = 1 :=
      norm_spinAt_sq (e y) (hS y) (H.orth y) (hs1 y).le
    let q : Config g.X (d+1) := fun y => ⟨spins D V e s y, by simpa using hn y⟩
    have h0 : Φ q = 0 := by
      have hs0 : 0 ≤ 1 - Real.sqrt (1 - ‖s x‖ ^ 2) :=
        sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _)))
      have hxi : D.tests.ξ (residualChord q (D.centres V) x) = 0 := by
        have hc : residualChord q (D.centres V) x =
            Real.sqrt (2 * (1 - Real.sqrt (1 - ‖s x‖ ^ 2))) :=
          norm_spinAt_sub (e x) (hS x) (H.orth x) (hs1 x).le
        rw [hc, xi_chord _ hs0, ite_eq_right]
        exact fun h => not_lt_of_ge hx ((norm_lt_diskRadius_iff hσ2 _).mpr h)
      simp only [hΦ, hf, Grid.regularIntegrand]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) hxi, mul_zero, mul_zero]
    have hq : spins D V e s = fun y => (q y : Amb (d+1)) := rfl
    rw [hq, CompactLocalCentres.normalizedExtension_coe, h0, zero_mul]
  have h0 : ((volume : Measure (Amb (d+1))).toSphere univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨sphere_measure_ne_zero (Nat.succ_pos d), measure_ne_top _ _⟩
  rw [setIntegral_disk (fun u => normalizedExtension F (spins D V e u)),
    ← integral_congr_ae (Filter.Eventually.of_forall hpt), hcv,
    inv_mul_cancel_left₀ (pow_ne_zero _ h0)]

theorem regularFactor_pos (H : Setting D V e) :
    0 < g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V := by
  rw [regularFactor_eq H, ← diskPartition_diskPot]
  refine mul_pos (inv_pos.mpr (pow_pos (ENNReal.toReal_pos
    (sphere_measure_ne_zero (Nat.succ_pos d)) (measure_ne_top _ _)) _))
    (diskPartition_diskPot_pos H)

theorem partition_nonneg (H : Setting D V e) :
    ∀ q ∈ chart D.tests.τ, 0 ≤ D.Z (q, V) := fun q hq => by
  obtain ⟨_, _, _, _, hh⟩ := H.history
  exact (hh.2.2.1 (q, V) ⟨hq, H.chartV⟩).le

/-- Integration against the residual law is division by the regular factor. -/
theorem integral_compactResidual_eq (H : Setting D V e) (F : Config g.X (d+1) → ℝ) :
    ∫ q, F q ∂compactResidual D V =
      (∫ q in chart D.tests.τ,
        F q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
          ∂productUnif g.X (d+1)) /
        g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V := by
  set ν : Measure (Config g.X (d+1)) :=
    (productUnif g.X (d+1)).restrict (chart D.tests.τ) with hν
  set f : Config g.X (d+1) → ℝ := fun q =>
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V with hf
  set c : ℝ := g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V with hc
  have hpos : 0 < c := regularFactor_pos H
  have hfi : Integrable f ν := Integrable.of_integral_ne_zero hpos.ne'
  have hres : compactResidual D V = ν.withDensity fun q => ENNReal.ofReal (f q / c) := rfl
  have hξ : ∀ r, 0 ≤ D.tests.ξ r := fun r => by
    unfold Tests.ξ
    split
    · exact Real.exp_nonneg _
    · exact le_rfl
  have hf0 : ∀ᵐ q ∂ν, 0 ≤ f q / c := by
    filter_upwards [ae_restrict_mem (CompactLocalCentres.isOpen_chart _).measurableSet]
      with q hq
    exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (partition_nonneg H q hq))
      (Finset.prod_nonneg fun _ _ => hξ _)) hpos.le
  rw [hres, integral_withDensity_eq_integral_toReal_smul₀
    (hfi.div_const c).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [hf0] with q hq
  rw [ENNReal.toReal_ofReal hq, smul_eq_mul]
  ring

/-- **The residual law in projection coordinates** (P2:L2783–2796). -/
theorem integral_compactResidual (H : Setting D V e) (F : Config g.X (d+1) → ℝ) :
    ∫ q, F q ∂compactResidual D V =
      ∫ z, normalizedExtension F (spins D V e (fun x => euclidSite z x))
        ∂diskLaw D.tests.σ D.b (diskPot D V e) := by
  have hZ := diskPartition_diskPot_pos H
  have hopen := isOpen_diskDomain (ι := g.X) (d := d) D.tests.σ
  have hchart : ∫ q in chart D.tests.τ,
        F q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
          ∂productUnif g.X (d+1) =
      ∫ q, F q * g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V
          ∂productUnif g.X (d+1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
    by_contra h
    refine hq (H.near q fun x => ?_).1
    have hσ := (sigma_facts H).1
    exact (near_of_integrand_ne_zero H (right_ne_zero_of_mul h) x).le.trans (by linarith)
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-D.b * diskPot D V e z)))
      (volume.restrict (diskDomain D.tests.σ)) :=
    (integrableOn_diskPot H).aemeasurable.ennreal_ofReal
  rw [integral_compactResidual_eq H, hchart, integral_test_eq H, regularFactor_eq H,
    ← diskPartition_diskPot, diskLaw, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul₀ hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hZ.le), smul_eq_mul]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  have h0 : ((volume : Measure (Amb (d+1))).toSphere univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨sphere_measure_ne_zero (Nat.succ_pos d), measure_ne_top _ _⟩
  rw [mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ h0)), inv_mul_eq_div]

end SigmaModel.DelResidualBridge
