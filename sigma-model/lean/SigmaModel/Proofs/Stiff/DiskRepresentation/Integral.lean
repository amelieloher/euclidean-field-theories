module

public import SigmaModel.Proofs.Stiff.DiskRepresentation.Smooth
public import SigmaModel.Proofs.Stiff.WallLimit.Change

/-!
# DiskRepresentation: the two integrals in projection coordinates (P2:L2783–2796)

Both the regular factor and the disk partition function are multiples of one integral over the
disks at the sites of the grid. The multiples are the area of the sphere and the integral over
the added sites, which do not depend on the coarse field or on the frames.
-/

public section

namespace SigmaModel.DiskRepresentation

open Compact Stiff Finset MeasureTheory Set Metric
open scoped RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- The density on the disks at the sites of the grid. -/
@[expose] noncomputable def weight (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) (u : g.X → Amb d) : ℝ :=
  Real.exp (-D.b * (core D V e u + ∑ x, diskSite D.tests D.b (u x)))

/-- The common integral. -/
@[expose] noncomputable def gridIntegral (D : ConditionalData g d) (V : Config g.Y (d+1))
    (e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)) : ℝ :=
  ∫ u : g.X → Amb d,
    (univ.pi fun _ => ball (0 : Amb d) (diskRadius D.tests.σ)).indicator (weight D V e) u

/-- The integral over one added site. -/
@[expose] noncomputable def addedIntegral (t : Tests) (b : ℝ) (d : ℕ) : ℝ :=
  ∫ v : Amb d, (ball (0 : Amb d) (diskRadius t.σ)).indicator
    (fun v => Real.exp (-b * (‖v‖ ^ 2 / 2 + diskSite t b v))) v

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

private theorem sigma_facts (H : Setting D V e) :
    0 < D.tests.σ ∧ 0 ≤ 1 - 2 * D.tests.σ ^ 2 ∧ diskRadius D.tests.σ < 1 := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have h := H.σ_le
  refine ⟨hσ, by nlinarith, ?_⟩
  exact (diskRadius_le_two_mul hσ.le).trans_lt (by linarith)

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

/-- The regular factor is the common integral over the area of the spheres. -/
theorem regularFactor_eq (H : Setting D V e) :
    g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V =
      ((((volume : Measure (Amb (d+1))).toSphere univ).toReal) ^ Fintype.card g.X)⁻¹ *
        gridIntegral D V e := by
  obtain ⟨hσ, hσ2, hr1⟩ := sigma_facts H
  set Φ : Config g.X (d+1) → ℝ := fun q =>
    g.regularIntegrand D.φ D.tests D.b D.incoming.U D.centres D.Z q V with hΦ
  have hS (x : g.X) : ‖(D.centres V x : Amb (d+1))‖ = 1 := by simp
  have hchart : g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V =
      ∫ q, Φ q ∂productUnif g.X (d+1) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_
    by_contra h
    refine hq (H.near q fun x => ?_).1
    exact (near_of_integrand_ne_zero H h x).le.trans (by linarith)
  have hinner (q : Config g.X (d+1)) (h : Φ q ≠ 0) (x : g.X) :
      0 < ⟪(D.centres V x : Amb (d+1)), (q x : Amb (d+1))⟫ := by
    have h1 := near_of_integrand_ne_zero H h x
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
        (weight D V e) s := by
    have hsub : (univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ)) ⊆
        univ.pi fun _ => ball (0 : Amb d) 1 :=
      Set.pi_mono fun _ _ => ball_subset_ball hr1.le
    by_cases hs : s ∈ univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ)
    · rw [indicator_of_mem (hsub hs), indicator_of_mem hs]
      exact integrand_on_disk H fun x => by simpa using hs x (mem_univ x)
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
      simp only [hΦ, Grid.regularIntegrand]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) hxi, mul_zero]
    have hq : spins D V e s = fun y => (q y : Amb (d+1)) := rfl
    rw [hq, CompactLocalCentres.normalizedExtension_coe, h0, zero_mul]
  have h0 : ((volume : Measure (Amb (d+1))).toSphere univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨sphere_measure_ne_zero (Nat.succ_pos d), measure_ne_top _ _⟩
  rw [hchart, gridIntegral, ← integral_congr_ae (Filter.Eventually.of_forall hpt), hcv,
    inv_mul_cancel_left₀ (pow_ne_zero _ h0)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Integration over the sites of `ι`, split into the sites of the grid and the others. -/
private theorem integral_split {X : Type} [Fintype X] (emb : X ↪ ι)
    [Fintype ↑(range emb)ᶜ] (F : (X → Amb d) → ℝ) (G : Amb d → ℝ) :
    ∫ w : ι → Amb d, F (fun x => w (emb x)) * ∏ k : ↑(range emb)ᶜ, G (w k) =
      (∫ u, F u) * (∫ v, G v) ^ Fintype.card ↑(range emb)ᶜ := by
  classical
  let E : X ⊕ ↑(range emb)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (range emb))
  have h1 := volume_measurePreserving_sumPiEquivProdPi_symm
    (fun _ : X ⊕ ↑(range emb)ᶜ => Amb d)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : ι => Amb d) E
  have h := h2.comp h1
  rw [← h.integral_comp ((MeasurableEquiv.measurableEmbedding _).comp
      (MeasurableEquiv.measurableEmbedding _)),
    ← integral_fintype_prod_volume_eq_pow G, ← integral_prod_mul, ← Measure.volume_eq_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  set w : ι → Amb d := (MeasurableEquiv.piCongrLeft (fun _ : ι => Amb d) E)
    ((MeasurableEquiv.sumPiEquivProdPi fun _ : X ⊕ ↑(range emb)ᶜ => Amb d).symm p) with hw
  have hE (a : X ⊕ ↑(range emb)ᶜ) : w (E a) = Sum.elim p.1 p.2 a := by
    rw [hw, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    cases a <;> rfl
  have hl (x : X) : w (emb x) = p.1 x := hE (.inl x)
  have hr (k : ↑(range emb)ᶜ) : w k = p.2 k := hE (.inr k)
  change F (fun x => w (emb x)) * ∏ k : ↑(range emb)ᶜ, G (w k) = _
  simp only [hl, hr]

private theorem sum_split {X : Type} [Fintype X] (emb : X ↪ ι) [Fintype ↑(range emb)ᶜ]
    (f : ι → ℝ) : ∑ i, f i = (∑ x, f (emb x)) + ∑ k : ↑(range emb)ᶜ, f k := by
  classical
  let E : X ⊕ ↑(range emb)ᶜ ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (range emb))
  rw [← Equiv.sum_comp E f, Fintype.sum_sum_type]
  rfl

/-- The disk partition function is the common integral times the added sites. -/
theorem diskPartition_eq (emb : g.X ↪ ι) [Fintype ↑(range emb)ᶜ] :
    diskPartition D.tests.σ D.b (fun z =>
        diskBase D V (fun x => e x) emb z + ∑ x, diskSite D.tests D.b (euclidSite z x)) =
      gridIntegral D V e *
        addedIntegral D.tests D.b d ^ Fintype.card ↑(range emb)ᶜ := by
  classical
  unfold diskPartition gridIntegral addedIntegral
  rw [← integral_indicator (isOpen_diskDomain _).measurableSet, ← integral_split emb]
  set P := univ.pi fun _ : g.X => ball (0 : Amb d) (diskRadius D.tests.σ) with hP
  set B := ball (0 : Amb d) (diskRadius D.tests.σ) with hB
  set G : Amb d → ℝ := B.indicator
    (fun v => Real.exp (-D.b * (‖v‖ ^ 2 / 2 + diskSite D.tests D.b v))) with hG
  refine Eq.trans ?_ (ConditionalWallLimit.measurePreserving_sites.integral_comp
    ConditionalWallLimit.measurableEmbedding_sites (fun w : ι → Amb d =>
      P.indicator (weight D V e) (fun x => w (emb x)) * ∏ k : ↑(range emb)ᶜ, G (w k)))
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hmem : z ∈ diskDomain D.tests.σ ↔
      (fun x => euclidSite z (emb x)) ∈ P ∧ ∀ k : ↑(range emb)ᶜ, euclidSite z k ∈ B := by
    constructor
    · intro h
      exact ⟨fun x _ => by simpa using h (emb x), fun k => by simpa [hB] using h k⟩
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i ∈ range emb
      · obtain ⟨x, rfl⟩ := hi
        simpa using h1 x (mem_univ x)
      · simpa [hB] using h2 ⟨i, hi⟩
  dsimp only
  by_cases hz : z ∈ diskDomain D.tests.σ
  swap
  · rw [indicator_of_notMem hz]
    by_cases h1 : (fun x => euclidSite z (emb x)) ∈ P
    · obtain ⟨k, hk⟩ : ∃ k : ↑(range emb)ᶜ, euclidSite z k ∉ B := by
        by_contra h
        push Not at h
        exact hz (hmem.mpr ⟨h1, h⟩)
      have h0 : G (euclidSite z k) = 0 := indicator_of_notMem hk _
      rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
    · rw [indicator_of_notMem h1, zero_mul]
  obtain ⟨h1, h2⟩ := hmem.mp hz
  rw [indicator_of_mem hz, indicator_of_mem h1]
  have h3 (k : ↑(range emb)ᶜ) : G (euclidSite z k) =
      Real.exp (-D.b * (‖euclidSite z k‖ ^ 2 / 2 + diskSite D.tests D.b (euclidSite z k))) :=
    indicator_of_mem (h2 k) _
  simp only [h3]
  unfold weight
  rw [← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hbase : (∑ x : ι, if x ∈ range emb then (0 : ℝ) else ‖euclidSite z x‖ ^ 2 / 2) =
      ∑ k : ↑(range emb)ᶜ, ‖euclidSite z k‖ ^ 2 / 2 := by
    rw [sum_split emb, Finset.sum_eq_zero fun x _ => ite_eq_left (mem_range_self x), zero_add]
    exact Finset.sum_congr rfl fun k _ => ite_eq_right k.property
  rw [diskBase_eq, hbase, sum_split emb (fun i => diskSite D.tests D.b (euclidSite z i)),
    ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end SigmaModel.DiskRepresentation
