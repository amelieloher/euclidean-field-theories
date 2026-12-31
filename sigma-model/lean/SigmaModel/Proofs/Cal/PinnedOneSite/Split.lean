module

public import SigmaModel.Proofs.Cal.PinnedOneSite.DiskCov
public import SigmaModel.Proofs.Cal.PinnedOneSite.Gibbs

/-!
# The disk law of two disjoint sets of sites (P2:L4672–4691)

The coordinates of `T ∪ O` are the pairs of those of `T` and of `O`. The reference measure on the
disks, with the density of the site terms, is a product, so integrals against the disk law are
iterated integrals of Gibbs weights on the two factors.
-/

public section

namespace SigmaModel.CalPinnedOneSite

open Compact Stiff Finset MeasureTheory Set

variable {g : Grid} {d : ℕ}

/-- The density of the site terms on the disks. -/
@[expose] noncomputable def siteDensity (D : DiskData g d) (ι : Type) [Fintype ι]
    (z : EuclidCoords ι d) : ℝ :=
  (diskDomain D.tests.σ).indicator
    (fun z => Real.exp (-D.b * ∑ k, diskSite D.tests D.b (euclidSite z k))) z

/-- The reference measure of one factor. -/
@[expose] noncomputable def siteMeasure (D : DiskData g d) (ι : Type) [Fintype ι] :
    Measure (EuclidCoords ι d) :=
  volume.withDensity fun z => ENNReal.ofReal (siteDensity D ι z)

variable (D : DiskData g d) (ι : Type) [Fintype ι]

theorem sigma_pos : 0 < D.tests.σ := D.valid.2.2.2.2.2.2.2.2.2.2.1

private theorem sigma_sq : 0 ≤ 1 - 2 * D.tests.σ ^ 2 := by
  have h1 := sigma_pos D
  have h2 := D.sigma
  nlinarith

private theorem continuousOn_sites :
    ContinuousOn (fun z : EuclidCoords ι d =>
      Real.exp (-D.b * ∑ k, diskSite D.tests D.b (euclidSite z k))) (diskDomain D.tests.σ) := by
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (continuousOn_finsetSum _ fun k _ => ?_))
  exact (DiskRepresentation.continuousOn_diskSite D.valid D.b (sigma_sq D)).comp
    (continuous_siteCoord k).continuousOn fun z hz => hz k

theorem measurable_siteDensity : Measurable (siteDensity D ι) := by
  classical
  exact (continuousOn_sites D ι).measurable_piecewise (g := fun _ => (0 : ℝ))
    continuousOn_const (DiskRepresentation.isOpen_diskDomain _).measurableSet

theorem siteDensity_nonneg (z : EuclidCoords ι d) : 0 ≤ siteDensity D ι z :=
  indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

theorem siteDensity_le (z : EuclidCoords ι d) : siteDensity D ι z ≤ 1 := by
  unfold siteDensity
  by_cases hz : z ∈ diskDomain D.tests.σ
  · rw [indicator_of_mem hz, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg D.b_pos.le (sum_nonneg fun k _ =>
      DiskRepresentation.diskSite_nonneg D.valid D.b_pos.le (sigma_sq D) (hz k))
  · rw [indicator_of_notMem hz]
    exact zero_le_one

theorem integral_siteMeasure (f : EuclidCoords ι d → ℝ) :
    ∫ z, f z ∂siteMeasure D ι = ∫ z, siteDensity D ι z * f z := by
  rw [siteMeasure, integral_withDensity_eq_integral_toReal_smul
    (measurable_siteDensity D ι).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (siteDensity_nonneg D ι z), smul_eq_mul]

theorem carrier : CompactCarrier (siteMeasure D ι) (closedDisk ι d D.tests.σ) := by
  have hK := isCompact_closedDisk ι d D.tests.σ
  have hout : ∀ z ∉ closedDisk ι d D.tests.σ, siteDensity D ι z = 0 := by
    intro z hz
    exact indicator_of_notMem (fun h => hz fun k => (h k).le) _
  refine ⟨⟨?_⟩, hK, ?_⟩
  · rw [siteMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h : (∫⁻ z, ENNReal.ofReal (siteDensity D ι z)) ≤
        ∫⁻ z, (closedDisk ι d D.tests.σ).indicator 1 z := by
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ closedDisk ι d D.tests.σ
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_one.mpr (siteDensity_le D ι z)
      · rw [hout z hz, ENNReal.ofReal_zero]
        exact zero_le
    rw [lintegral_indicator_one hK.measurableSet] at h
    exact h.trans_lt hK.measure_lt_top
  · refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [siteMeasure, ae_withDensity_iff (measurable_siteDensity D ι).ennreal_ofReal]
    refine Filter.Eventually.of_forall fun z h => ?_
    by_contra hz
    exact h (by rw [hout z hz, ENNReal.ofReal_zero])

theorem siteMeasure_ne_zero : NeZero (siteMeasure D ι) := by
  refine ⟨fun h => ?_⟩
  have h1 : ∀ z ∈ diskDomain D.tests.σ, ENNReal.ofReal (siteDensity D ι z) ≠ 0 := by
    intro z hz
    rw [siteDensity, indicator_of_mem hz]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have h2 : siteMeasure D ι (diskDomain D.tests.σ) = 0 := by rw [h]; rfl
  rw [siteMeasure, withDensity_apply_eq_zero'
    (measurable_siteDensity D ι).ennreal_ofReal.aemeasurable] at h2
  have h3 : diskDomain (ι := ι) (d := d) D.tests.σ = ∅ := by
    refine (DiskRepresentation.isOpen_diskDomain _).measure_eq_zero_iff volume |>.mp ?_
    refine measure_mono_null (fun z hz => ?_) h2
    exact ⟨h1 z hz, hz⟩
  have h0 : (0 : EuclidCoords ι d) ∈ diskDomain D.tests.σ := by
    intro x
    have h0 : euclidSite (0 : EuclidCoords ι d) x = 0 := by
      ext a
      rfl
    rw [h0, norm_zero]
    exact DiskRepresentation.diskRadius_pos (sigma_pos D) (D.sigma.trans (by norm_num))
  rw [h3] at h0
  exact h0

/-- The integral against the disk law as a ratio of integrals on the disks. -/
theorem integral_diskLaw (σ b : ℝ) (W f : EuclidCoords ι d → ℝ)
    (hW : ContinuousOn W (diskDomain σ)) (hpos : 0 < diskPartition σ b W) :
    ∫ z, f z ∂diskLaw σ b W =
      (∫ z in diskDomain σ, f z * Real.exp (-b * W z)) / diskPartition σ b W := by
  have hm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-b * W z)))
      (volume.restrict (diskDomain σ)) :=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hW)).aemeasurable
      (DiskRepresentation.isOpen_diskDomain _).measurableSet).ennreal_ofReal
  rw [diskLaw, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), smul_eq_mul, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

/-- The integral on the disks of a smooth weight times the site terms. -/
theorem integral_disk_eq (σb : EuclidCoords ι d → ℝ) (f : EuclidCoords ι d → ℝ) :
    ∫ z in diskDomain D.tests.σ, f z * Real.exp (-D.b * (σb z +
        ∑ k, diskSite D.tests D.b (euclidSite z k))) =
      ∫ z, f z * Real.exp (-D.b * σb z) ∂siteMeasure D ι := by
  rw [integral_siteMeasure,
    ← integral_indicator (DiskRepresentation.isOpen_diskDomain _).measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : z ∈ diskDomain D.tests.σ
  · rw [indicator_of_mem hz, siteDensity, indicator_of_mem hz, mul_add, Real.exp_add]
    ring
  · rw [indicator_of_notMem hz, siteDensity, indicator_of_notMem hz, zero_mul]

/-! ## Two disjoint sets of sites -/

variable (T O : Finset g.X)

/-- The coordinates of `T`, read from those of `T ∪ O`. -/
@[expose] noncomputable def projT :
    EuclidCoords (T ∪ O : Finset g.X) d →L[ℝ] EuclidCoords T d :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      ((⟨a.1.val, mem_union_left _ a.1.property⟩ : (T ∪ O : Finset g.X)), a.2)

/-- The coordinates of `O`, read from those of `T ∪ O`. -/
@[expose] noncomputable def projO :
    EuclidCoords (T ∪ O : Finset g.X) d →L[ℝ] EuclidCoords O d :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      ((⟨a.1.val, mem_union_right _ a.1.property⟩ : (T ∪ O : Finset g.X)), a.2)

theorem fill_union (w : EuclidCoords (T ∪ O : Finset g.X) d) (c : EuclidCoords g.X d) :
    fill (T ∪ O) (w, c) = fill T (projT T O w, fill O (projO T O w, c)) := by
  funext a
  rw [fill_apply, fill_apply]
  by_cases hT : a.1 ∈ T
  · rw [dite_eq_left (Finset.mem_union_left _ hT), dite_eq_left hT]
    rfl
  rw [dite_eq_right hT, fill_apply]
  by_cases hO : a.1 ∈ O
  · rw [dite_eq_left (Finset.mem_union_right _ hO), dite_eq_left hO]
    rfl
  rw [dite_eq_right hO, dite_eq_right (fun h => (Finset.mem_union.mp h).elim hT hO)]

/-- The pairs of coordinates of `T` and of `O` are the coordinates of `T ∪ O`. -/
theorem exists_splitting (h : Disjoint T O) :
    ∃ e : EuclidCoords T d × EuclidCoords O d ≃ᵐ EuclidCoords (T ∪ O : Finset g.X) d,
      MeasurePreserving e volume volume ∧
        ∀ p, projT T O (e p) = p.1 ∧ projO T O (e p) = p.2 := by
  let E : (T × Fin d) ⊕ (O × Fin d) ≃ (T ∪ O : Finset g.X) × Fin d :=
    (Equiv.sumProdDistrib T O (Fin d)).symm.trans
      (Equiv.prodCongr (Equiv.Finset.union T O h) (Equiv.refl _))
  refine ⟨(MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) E),
    (volume_measurePreserving_sumPiEquivProdPi_symm fun _ => ℝ).trans
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) E), fun p => ?_⟩
  have hE : ∀ a, (MeasurableEquiv.piCongrLeft (fun _ => ℝ) E)
      ((MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm p) (E a) = Sum.elim p.1 p.2 a := by
    intro a
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    cases a <;> rfl
  exact ⟨funext fun a => hE (.inl a), funext fun a => hE (.inr a)⟩

/-- An integral on the disks of `T ∪ O` with the site terms is an iterated integral. -/
theorem integral_split (h : Disjoint T O) (Φ Ψ : EuclidCoords (T ∪ O : Finset g.X) d → ℝ)
    (e : EuclidCoords T d × EuclidCoords O d ≃ᵐ EuclidCoords (T ∪ O : Finset g.X) d)
    (he : MeasurePreserving e volume volume)
    (hp : ∀ p, projT T O (e p) = p.1 ∧ projO T O (e p) = p.2)
    (hint : Integrable (fun p => Ψ (e p) * Real.exp (-D.b * Φ (e p)))
      ((siteMeasure D T).prod (siteMeasure D O))) :
    ∫ w in diskDomain D.tests.σ, Ψ w * Real.exp (-D.b * (Φ w +
        ∑ k, diskSite D.tests D.b (euclidSite w k))) =
      ∫ y, (∫ x, Ψ (e (x, y)) * Real.exp (-D.b * Φ (e (x, y))) ∂siteMeasure D T)
        ∂siteMeasure D O := by
  have hT := (carrier D T).finite
  have hO := (carrier D O).finite
  rw [← integral_prod_symm _ hint]
  -- the product measure has the product density
  have hprod : (siteMeasure D T).prod (siteMeasure D O) =
      (volume : Measure (EuclidCoords T d × EuclidCoords O d)).withDensity
        fun p => ENNReal.ofReal (siteDensity D T p.1) * ENNReal.ofReal (siteDensity D O p.2) := by
    rw [siteMeasure, siteMeasure, prod_withDensity
      (measurable_siteDensity D T).ennreal_ofReal (measurable_siteDensity D O).ennreal_ofReal,
      ← Measure.volume_eq_prod]
  have hmeas : Measurable fun p : EuclidCoords T d × EuclidCoords O d =>
      ENNReal.ofReal (siteDensity D T p.1) * ENNReal.ofReal (siteDensity D O p.2) :=
    ((measurable_siteDensity D T).comp measurable_fst).ennreal_ofReal.mul
      ((measurable_siteDensity D O).comp measurable_snd).ennreal_ofReal
  rw [hprod, integral_withDensity_eq_integral_toReal_smul hmeas
    (Filter.Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top),
    ← integral_indicator (DiskRepresentation.isOpen_diskDomain _).measurableSet,
    ← he.integral_comp e.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (siteDensity_nonneg D T _),
    ENNReal.toReal_ofReal (siteDensity_nonneg D O _), smul_eq_mul]
  have hsite : ∀ k : (T ∪ O : Finset g.X), ∀ hk : k.val ∈ T,
      euclidSite (e p) k = euclidSite p.1 ⟨k.val, hk⟩ := by
    intro k hk
    ext a
    change e p (k, a) = p.1 (⟨k.val, hk⟩, a)
    rw [← (hp p).1]
    rfl
  have hsite' : ∀ k : (T ∪ O : Finset g.X), ∀ hk : k.val ∈ O,
      euclidSite (e p) k = euclidSite p.2 ⟨k.val, hk⟩ := by
    intro k hk
    ext a
    change e p (k, a) = p.2 (⟨k.val, hk⟩, a)
    rw [← (hp p).2]
    rfl
  have hmem : e p ∈ diskDomain D.tests.σ ↔
      p.1 ∈ diskDomain D.tests.σ ∧ p.2 ∈ diskDomain D.tests.σ := by
    constructor
    · intro hw
      constructor
      · intro k
        have := hw ⟨k.val, mem_union_left _ k.property⟩
        rwa [hsite _ k.property] at this
      · intro k
        have := hw ⟨k.val, mem_union_right _ k.property⟩
        rwa [hsite' _ k.property] at this
    · rintro ⟨h1, h2⟩ k
      rcases mem_union.mp k.property with hk | hk
      · rw [hsite k hk]
        exact h1 _
      · rw [hsite' k hk]
        exact h2 _
  have hsum : ∑ k, diskSite D.tests D.b (euclidSite (e p) k) =
      (∑ k, diskSite D.tests D.b (euclidSite p.1 k)) +
        ∑ k, diskSite D.tests D.b (euclidSite p.2 k) := by
    rw [← (Equiv.Finset.union T O h).sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [hsite ((Equiv.Finset.union T O h) (.inl k)) k.property]
      rfl
    · refine sum_congr rfl fun k _ => ?_
      rw [hsite' ((Equiv.Finset.union T O h) (.inr k)) k.property]
      rfl
  by_cases hw : e p ∈ diskDomain D.tests.σ
  · rw [indicator_of_mem hw]
    obtain ⟨h1, h2⟩ := hmem.mp hw
    rw [siteDensity, siteDensity, indicator_of_mem h1, indicator_of_mem h2, hsum, mul_add,
      mul_add, Real.exp_add, Real.exp_add]
    ring
  · rw [indicator_of_notMem hw]
    by_cases h1 : p.1 ∈ diskDomain D.tests.σ
    · have h2 : p.2 ∉ diskDomain D.tests.σ := fun h2 => hw (hmem.mpr ⟨h1, h2⟩)
      rw [siteDensity, siteDensity, indicator_of_notMem h2, mul_zero, zero_mul]
    · rw [siteDensity, indicator_of_notMem h1, zero_mul, zero_mul]

end SigmaModel.CalPinnedOneSite
