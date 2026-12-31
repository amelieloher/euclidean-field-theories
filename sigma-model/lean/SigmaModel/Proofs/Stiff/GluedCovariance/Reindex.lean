module

public import SigmaModel.Defs.Stiff.Disk
public import SigmaModel.Proofs.Stiff.GluedCovariance.Potential
public import SigmaModel.Proofs.Stiff.DiskCovariance.Cutoff
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# GluedCovariance: relabelling the sites of a disk law (P2:L2784–2798)

A bijection of the site labels preserves Lebesgue measure and the product of disks. Hence a
covariance bound of the disk law can be moved along it.
-/

public section

namespace SigmaModel.GluedCovariance

open MeasureTheory Set Filter Finset SigmaModel.Compact SigmaModel.Stiff
open scoped Topology ENNReal NNReal

variable {ι κ : Type} {d : ℕ}

/-- The coordinates in the new labels. -/
@[expose] def reindexL (e : κ ≃ ι) : EuclidCoords ι d ≃L[ℝ] EuclidCoords κ d :=
  ContinuousLinearEquiv.mk
    (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.prodCongr e (Equiv.refl (Fin d))))
    (continuous_pi fun c => continuous_apply (e c.1, c.2))
    (continuous_pi fun c => by
      change Continuous fun w : EuclidCoords κ d => w (e.symm c.1, c.2)
      exact continuous_apply _)

theorem reindexL_apply (e : κ ≃ ι) (z : EuclidCoords ι d) (c : κ × Fin d) :
    reindexL e z c = z (e c.1, c.2) := rfl

theorem reindexL_symm_apply (e : κ ≃ ι) (w : EuclidCoords κ d) (c : ι × Fin d) :
    (reindexL e).symm w c = w (e.symm c.1, c.2) := rfl

theorem euclidSite_reindexL (e : κ ≃ ι) (z : EuclidCoords ι d) (k : κ) :
    euclidSite (reindexL e z) k = euclidSite z (e k) := rfl

theorem reindexL_mem_disk (e : κ ≃ ι) (σ : ℝ) (z : EuclidCoords ι d) :
    reindexL e z ∈ diskDomain σ ↔ z ∈ diskDomain σ := by
  constructor
  · intro h x
    have := h (e.symm x)
    rwa [euclidSite_reindexL, e.apply_symm_apply] at this
  · exact fun h k => h (e k)

theorem isOpen_diskDomain [Finite ι] (σ : ℝ) : IsOpen (diskDomain σ : Set (EuclidCoords ι d)) := by
  have := Fintype.ofFinite ι
  exact DiskCovariance.isOpen_productBall (diskRadius σ)

/-- A potential with block bounds in new labels. -/
theorem BlockPotential.relabel [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : EuclidCoords ι d → ℝ} {γ : ℝ} {B : ι → ι → ℝ} (h : BlockPotential W γ B)
    (e : κ ≃ ι) :
    BlockPotential (fun w : EuclidCoords κ d => W (reindexL e.symm w)) γ
      (fun x y => B (e x) (e y)) := by
  set R := reindexL (d := d) e.symm with hR
  have hW2 : ContDiff ℝ 2 W := h.temperate.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have h2 : ∀ z u v : EuclidCoords κ d,
      fderiv ℝ (fderiv ℝ fun w => W (R w)) z u v =
        fderiv ℝ (fderiv ℝ W) (R z) (R u) (R v) := by
    intro z u v
    exact fderiv2_comp_clm hW2 R.toContinuousLinearMap z u v
  have hins : ∀ (k : κ) (q : Amb d), R (siteIns k q) = siteIns (e k) q := by
    intro k q
    funext c
    rw [hR, reindexL_apply, siteIns_apply, siteIns_apply]
    exact ite_cond_congr (propext e.symm_apply_eq)
  refine ⟨h.temperate.comp R.toContinuousLinearMap.hasTemperateGrowth,
    fun x y => h.nonneg _ _, fun x y => h.symm _ _, fun z v => ?_, fun z x y v w => ?_⟩
  · have h4 : ∑ c, v c ^ 2 = ∑ c, R v c ^ 2 :=
      Fintype.sum_equiv (Equiv.prodCongr e (Equiv.refl _)) _ _ fun c => by
        rw [hR, reindexL_apply]
        simp
    rw [h2, h4]
    exact h.convex _ _
  · rw [h2, hins, hins]
    exact h.block _ _ _ _ _

/-- The disk base of an embedded grid in new labels. -/
theorem diskBase_reindex [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    {g : Grid} (D : ConditionalData g d) (V : Config g.Y (d+1)) (E : Frame d g.X) (j : g.X ↪ κ)
    (z : EuclidCoords ι d) :
    diskBase D V E j (reindexL e z) = diskBase D V E (j.trans e.toEmbedding) z := by
  classical
  unfold diskBase
  refine congrArg₂ (· + ·) rfl ?_
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have h : x ∈ Set.range j ↔ e x ∈ Set.range (j.trans e.toEmbedding) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, e.injective ha⟩
  exact if_congr h rfl rfl

/-- The disk base of an embedded grid is the extension of the disk base of the grid itself. -/
theorem diskBase_eq_extend [Fintype ι] [DecidableEq ι] {g : Grid} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (j : g.X ↪ ι) (z : EuclidCoords ι d) :
    diskBase D V E j z =
      extendPot j (diskBase D V E (Function.Embedding.refl g.X)) z := by
  classical
  unfold diskBase extendPot
  refine congrArg₂ (· + ·) ?_ rfl
  have h0 : ∀ w : EuclidCoords g.X d,
      (∑ x : g.X, if x ∈ Set.range (Function.Embedding.refl g.X) then (0 : ℝ)
        else ‖euclidSite w x‖ ^ 2 / 2) = 0 :=
    fun w => sum_eq_zero fun x _ => ite_eq_left ⟨x, rfl⟩
  dsimp only
  rw [h0, add_zero]
  rfl

private theorem measurePreserving_reindexL [Fintype ι] [Fintype κ] (e : κ ≃ ι) :
    MeasurePreserving (reindexL (d := d) e) volume volume := by
  set f := (Equiv.prodCongr e (Equiv.refl (Fin d))).symm with hf
  have h := volume_measurePreserving_piCongrLeft (fun _ : κ × Fin d => ℝ) f
  have e1 : (reindexL (d := d) e : EuclidCoords ι d → EuclidCoords κ d) =
      MeasurableEquiv.piCongrLeft (fun _ : κ × Fin d => ℝ) f := by
    funext z c
    have h2 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ × Fin d => ℝ) f z
      (f.symm c)
    rw [f.apply_symm_apply] at h2
    exact h2.symm
  rw [e1]
  exact h

private theorem map_diskLaw [Fintype ι] [Fintype κ] (e : κ ≃ ι) (σ b : ℝ)
    (W : EuclidCoords κ d → ℝ) :
    (diskLaw σ b (fun z => W (reindexL e z))).map (reindexL e) = diskLaw σ b W := by
  set R : EuclidCoords ι d ≃ᵐ EuclidCoords κ d :=
    (reindexL (d := d) e).toHomeomorph.toMeasurableEquiv with hR
  have hRe : (R : EuclidCoords ι d → EuclidCoords κ d) = reindexL e := rfl
  have hmp : MeasurePreserving R volume volume := measurePreserving_reindexL e
  have hpre : R ⁻¹' diskDomain σ = diskDomain σ := by
    ext z
    exact reindexL_mem_disk e σ z
  have hres : MeasurePreserving R (volume.restrict (diskDomain σ))
      (volume.restrict (diskDomain σ)) := by
    have h := hmp.restrict_preimage_emb R.measurableEmbedding (diskDomain σ)
    rwa [hpre] at h
  have hZ : diskPartition σ b (fun z => W (R z)) = diskPartition σ b W :=
    hres.integral_comp R.measurableEmbedding (fun w => Real.exp (-b * W w))
  rw [← hRe]
  unfold diskLaw
  rw [Measure.map_smul (hf := R.measurable.aemeasurable), hZ]
  congr 1
  ext t ht
  rw [Measure.map_apply R.measurable ht, withDensity_apply _ (R.measurable ht),
    withDensity_apply _ ht]
  exact hres.setLIntegral_comp_preimage_emb R.measurableEmbedding
    (fun w => ENNReal.ofReal (Real.exp (-b * W w))) t

/-- A covariance bound of a disk law, moved along a relabelling of the sites. -/
theorem transfer [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : κ ≃ ι) {σ b c : ℝ}
    (W : EuclidCoords ι d → ℝ) (W' : EuclidCoords κ d → ℝ)
    (hW : ∀ z ∈ diskDomain σ, W z = W' (reindexL e z)) (K : κ → κ → ℝ)
    (hprob : IsProbabilityMeasure (diskLaw σ b W'))
    (hcov : ∀ f h : EuclidCoords κ d → ℝ, Measurable f → Measurable h →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (diskDomain σ) →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) h (diskDomain σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      c * |euclidCov (diskLaw σ b W') f h| ≤
        ∑ x, ∑ y, K x y *
          euclidLp (diskLaw σ b W') 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp (diskLaw σ b W') 2 (fun z => euclidSite (euclidGrad h z) y)) :
    IsProbabilityMeasure (diskLaw σ b W) ∧
    ∀ f h : EuclidCoords ι d → ℝ,
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) f (diskDomain σ) →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) h (diskDomain σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      c * |euclidCov (diskLaw σ b W) f h| ≤
        ∑ x, ∑ y, K (e.symm x) (e.symm y) *
          euclidLp (diskLaw σ b W) 2 (fun z => euclidSite (euclidGrad f z) x) *
          euclidLp (diskLaw σ b W) 2 (fun z => euclidSite (euclidGrad h z) y) := by
  set R : EuclidCoords ι d ≃ᵐ EuclidCoords κ d :=
    (reindexL (d := d) e).toHomeomorph.toMeasurableEquiv with hR
  have hRe : (R : EuclidCoords ι d → EuclidCoords κ d) = reindexL e := rfl
  have hDm : MeasurableSet (diskDomain σ : Set (EuclidCoords ι d)) :=
    (isOpen_diskDomain σ).measurableSet
  have hDm' : MeasurableSet (diskDomain σ : Set (EuclidCoords κ d)) :=
    (isOpen_diskDomain σ).measurableSet
  have hlaw : diskLaw σ b W = diskLaw σ b (fun z => W' (reindexL e z)) := by
    have hZ : diskPartition σ b W = diskPartition σ b (fun z => W' (reindexL e z)) :=
      setIntegral_congr_fun hDm fun z hz => by
        change Real.exp (-b * W z) = Real.exp (-b * W' (reindexL e z))
        rw [hW z hz]
    unfold diskLaw
    rw [hZ]
    congr 1
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hDm] with z hz
    rw [hW z hz]
  set μ := diskLaw σ b W with hμ
  set ν := diskLaw σ b W' with hν
  have hmap : μ.map R = ν := by
    rw [hlaw, hRe]
    exact map_diskLaw e σ b W'
  have hμD : ∀ᵐ z ∂μ, z ∈ diskDomain σ := by
    rw [hμ]
    exact Measure.ae_smul_measure
      ((withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hDm)) _
  refine ⟨⟨?_⟩, fun f h hf hh ⟨C, hC⟩ => ?_⟩
  · have h1 : ν univ = 1 := hprob.measure_univ
    rw [← hmap, Measure.map_apply R.measurable MeasurableSet.univ] at h1
    exact h1
  -- The test functions in the new labels, made measurable outside the domain.
  have hmem : ∀ w : EuclidCoords κ d, w ∈ diskDomain σ →
      (reindexL e).symm w ∈ diskDomain σ := by
    intro w hw
    rw [← reindexL_mem_disk e, (reindexL e).apply_symm_apply]
    exact hw
  have key : ∀ u : EuclidCoords ι d → ℝ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) u (diskDomain σ) →
      ∃ u' : EuclidCoords κ d → ℝ, Measurable u' ∧
        ContDiffOn ℝ (↑(⊤ : ℕ∞)) u' (diskDomain σ) ∧
        (∀ w ∈ diskDomain σ, u' w = u ((reindexL e).symm w)) ∧
        ∀ w ∈ diskDomain σ, ∀ k,
          euclidSite (euclidGrad u' w) k =
            euclidSite (euclidGrad u ((reindexL e).symm w)) (e k) := by
    intro u hu
    classical
    set v : EuclidCoords κ d → ℝ := fun w => u ((reindexL e).symm w) with hv
    have hvs : ContDiffOn ℝ (↑(⊤ : ℕ∞)) v (diskDomain σ) :=
      hu.comp (reindexL e).symm.contDiff.contDiffOn hmem
    refine ⟨(diskDomain σ).piecewise v (fun _ => 0),
      hvs.continuousOn.measurable_piecewise continuousOn_const hDm',
      hvs.congr fun w hw => piecewise_eq_of_mem _ _ _ hw,
      fun w hw => piecewise_eq_of_mem _ _ _ hw, fun w hw k => ?_⟩
    have hev : (diskDomain σ).piecewise v (fun _ => 0) =ᶠ[𝓝 w] v := by
      filter_upwards [(isOpen_diskDomain σ).mem_nhds hw] with y hy
      exact piecewise_eq_of_mem _ _ _ hy
    have hd : fderiv ℝ v w =
        (fderiv ℝ u ((reindexL (d := d) e).symm w)).comp
          ((reindexL (d := d) e).symm.toContinuousLinearMap) :=
      (reindexL (d := d) e).symm.comp_right_fderiv
    refine PiLp.ext fun a => ?_
    change fderiv ℝ ((diskDomain σ).piecewise v (fun _ => 0)) w (Pi.single (k, a) 1) =
      fderiv ℝ u ((reindexL e).symm w) (Pi.single (e k, a) 1)
    rw [hev.fderiv_eq, hd, ContinuousLinearMap.comp_apply]
    congr 1
    funext c
    change (reindexL e).symm (Pi.single (k, a) 1) c = _
    rw [reindexL_symm_apply]
    simp only [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Prod.ext_iff, Prod.ext_iff]
    simp only [e.symm_apply_eq]
  obtain ⟨f', hfm, hfs, hfv, hfg⟩ := key f hf
  obtain ⟨h', hhm, hhs, hhv, hhg⟩ := key h hh
  have hback : ∀ z ∈ diskDomain σ, R z ∈ diskDomain σ ∧ (reindexL e).symm (R z) = z :=
    fun z hz => ⟨(reindexL_mem_disk e σ z).2 hz, (reindexL e).symm_apply_apply z⟩
  have hint : ∀ F : EuclidCoords κ d → ℝ, ∀ F₀ : EuclidCoords ι d → ℝ,
      (∀ z ∈ diskDomain σ, F (R z) = F₀ z) → ∫ w, F w ∂ν = ∫ z, F₀ z ∂μ := by
    intro F F₀ hF
    rw [← hmap, integral_map_equiv]
    refine integral_congr_ae ?_
    filter_upwards [hμD] with z hz using hF z hz
  have hval : ∀ u : EuclidCoords ι d → ℝ, ∀ u' : EuclidCoords κ d → ℝ,
      (∀ w ∈ diskDomain σ, u' w = u ((reindexL e).symm w)) →
      ∀ z ∈ diskDomain σ, u' (R z) = u z := by
    intro u u' hu z hz
    rw [hu _ (hback z hz).1, (hback z hz).2]
  have hcoveq : euclidCov ν f' h' = euclidCov μ f h := by
    unfold euclidCov
    rw [hint (fun w => f' w * h' w) (fun z => f z * h z) fun z hz => by
        rw [hval f f' hfv z hz, hval h h' hhv z hz],
      hint f' f (hval f f' hfv), hint h' h (hval h h' hhv)]
  have hlp : ∀ u : EuclidCoords ι d → ℝ, ∀ u' : EuclidCoords κ d → ℝ,
      (∀ w ∈ diskDomain σ, ∀ k, euclidSite (euclidGrad u' w) k =
        euclidSite (euclidGrad u ((reindexL e).symm w)) (e k)) →
      ∀ k, euclidLp ν 2 (fun w => euclidSite (euclidGrad u' w) k) =
        euclidLp μ 2 (fun z => euclidSite (euclidGrad u z) (e k)) := by
    intro u u' hu k
    unfold euclidLp
    rw [← hmap, R.measurableEmbedding.eLpNorm_map_measure]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [hμD] with z hz
    rw [Function.comp_apply, hu _ (hback z hz).1, (hback z hz).2]
  have hbound := hcov f' h' hfm hhm hfs hhs ⟨C, fun w hw => by
    have h1 := hC _ (hmem w hw)
    rw [hfv w hw, hhv w hw]
    refine ⟨h1.1, fun k => ?_⟩
    rw [hfg w hw, hhg w hw]
    exact h1.2 (e k)⟩
  rw [hcoveq] at hbound
  refine hbound.trans_eq ?_
  simp only [hlp f f' hfg, hlp h h' hhg]
  refine Fintype.sum_equiv e _ _ fun x => Fintype.sum_equiv e _ _ fun y => ?_
  rw [e.symm_apply_apply, e.symm_apply_apply]

end SigmaModel.GluedCovariance
