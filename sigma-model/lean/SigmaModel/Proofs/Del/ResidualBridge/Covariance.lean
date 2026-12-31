module

public import SigmaModel.Proofs.Del.ResidualBridge.Tail
public import SigmaModel.Statements.Del.Residual

/-!
# DelResidualBridge: the covariance of the residual law (P2:L2784–2798, L3842–3845)

The covariance bound of the disk law, applied to tests composed with the truncated spin chart at
the centres, is a bound for the compact residual law by the site gradients. Tests which are only
smooth on the chart are first extended; the residual law is carried by the smaller chart.
-/

public section

namespace SigmaModel.DelResidualBridge

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad SigmaModel.Hist
open SigmaModel.DiskRepresentation SigmaModel.GradResidualPoincare SigmaModel.ConditionalConvexity
open MeasureTheory Set Filter Finset
open scoped ComplexConjugate RealInnerProductSpace

variable {g : Grid} {d : ℕ}

/-- The site gradient of a smooth test is continuous. -/
theorem continuous_siteDerivativeSq {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    {G : Config X n → ℝ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ)) (x : X) :
    Continuous (fun q => siteDerivativeSq G q x) := by
  have hU : IsOpen (ambientChart (Set.univ : Set (Config X n))) :=
    CompactLocalCentres.isOpen_ambientChart _ isOpen_univ
  have hq : Continuous (fun q : Config X n => fun y => (q y : Amb n)) :=
    continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
  have hd : Continuous (fun q : Config X n => derivative G q) :=
    (hG.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)).comp_continuous hq
      fun q => CompactLocalCentres.ambientChart_coe _ q trivial
  unfold siteDerivativeSq
  refine continuous_finsetSum _ fun j _ => (hd.clm_apply ?_).pow 2
  have hp : Continuous (fun q : Config X n =>
      Bg.spinProj (q x : Amb n) (EuclideanSpace.single j 1)) := by
    unfold Bg.spinProj
    fun_prop
  exact (ContinuousLinearMap.single ℝ (fun _ : X => Amb n) x).continuous.comp hp

/-- The gradient of a test in tangent coordinates at one site is bounded by the site gradient
of the test there. -/
theorem norm_sq_site_grad_le {X : Type} [Fintype X] [DecidableEq X]
    (χ : PassProfile (1/32) (1/16)) {τ K : ℝ}
    (T : X → Amb (d+1)) (e : X → Amb d →ₗᵢ[ℝ] Amb (d+1))
    (hA : ∀ x (z : Amb d), ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt (T x) (e x) (cutCoord χ τ y)) A z ∧
      ∀ v, inner ℝ (spinAt (T x) (e x) (cutCoord χ τ z)) (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    (H : Config X (d+1) → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension H) (ambientChart Set.univ))
    (z : EuclidCoords X d) (q : Config X (d+1))
    (hq : (fun x => (q x : Amb (d+1))) = siteSpins T e (cutSites χ τ z)) (x : X) :
    ‖euclidSite (euclidGrad
        (fun z => normalizedExtension H (siteSpins T e (cutSites χ τ z))) z) x‖^2 ≤
      K^2 * siteDerivativeSq H q x := by
  choose A hAd hAv using fun x => hA x (euclidSite z x)
  set Φ : EuclidCoords X d → X → Amb (d+1) := fun z => siteSpins T e (cutSites χ τ z) with hΦ
  set Φ' : EuclidCoords X d →L[ℝ] X → Amb (d+1) :=
    ContinuousLinearMap.pi fun x => (A x).comp (siteL x) with hΦ'
  have hd : HasFDerivAt Φ Φ' z := by
    refine hasFDerivAt_pi.mpr fun x => ?_
    have h : HasFDerivAt (fun y => spinAt (T x) (e x) (cutCoord χ τ y)) (A x) (siteL x z) :=
      hAd x
    exact h.comp z (siteL x).hasFDerivAt
  have hmem : Φ z ∈ ambientChart (Set.univ : Set (Config X (d+1))) := by
    change siteSpins T e (cutSites χ τ z) ∈ _
    rw [← hq]
    exact CompactLocalCentres.ambientChart_coe _ q trivial
  have hHd := ((hH.contDiffAt ((CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
    hmem)).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hHd.comp z hd
  have hder : fderiv ℝ (normalizedExtension H) (Φ z) = derivative H q := by
    change _ = fderiv ℝ (normalizedExtension H) (fun x => (q x : Amb (d+1)))
    rw [hq]
  have hgrad (k : Fin d) : euclidGrad (fun z => normalizedExtension H (Φ z)) z (x, k) =
      derivative H q (Pi.single x (A x (EuclideanSpace.single k 1))) := by
    have hv : Φ' (Pi.single (x, k) 1) = Pi.single x (A x (EuclideanSpace.single k 1)) := by
      funext y
      change A y (siteL y (Pi.single (x, k) 1)) = _
      by_cases h : y = x
      · subst h
        rw [Pi.single_eq_same]
        congr 1
        ext a
        change (Pi.single (y, k) (1 : ℝ) : EuclidCoords X d) (y, a) = _
        simp [Pi.single_apply]
      · rw [Pi.single_eq_of_ne h]
        have h0 : siteL y (Pi.single (x, k) 1 : EuclidCoords X d) = 0 := by
          ext a
          change (Pi.single (x, k) (1 : ℝ) : EuclidCoords X d) (y, a) = 0
          simp [h]
        rw [h0, map_zero]
    change fderiv ℝ (normalizedExtension H ∘ Φ) z (Pi.single (x, k) 1) = _
    rw [hcomp.fderiv, hder, ContinuousLinearMap.comp_apply, hv]
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ k, euclidGrad (fun z => normalizedExtension H (Φ z)) z (x, k) ^ 2 ≤ _
  simp only [hgrad]
  have hqx : (q x : Amb (d+1)) = spinAt (T x) (e x) (cutCoord χ τ (euclidSite z x)) :=
    congrFun hq x
  refine sum_sq_derivative_le H q x (A x).toLinearMap (fun v => ?_) (fun v => (hAv x v).2)
  rw [hqx]
  exact (hAv x v).1

section Residual

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)}

/-- The configuration of the truncated spins at the centres. -/
private theorem exists_spin_config (H : Setting D V e) (hτ : D.tests.τ < 1) :
    ∃ Q : EuclidCoords g.X d → Config g.X (d+1), ∀ z,
      (fun x => (Q z x : Amb (d+1))) =
        siteSpins (fun x => (D.centres V x : Amb (d+1))) e (cutSites D.trunc D.tests.τ z) := by
  have hτ0 : 0 < D.tests.τ := H.valid.2.2.2.2.1
  have h (z : EuclidCoords g.X d) (x : g.X) :
      ‖spinAt (D.centres V x : Amb (d+1)) (e x)
        (cutCoord D.trunc D.tests.τ (euclidSite z x))‖ = 1 :=
    ConditionalWallLimit.norm_spinAt (e x) (by simp) (H.orth x)
      ((norm_cut_le D.trunc hτ0 _).trans (by linarith))
  exact ⟨fun z x => ⟨_, mem_sphere_zero_iff_norm.mpr (h z x)⟩, fun z => rfl⟩

/-- On the disks the truncation is inactive and every spin is close to its centre. -/
private theorem on_disk (H : Setting D V e) (hσ : D.tests.σ ≤ D.tests.τ / 128)
    (hτ : D.tests.τ < 1) {z : EuclidCoords g.X d} (hz : z ∈ diskDomain D.tests.σ) :
    (siteSpins (fun x => (D.centres V x : Amb (d+1))) e (cutSites D.trunc D.tests.τ z) =
      spins D V e (fun x => euclidSite z x)) ∧
    ∀ x, ‖spins D V e (fun x => euclidSite z x) x - (D.centres V x : Amb (d+1))‖ <
      2 * D.tests.σ := by
  have hτ0 : 0 < D.tests.τ := H.valid.2.2.2.2.1
  have hσ0 : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hσ1 := H.σ_le
  have hσ2 : 0 ≤ 1 - 2 * D.tests.σ ^ 2 := by nlinarith
  have hsmall (x : g.X) : ‖euclidSite z x‖ ≤ D.tests.τ / 32 := by
    have h1 := (hz x).le.trans (diskRadius_le_two_mul hσ0.le)
    linarith
  refine ⟨funext fun x => ?_, fun x => ?_⟩
  · have hcut : cutCoord D.trunc D.tests.τ (euclidSite z x) = euclidSite z x := by
      rw [cutCoord, D.trunc.one, one_smul]
      exact (div_le_iff₀ hτ0).2 (by linarith [hsmall x])
    change spinAt _ _ (cutCoord D.trunc D.tests.τ (euclidSite z x)) = _
    rw [hcut]
    rfl
  · have hu1 : ‖euclidSite z x‖ ≤ 1 := (hsmall x).trans (by linarith)
    have hs := (norm_lt_diskRadius_iff hσ2 _).mp (hz x)
    change ‖spinAt (D.centres V x : Amb (d+1)) (e x) (euclidSite z x) - D.centres V x‖ < _
    rw [norm_spinAt_sub (e x) (by simp) (H.orth x) hu1]
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    linarith

/-- The disk law is carried by the disks. -/
private theorem ae_mem_disk (σ b : ℝ) (W : EuclidCoords g.X d → ℝ) :
    ∀ᵐ z ∂diskLaw σ b W, z ∈ diskDomain σ := by
  refine Measure.ae_smul_measure ?_ _
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_diskDomain σ).measurableSet)

/-- Integrals of the residual law are integrals of the disk law in any configuration map which
is the spin map on the disks. -/
private theorem integral_change (H : Setting D V e) (hσ : D.tests.σ ≤ D.tests.τ / 128)
    (hτ : D.tests.τ < 1) {Q : EuclidCoords g.X d → Config g.X (d+1)}
    (hQ : ∀ z, (fun x => (Q z x : Amb (d+1))) =
      siteSpins (fun x => (D.centres V x : Amb (d+1))) e (cutSites D.trunc D.tests.τ z))
    (F : Config g.X (d+1) → ℝ) :
    ∫ q, F q ∂compactResidual D V = ∫ z, F (Q z) ∂diskLaw D.tests.σ D.b (diskPot D V e) := by
  rw [integral_compactResidual H]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_disk D.tests.σ D.b (diskPot D V e)] with z hz
  rw [← (on_disk H hσ hτ hz).1, ← hQ, CompactLocalCentres.normalizedExtension_coe]

/-- The residual law is carried by the chart of radius `11τ/16`. -/
theorem ae_mem_chart (H : Setting D V e) (hσ : D.tests.σ ≤ D.tests.τ / 128)
    (hτ : D.tests.τ < 1)
    (hbond : ∀ (x : g.X) μ, ‖(D.centres V (x + step g.fine g.fine μ) : Amb (d+1)) -
      D.centres V x‖ ≤ D.tests.τ / 4) :
    ∀ᵐ q ∂compactResidual D V, q ∈ chart (11 * D.tests.τ / 16) := by
  have := isProbabilityMeasure_compactResidual H
  have hτ0 : 0 < D.tests.τ := H.valid.2.2.2.2.1
  obtain ⟨Q, hQ⟩ := exists_spin_config H hτ
  set s : Set (Config g.X (d+1)) := chart (11 * D.tests.τ / 16) with hs
  have hsm : MeasurableSet s := (CompactLocalCentres.isOpen_chart _).measurableSet
  have hmem (z : EuclidCoords g.X d) (hz : z ∈ diskDomain D.tests.σ) : Q z ∈ s := by
    intro b
    have hclose (x : g.X) : ‖(Q z x : Amb (d+1)) - D.centres V x‖ < 2 * D.tests.σ := by
      have h := (on_disk H hσ hτ hz).2 x
      rwa [← (on_disk H hσ hτ hz).1, ← hQ] at h
    have h1 := hclose b.1
    have h2 := hclose b.tip
    have h3 : ‖(D.centres V b.tip : Amb (d+1)) - D.centres V b.1‖ ≤ D.tests.τ / 4 :=
      hbond b.1 b.2
    rw [norm_sub_rev] at h2 h3
    have s1 := norm_sub_le_norm_sub_add_norm_sub (Q z b.1 : Amb (d+1))
      (D.centres V b.1 : Amb (d+1)) (Q z b.tip : Amb (d+1))
    have s2 := norm_sub_le_norm_sub_add_norm_sub (D.centres V b.1 : Amb (d+1))
      (D.centres V b.tip : Amb (d+1)) (Q z b.tip : Amb (d+1))
    change ‖(Q z b.1 : Amb (d+1)) - Q z b.tip‖ < 11 * D.tests.τ / 16
    linarith
  have h0 : ∫ q, sᶜ.indicator (1 : Config g.X (d+1) → ℝ) q ∂compactResidual D V = 0 := by
    rw [integral_change H hσ hτ hQ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_disk D.tests.σ D.b (diskPot D V e)] with z hz
    exact indicator_of_notMem (notMem_compl_iff.mpr (hmem z hz)) _
  rw [integral_indicator_one hsm.compl, measureReal_eq_zero_iff] at h0
  exact mem_ae_iff.mpr h0

/-- The covariance bound of two smooth tests against the residual law. -/
theorem real_covariance (H : Setting D V e) (hσ : D.tests.σ ≤ D.tests.τ / 128)
    (hτ : D.tests.τ < 1) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x (z : Amb d), ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt (D.centres V x : Amb (d+1)) (e x)
        (cutCoord D.trunc D.tests.τ y)) A z ∧
      ∀ v, inner ℝ (spinAt (D.centres V x : Amb (d+1)) (e x) (cutCoord D.trunc D.tests.τ z))
        (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    {W : g.X → g.X → ℝ} (hW : ∀ x y, 0 ≤ W x y)
    (hdisk : ∀ f h : EuclidCoords g.X d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (diskDomain D.tests.σ) →
      ContDiffOn ℝ (⊤ : ℕ∞) h (diskDomain D.tests.σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain D.tests.σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      let μ := diskLaw D.tests.σ D.b (diskPot D V e)
      D.b * |euclidCov μ f h| ≤ ∑ x, ∑ y, W x y *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y))
    (F G : Config g.X (d+1) → ℝ)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ))
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ)) :
    D.b * |(∫ q, F q * G q ∂compactResidual D V) -
        (∫ q, F q ∂compactResidual D V) * (∫ q, G q ∂compactResidual D V)| ≤
      ∑ x, ∑ y, W x y *
        (K * Real.sqrt (∫ q, siteDerivativeSq F q x ∂compactResidual D V)) *
        (K * Real.sqrt (∫ q, siteDerivativeSq G q y ∂compactResidual D V)) := by
  have hτ0 : 0 < D.tests.τ := H.valid.2.2.2.2.1
  obtain ⟨Q, hQ⟩ := exists_spin_config H hτ
  set μ := diskLaw D.tests.σ D.b (diskPot D V e) with hμ
  have hchange := integral_change H hσ hτ hQ
  have : IsProbabilityMeasure (compactResidual D V) := isProbabilityMeasure_compactResidual H
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h := hchange (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
    exact (ENNReal.toReal_eq_one_iff _).mp h.symm
  set T : g.X → Amb (d+1) := fun x => (D.centres V x : Amb (d+1)) with hT
  set f : (Config g.X (d+1) → ℝ) → EuclidCoords g.X d → ℝ := fun F z =>
    normalizedExtension F (siteSpins T e (cutSites D.trunc D.tests.τ z)) with hf
  have hfQ (F : Config g.X (d+1) → ℝ) (z) : f F z = F (Q z) := by
    change normalizedExtension F (siteSpins T e (cutSites D.trunc D.tests.τ z)) = F (Q z)
    rw [← hQ, CompactLocalCentres.normalizedExtension_coe]
  have hjets (F : Config g.X (d+1) → ℝ)
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) :
      ContDiff ℝ (⊤ : ℕ∞) (f F) :=
    (hasPolynomialJets_spin D.trunc hτ0 hτ T e (fun x => by simp [hT]) H.orth F hF).1
  have hcont (F : Config g.X (d+1) → ℝ)
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) :
      Continuous F := by
    have hq : Continuous (fun q : Config g.X (d+1) => fun y => (q y : Amb (d+1))) :=
      continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
    exact (hF.continuousOn.comp_continuous hq
      fun q => CompactLocalCentres.ambientChart_coe _ q trivial).congr
      fun q => CompactLocalCentres.normalizedExtension_coe F q
  have hbound (F : Config g.X (d+1) → ℝ)
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) :
      ∃ C : ℝ, ∀ z, |f F z| ≤ C ∧ ∀ x, ‖euclidSite (euclidGrad (f F) z) x‖ ≤ C := by
    obtain ⟨C0, h0⟩ := isCompact_univ.exists_bound_of_continuousOn
      (f := F) (hcont F hF).continuousOn
    have h1 (x : g.X) : ∃ C, ∀ q : Config g.X (d+1),
        ‖Real.sqrt (siteDerivativeSq F q x)‖ ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (f := fun q => Real.sqrt (siteDerivativeSq F q x))
        (Real.continuous_sqrt.comp (continuous_siteDerivativeSq hF x)).continuousOn
      exact ⟨C, fun q => hC q trivial⟩
    choose C1 hC1 using h1
    have hC10 (x : g.X) : 0 ≤ C1 x :=
      (norm_nonneg _).trans (hC1 x (Q 0))
    refine ⟨max C0 (K * ∑ x, C1 x), fun z => ⟨?_, fun x => ?_⟩⟩
    · rw [hfQ]
      exact (h0 (Q z) trivial).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have h := norm_sq_site_grad_le D.trunc T e hA F hF z (Q z) (hQ z) x
      have hs : 0 ≤ siteDerivativeSq F (Q z) x := sum_nonneg fun _ _ => sq_nonneg _
      have h2 : ‖euclidSite (euclidGrad (f F) z) x‖ ≤
          K * Real.sqrt (siteDerivativeSq F (Q z) x) := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hK (Real.sqrt_nonneg _)) ?_
        rw [mul_pow, Real.sq_sqrt hs]
        exact h
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ hK)
      refine (le_trans (le_abs_self _) (hC1 x (Q z))).trans ?_
      exact single_le_sum (fun y _ => hC10 y) (Finset.mem_univ x)
  have hLp (F : Config g.X (d+1) → ℝ)
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) (x : g.X) :
      euclidLp μ 2 (fun z => euclidSite (euclidGrad (f F) z) x) ≤
        K * Real.sqrt (∫ q, siteDerivativeSq F q x ∂compactResidual D V) := by
    obtain ⟨C, hC⟩ := hbound F hF
    have hgc : Continuous (fun z => euclidSite (euclidGrad (f F) z) x) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      exact ((hjets F hF).continuous_fderiv (by simp)).clm_apply continuous_const
    have hmem : MemLp (fun z => euclidSite (euclidGrad (f F) z) x) 2 μ :=
      MemLp.of_bound hgc.aestronglyMeasurable C (Eventually.of_forall fun z => (hC z).2 x)
    have hsite : Integrable (fun z => siteDerivativeSq F (Q z) x) μ := by
      have hc := continuous_siteDerivativeSq hF x
      obtain ⟨C', hC'⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      have hm : Continuous (fun z => siteDerivativeSq F (Q z) x) := by
        refine hc.comp (continuous_pi fun y => Continuous.subtype_mk ?_ _)
        have h : (fun z => (Q z y : Amb (d+1))) =
            fun z => siteSpins T e (cutSites D.trunc D.tests.τ z) y :=
          funext fun z => congrFun (hQ z) y
        have hc1 := hasPolynomialJets_spin D.trunc hτ0 hτ T e (fun x => by simp [hT]) H.orth
        refine (continuous_congr fun z => (congrFun h z).symm).mp ?_
        have hcut : Continuous (fun z : EuclidCoords g.X d =>
            cutCoord D.trunc D.tests.τ (euclidSite z y)) :=
          (cut_contDiff D.trunc hτ0).continuous.comp
            ((PiLp.continuous_toLp 2 _).comp
              (continuous_pi fun a => continuous_apply (y, a)))
        have hsq : Continuous (fun z : EuclidCoords g.X d =>
            Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z y)‖^2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (hcut.norm.pow 2))
        exact (hsq.smul continuous_const).add ((e y).continuous.comp hcut)
      exact Integrable.of_bound hm.aestronglyMeasurable C'
        (Eventually.of_forall fun z => hC' (Q z) trivial)
    have h0 : 0 ≤ ∫ q, siteDerivativeSq F q x ∂compactResidual D V :=
      integral_nonneg fun q => sum_nonneg fun _ _ => sq_nonneg _
    have hle : ∫ z, ‖euclidSite (euclidGrad (f F) z) x‖^2 ∂μ ≤
        K^2 * ∫ q, siteDerivativeSq F q x ∂compactResidual D V := by
      rw [hchange, ← integral_const_mul]
      refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
        (hsite.const_mul _) (Eventually.of_forall fun z => ?_)
      exact norm_sq_site_grad_le D.trunc T e hA F hF z (Q z) (hQ z) x
    have heq : euclidLp μ 2 (fun z => euclidSite (euclidGrad (f F) z) x) =
        Real.sqrt (∫ z, ‖euclidSite (euclidGrad (f F) z) x‖^2 ∂μ) := by
      have h2 : ((2 : NNReal) : ENNReal) = 2 := rfl
      rw [euclidLp, h2, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
      norm_num
    rw [heq]
    refine (Real.sqrt_le_sqrt hle).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK]
  have hC : ∃ C : ℝ, ∀ z ∈ diskDomain D.tests.σ, |f F z|+|f G z| ≤ C ∧
      ∀ x, ‖euclidSite (euclidGrad (f F) z) x‖+‖euclidSite (euclidGrad (f G) z) x‖ ≤ C := by
    obtain ⟨C1, h1⟩ := hbound F hF
    obtain ⟨C2, h2⟩ := hbound G hG
    exact ⟨C1 + C2, fun z _ => ⟨add_le_add (h1 z).1 (h2 z).1,
      fun x => add_le_add ((h1 z).2 x) ((h2 z).2 x)⟩⟩
  have h := hdisk (f F) (f G) (hjets F hF).contDiffOn (hjets G hG).contDiffOn hC
  have hcov : euclidCov μ (f F) (f G) =
      (∫ q, F q * G q ∂compactResidual D V) -
        (∫ q, F q ∂compactResidual D V) * (∫ q, G q ∂compactResidual D V) := by
    rw [euclidCov, hchange (fun q => F q * G q), hchange F, hchange G]
    simp only [hfQ]
    rfl
  dsimp only at h
  rw [hcov] at h
  refine h.trans (sum_le_sum fun x _ => sum_le_sum fun y _ => ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hLp F hF x) (hW x y)) (hLp G hG y)
    ENNReal.toReal_nonneg (mul_nonneg (hW x y) (mul_nonneg hK (Real.sqrt_nonneg _)))

end Residual

/-! ## Complex tests -/

/-- The covariance of two integrable real tests under a probability law, centred. -/
private theorem integral_centred {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hab : Integrable (fun q => a q * b q) μ) :
    ∫ q, (a q - ∫ r, a r ∂μ) * (b q - ∫ r, b r ∂μ) ∂μ =
      (∫ q, a q * b q ∂μ) - (∫ q, a q ∂μ) * (∫ q, b q ∂μ) := by
  set m := ∫ r, a r ∂μ with hm
  set n := ∫ r, b r ∂μ with hn
  have h : (fun q => (a q - m) * (b q - n)) =
      fun q => a q * b q - a q * n - (m * b q - m * n) := by
    funext q
    ring
  have h1 : Integrable (fun q => a q * b q - a q * n) μ := hab.sub (ha.mul_const n)
  have h2 : Integrable (fun q => m * b q - m * n) μ :=
    (hb.const_mul m).sub (integrable_const _)
  rw [h, integral_sub h1 h2, integral_sub hab (ha.mul_const n),
    integral_sub (hb.const_mul m) (integrable_const _), integral_mul_const, integral_const_mul,
    integral_const, probReal_univ, one_smul, ← hm, ← hn]
  ring

/-- The complex covariance in terms of the four real ones. -/
private theorem norm_histCov_le {α : Type} [MeasurableSpace α] [TopologicalSpace α]
    [CompactSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {a₁ a₂ b₁ b₂ : α → ℝ} (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (hb₁ : Continuous b₁)
    (hb₂ : Continuous b₂) :
    let c : (α → ℝ) → (α → ℝ) → ℝ := fun a b =>
      (∫ q, a q * b q ∂μ) - (∫ q, a q ∂μ) * (∫ q, b q ∂μ)
    ‖histCov μ (fun q => (a₁ q : ℂ) + a₂ q * Complex.I)
        (fun q => (b₁ q : ℂ) + b₂ q * Complex.I)‖ ≤
      |c a₁ b₁| + |c a₂ b₂| + |c a₁ b₂| + |c a₂ b₁| := by
  intro c
  have hi {a : α → ℝ} (ha : Continuous a) : Integrable a μ :=
    ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace a)
  have hm {a a' : α → ℝ} (ha : Continuous a) (ha' : Continuous a') :
      ∫ q, ((a q : ℂ) + a' q * Complex.I) ∂μ =
        ((∫ q, a q ∂μ : ℝ) : ℂ) + ((∫ q, a' q ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [integral_add (hi ha).ofReal ((hi ha').ofReal.mul_const _), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  set m₁ := ∫ q, a₁ q ∂μ with hm₁
  set m₂ := ∫ q, a₂ q ∂μ with hm₂
  set n₁ := ∫ q, b₁ q ∂μ with hn₁
  set n₂ := ∫ q, b₂ q ∂μ with hn₂
  set P : α → ℝ := fun q => (a₁ q - m₁) * (b₁ q - n₁) + (a₂ q - m₂) * (b₂ q - n₂) with hP
  set R : α → ℝ := fun q => (a₁ q - m₁) * (b₂ q - n₂) - (a₂ q - m₂) * (b₁ q - n₁) with hR
  have hPc : Continuous P := by
    rw [hP]
    fun_prop
  have hRc : Continuous R := by
    rw [hR]
    fun_prop
  have hcov : histCov μ (fun q => (a₁ q : ℂ) + a₂ q * Complex.I)
        (fun q => (b₁ q : ℂ) + b₂ q * Complex.I) =
      ((∫ q, P q ∂μ : ℝ) : ℂ) + ((∫ q, R q ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [← hm hPc hRc, histCov, hm ha₁ ha₂, hm hb₁ hb₂]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    refine Complex.ext ?_ ?_
    · simp [hP, ← hm₁, ← hm₂, ← hn₁, ← hn₂]
      ring
    · simp [hR, ← hm₁, ← hm₂, ← hn₁, ← hn₂]
      ring
  have hc {a b : α → ℝ} (ha : Continuous a) (hb : Continuous b) :
      ∫ q, (a q - ∫ r, a r ∂μ) * (b q - ∫ r, b r ∂μ) ∂μ = c a b :=
    integral_centred μ (hi ha) (hi hb) (hi (ha.mul hb))
  have hci {a b : α → ℝ} (ha : Continuous a) (hb : Continuous b) (m n : ℝ) :
      Integrable (fun q => (a q - m) * (b q - n)) μ :=
    hi ((ha.sub continuous_const).mul (hb.sub continuous_const))
  have hP' : ∫ q, P q ∂μ = c a₁ b₁ + c a₂ b₂ := by
    rw [hP, integral_add (hci ha₁ hb₁ _ _) (hci ha₂ hb₂ _ _), hm₁, hm₂, hn₁, hn₂,
      hc ha₁ hb₁, hc ha₂ hb₂]
  have hR' : ∫ q, R q ∂μ = c a₁ b₂ - c a₂ b₁ := by
    rw [hR, integral_sub (hci ha₁ hb₂ _ _) (hci ha₂ hb₁ _ _), hm₁, hm₂, hn₁, hn₂,
      hc ha₁ hb₂, hc ha₂ hb₁]
  rw [hcov, hP', hR']
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [abs_add_le (c a₁ b₁) (c a₂ b₂), abs_sub (c a₁ b₂) (c a₂ b₁)]

/-- A real part of a test which is smooth on the chart has a global smooth extension with the
same values and site gradients on the chart of radius `11τ/16`. -/
private theorem exists_part {R n : ℕ} [NeZero R] {τ : ℝ} (hτ : 0 < τ)
    (L : ℂ →L[ℝ] ℝ) (h : Config (Site R R) n → ℂ)
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension h) (ambientChart (chart τ))) :
    ∃ G : Config (Site R R) n → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension G) (ambientChart Set.univ) ∧
      ∀ q ∈ chart (11*τ/16), G q = L (h q) ∧
        ∀ x, siteDerivativeSq G q x = siteDerivativeSq (fun q => L (h q)) q x := by
  have hL : normalizedExtension (fun q => L (h q)) = fun v => L (normalizedExtension h v) := by
    funext v
    unfold normalizedExtension
    split_ifs
    · rfl
    · rw [map_zero]
  obtain ⟨G, hG, hGq⟩ := exists_chart_extension hτ (fun q => L (h q))
    (by rw [hL]; exact L.contDiff.comp_contDiffOn hh)
  refine ⟨G, hG, fun q hq => ⟨(hGq q hq).1, fun x => ?_⟩⟩
  unfold siteDerivativeSq
  rw [(hGq q hq).2]

/-- **The covariance bound of the compact residual law** (P2:L2784–2798, L3842–3845). -/
theorem complex_covariance {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e)
    (hσ : D.tests.σ ≤ D.tests.τ / 128) (hτ : D.tests.τ < 1)
    (hbond : ∀ (x : g.X) μ, ‖(D.centres V (x + step g.fine g.fine μ) : Amb (d+1)) -
      D.centres V x‖ ≤ D.tests.τ / 4)
    {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ x (z : Amb d), ∃ A : Amb d →L[ℝ] Amb (d+1),
      HasFDerivAt (fun y => spinAt (D.centres V x : Amb (d+1)) (e x)
        (cutCoord D.trunc D.tests.τ y)) A z ∧
      ∀ v, inner ℝ (spinAt (D.centres V x : Amb (d+1)) (e x) (cutCoord D.trunc D.tests.τ z))
        (A v) = 0 ∧ ‖A v‖ ≤ K * ‖v‖)
    {W : g.X → g.X → ℝ} (hW : ∀ x y, 0 ≤ W x y)
    (hdisk : ∀ f h : EuclidCoords g.X d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) f (diskDomain D.tests.σ) →
      ContDiffOn ℝ (⊤ : ℕ∞) h (diskDomain D.tests.σ) →
      (∃ C : ℝ, ∀ z ∈ diskDomain D.tests.σ, |f z|+|h z| ≤ C ∧
        ∀ x, ‖euclidSite (euclidGrad f z) x‖+‖euclidSite (euclidGrad h z) x‖ ≤ C) →
      let μ := diskLaw D.tests.σ D.b (diskPot D V e)
      D.b * |euclidCov μ f h| ≤ ∑ x, ∑ y, W x y *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad f z) x) *
        euclidLp μ 2 (fun z => euclidSite (euclidGrad h z) y))
    (f h : Config g.X (d+1) → ℂ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension f) (ambientChart (chart D.tests.τ)))
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension h) (ambientChart (chart D.tests.τ))) :
    D.b * ‖histCov (compactResidual D V) h f‖ ≤
      4 * K^2 * ∑ x, ∑ y, W x y *
        Real.sqrt (∫ q, complexSiteSq h q x ∂compactResidual D V) *
        Real.sqrt (∫ q, complexSiteSq f q y ∂compactResidual D V) := by
  have hτ0 : 0 < D.tests.τ := H.valid.2.2.2.2.1
  have : IsProbabilityMeasure (compactResidual D V) := isProbabilityMeasure_compactResidual H
  set μ := compactResidual D V with hμ
  have hae : ∀ᵐ q ∂μ, q ∈ chart (11 * D.tests.τ / 16) := ae_mem_chart H hσ hτ hbond
  obtain ⟨h₁, hh₁, eh₁⟩ := exists_part hτ0 Complex.reCLM h hh
  obtain ⟨h₂, hh₂, eh₂⟩ := exists_part hτ0 Complex.imCLM h hh
  obtain ⟨f₁, hf₁, ef₁⟩ := exists_part hτ0 Complex.reCLM f hf
  obtain ⟨f₂, hf₂, ef₂⟩ := exists_part hτ0 Complex.imCLM f hf
  have hcont {F : Config g.X (d+1) → ℝ}
      (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart Set.univ)) :
      Continuous F := by
    have hq : Continuous (fun q : Config g.X (d+1) => fun y => (q y : Amb (d+1))) :=
      continuous_pi fun y => continuous_subtype_val.comp (continuous_apply y)
    exact (hF.continuousOn.comp_continuous hq
      fun q => CompactLocalCentres.ambientChart_coe _ q trivial).congr
      fun q => CompactLocalCentres.normalizedExtension_coe F q
  have hint {F : Config g.X (d+1) → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hsite {h : Config g.X (d+1) → ℂ} {a₁ a₂ : Config g.X (d+1) → ℝ}
      (ha₁ : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension a₁) (ambientChart Set.univ))
      (ha₂ : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension a₂) (ambientChart Set.univ))
      (e₁ : ∀ q ∈ chart (11 * D.tests.τ / 16), a₁ q = Complex.reCLM (h q) ∧
        ∀ x, siteDerivativeSq a₁ q x =
          siteDerivativeSq (fun q => Complex.reCLM (h q)) q x)
      (e₂ : ∀ q ∈ chart (11 * D.tests.τ / 16), a₂ q = Complex.imCLM (h q) ∧
        ∀ x, siteDerivativeSq a₂ q x =
          siteDerivativeSq (fun q => Complex.imCLM (h q)) q x)
      (x : g.X) :
      (∫ q, siteDerivativeSq a₁ q x ∂μ) ≤ (∫ q, complexSiteSq h q x ∂μ) ∧
      (∫ q, siteDerivativeSq a₂ q x ∂μ) ≤ (∫ q, complexSiteSq h q x ∂μ) := by
    have h0 (F : Config g.X (d+1) → ℝ) (q) : 0 ≤ siteDerivativeSq F q x :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h1 := hint (continuous_siteDerivativeSq ha₁ x)
    have h2 := hint (continuous_siteDerivativeSq ha₂ x)
    have heq : ∫ q, complexSiteSq h q x ∂μ =
        ∫ q, (siteDerivativeSq a₁ q x + siteDerivativeSq a₂ q x) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with q hq
      rw [(e₁ q hq).2, (e₂ q hq).2]
      rfl
    rw [heq]
    exact ⟨integral_mono h1 (h1.add h2) fun q => le_add_of_nonneg_right (h0 _ q),
      integral_mono h2 (h1.add h2) fun q => le_add_of_nonneg_left (h0 _ q)⟩
  have hrepr {h : Config g.X (d+1) → ℂ} {a₁ a₂ : Config g.X (d+1) → ℝ}
      (e₁ : ∀ q ∈ chart (11 * D.tests.τ / 16), a₁ q = Complex.reCLM (h q) ∧
        ∀ x, siteDerivativeSq a₁ q x =
          siteDerivativeSq (fun q => Complex.reCLM (h q)) q x)
      (e₂ : ∀ q ∈ chart (11 * D.tests.τ / 16), a₂ q = Complex.imCLM (h q) ∧
        ∀ x, siteDerivativeSq a₂ q x =
          siteDerivativeSq (fun q => Complex.imCLM (h q)) q x) :
      h =ᵐ[μ] fun q => (a₁ q : ℂ) + a₂ q * Complex.I := by
    filter_upwards [hae] with q hq
    rw [(e₁ q hq).1, (e₂ q hq).1]
    exact (Complex.re_add_im (h q)).symm
  have hcongr : histCov μ h f = histCov μ (fun q => (h₁ q : ℂ) + h₂ q * Complex.I)
      (fun q => (f₁ q : ℂ) + f₂ q * Complex.I) := by
    have eh := hrepr eh₁ eh₂
    have ef := hrepr ef₁ ef₂
    unfold histCov
    rw [integral_congr_ae eh, integral_congr_ae ef]
    refine integral_congr_ae ?_
    filter_upwards [eh, ef] with q h1 h2
    rw [h1, h2]
  set R : g.X → g.X → ℝ := fun x y => W x y *
    Real.sqrt (∫ q, complexSiteSq h q x ∂μ) *
    Real.sqrt (∫ q, complexSiteSq f q y ∂μ) with hR
  have hcov {a b : Config g.X (d+1) → ℝ}
      (ha : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension a) (ambientChart Set.univ))
      (hb : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension b) (ambientChart Set.univ))
      (ha' : ∀ x, ∫ q, siteDerivativeSq a q x ∂μ ≤ ∫ q, complexSiteSq h q x ∂μ)
      (hb' : ∀ y, ∫ q, siteDerivativeSq b q y ∂μ ≤ ∫ q, complexSiteSq f q y ∂μ) :
      D.b * |(∫ q, a q * b q ∂μ) - (∫ q, a q ∂μ) * (∫ q, b q ∂μ)| ≤
        K^2 * ∑ x, ∑ y, R x y := by
    refine (real_covariance H hσ hτ hK hA hW hdisk a b ha hb).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ha' x)) hK
    have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hb' y)) hK
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (hW x y)) h2
      (mul_nonneg hK (Real.sqrt_nonneg _))
      (mul_nonneg (hW x y) (mul_nonneg hK (Real.sqrt_nonneg _)))).trans_eq ?_
    simp only [hR]
    ring
  have sh := hsite hh₁ hh₂ eh₁ eh₂
  have sf := hsite hf₁ hf₂ ef₁ ef₂
  have c11 := hcov hh₁ hf₁ (fun x => (sh x).1) (fun y => (sf y).1)
  have c22 := hcov hh₂ hf₂ (fun x => (sh x).2) (fun y => (sf y).2)
  have c12 := hcov hh₁ hf₂ (fun x => (sh x).1) (fun y => (sf y).2)
  have c21 := hcov hh₂ hf₁ (fun x => (sh x).2) (fun y => (sf y).1)
  have hn := norm_histCov_le μ (hcont hh₁) (hcont hh₂) (hcont hf₁) (hcont hf₂)
  dsimp only at hn
  rw [hcongr]
  refine (mul_le_mul_of_nonneg_left hn H.b_pos.le).trans ?_
  rw [mul_add, mul_add, mul_add]
  change _ ≤ 4 * K^2 * ∑ x, ∑ y, R x y
  linarith

end SigmaModel.DelResidualBridge
