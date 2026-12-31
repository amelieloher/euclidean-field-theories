module

public import SigmaModel.Statements.Stiff.GridParts
public import SigmaModel.Proofs.Stiff.DiskRepresentation.Integral
public import SigmaModel.Proofs.Stiff.DiskExtension.Geometry
public import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# p.grad.grids, the disk representation

`DiskRepresentation.proof : DiskRepresentation.Stmt`, P2:L2783–2796: the regular factor in
projection coordinates at the centres. The centres lie within `C τ` of the block spins and change
by at most `τ/4` across a fine bond, so the whole support of the wall lies in the chart, where
the incoming energy and the history factor are smooth. The area of the sphere and the integral
over the added sites do not depend on the coarse field and cancel in increments.
-/

public section

namespace SigmaModel

namespace DiskRepresentation

open Compact Stiff MeasureTheory
open scoped RealInnerProductSpace

variable {g : Grid} {d : ℕ}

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

/-- The disk partition function is positive. -/
private theorem partition_pos {D : ConditionalData g d} {V : Config g.Y (d+1)}
    {e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H : Setting D V e) {ι : Type} [Fintype ι]
    [DecidableEq ι] (emb : g.X ↪ ι) :
    0 < diskPartition D.tests.σ D.b (fun z =>
      diskBase D V (fun x => e x) emb z + ∑ x, diskSite D.tests D.b (euclidSite z x)) := by
  have hσ : 0 < D.tests.σ := H.valid.2.2.2.2.2.2.2.2.2.2.1
  have hσ' := H.σ_le
  have hσ2 : 0 ≤ 1 - 2 * D.tests.σ ^ 2 := by nlinarith
  obtain ⟨K, hK⟩ := diskBase_bounds H emb
  set F := fun z : EuclidCoords ι d =>
    diskBase D V (fun x => e x) emb z + ∑ x, diskSite D.tests D.b (euclidSite z x) with hF
  have hopen := isOpen_diskDomain (ι := ι) (d := d) D.tests.σ
  have hne : (diskDomain (ι := ι) (d := d) D.tests.σ).Nonempty := by
    refine ⟨0, fun x => ?_⟩
    have h0 : euclidSite (0 : EuclidCoords ι d) x = 0 := by
      ext a
      rfl
    rw [h0, norm_zero]
    exact diskRadius_pos hσ (by linarith)
  have hcont : ContinuousOn (fun z => Real.exp (-D.b * F z)) (diskDomain D.tests.σ) := by
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul
      ((contDiffOn_diskBase H emb).continuousOn.add (continuousOn_finsetSum _ fun x _ => ?_)))
    have hs : Continuous (fun z : EuclidCoords ι d => euclidSite z x) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => continuous_apply (x, a))
    exact (continuousOn_diskSite H.valid D.b hσ2).comp hs.continuousOn fun z hz => hz x
  have hint : IntegrableOn (fun z => Real.exp (-D.b * F z)) (diskDomain D.tests.σ) := by
    have : IsFiniteMeasure (volume.restrict (diskDomain (ι := ι) (d := d) D.tests.σ)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact volume_diskDomain_lt_top _⟩
    refine Integrable.of_bound (hcont.aestronglyMeasurable hopen.measurableSet)
      (Real.exp (D.b * K)) ?_
    refine (ae_restrict_iff' hopen.measurableSet).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, neg_mul, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ H.b_pos.le
    have h1 := neg_le_of_abs_le (hK z hz).1
    have h2 : 0 ≤ ∑ x, diskSite D.tests D.b (euclidSite z x) :=
      Finset.sum_nonneg fun x _ => diskSite_nonneg H.valid H.b_pos.le hσ2 (hz x)
    simp only [hF]
    linarith
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) hint).2 ?_
  have hs : Function.support (fun z => Real.exp (-D.b * F z)) = Set.univ :=
    Function.support_eq_univ fun _ => (Real.exp_pos _).ne'
  rw [hs, Set.univ_inter]
  exact hopen.measure_pos volume hne

/-- The increments of the logarithms agree, by the common integral. -/
private theorem log_increment {D : ConditionalData g d} {V₀ V₁ : Config g.Y (d+1)}
    {e₀ e₁ : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1)} (H₀ : Setting D V₀ e₀) (H₁ : Setting D V₁ e₁)
    {ι : Type} [Fintype ι] [DecidableEq ι] (emb : g.X ↪ ι) :
    let F := fun (V : Config g.Y (d+1)) (E : Frame d g.X) (z : EuclidCoords ι d) =>
      diskBase D V E emb z + ∑ x, diskSite D.tests D.b (euclidSite z x)
    Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V₁) -
        Real.log (g.regularFactor D.φ D.tests D.b D.incoming.U D.centres D.Z V₀) =
      Real.log (diskPartition D.tests.σ D.b (F V₁ (fun x => e₁ x))) -
        Real.log (diskPartition D.tests.σ D.b (F V₀ (fun x => e₀ x))) := by
  classical
  intro F
  have h₀ := partition_pos H₀ emb
  have h₁ := partition_pos H₁ emb
  rw [diskPartition_eq emb] at h₀ h₁
  simp only [F]
  rw [regularFactor_eq H₀, regularFactor_eq H₁, diskPartition_eq emb, diskPartition_eq emb]
  have hc : (((((volume : Measure (Amb (d+1))).toSphere Set.univ).toReal) ^
      Fintype.card g.X)⁻¹ : ℝ) ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (ENNReal.toReal_ne_zero.2
      ⟨sphere_measure_ne_zero (Nat.succ_pos d), measure_ne_top _ _⟩))
  have hJ₀ := left_ne_zero_of_mul h₀.ne'
  have hJ₁ := left_ne_zero_of_mul h₁.ne'
  have hC := right_ne_zero_of_mul h₀.ne'
  rw [Real.log_mul hc hJ₁, Real.log_mul hc hJ₀, Real.log_mul hJ₁ hC, Real.log_mul hJ₀ hC]
  ring

end DiskRepresentation

open DiskRepresentation Compact Stiff in
/-- **p.grad.grids, the disk representation** (P2:L2783–2796). -/
theorem DiskRepresentation.proof : DiskRepresentation.Stmt := by
  intro d _ φ _ c B a vh _ hB ha hvh csp _
  obtain ⟨L₀, hL₀, hgeo⟩ := CentreDiskExtension.centre_geometry (d+1) (by omega) a B ha hB
  refine ⟨L₀, hL₀, fun L hL _ M M' p Cc ac _ _ _ hCc hac => ?_⟩
  obtain ⟨C, τc, hC, hτc, hgeom⟩ := hgeo Cc ac hCc hac
  refine ⟨min τc (min 1 (1 / (4 * (C + 1)))), 1 / 128,
    lt_min hτc (lt_min one_pos (by positivity)), by norm_num, by norm_num, ?_⟩
  intro tests _ hrad j Ader Ch ch _ _ g hgL D hDφ hDt hin ι _ _ emb F
  obtain ⟨hg, hφ, hvalid, hprec, _, hstep, hbτ, ⟨Sstar, hcent⟩, hhist⟩ := hin
  subst tests φ
  obtain ⟨hτ, hττ, hσ, hστ, _, _⟩ := hrad
  have hτc' : D.tests.τ ≤ τc := hττ.trans (min_le_left _ _)
  have hτ1 : D.tests.τ ≤ 1 := hττ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCτ : C * D.tests.τ ≤ 1/4 := by
    have h : D.tests.τ ≤ 1 / (4 * (C + 1)) :=
      hττ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hb : 0 < D.b := (inv_pos.mpr (pow_pos hτ 2)).trans_le hbτ
  have hL10 : 10 ≤ g.L := by omega
  obtain ⟨_, _, _, _, hPsum, hPred⟩ := hprec
  have setting : ∀ V ∈ chart (2 * D.tests.τ), ∀ E : Frame d g.X,
      Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) E →
      ∃ e : g.X → Amb d →ₗᵢ[ℝ] Amb (d+1), E = (fun x => ⇑(e x)) ∧ Setting D V e := by
    intro V hV E hE
    choose e he using fun x => (hE x).2.1
    have hE' : E = fun x => ⇑(e x) := funext he
    have hV4 : V ∈ chart (4 * D.tests.τ) := fun b => (hV b).trans_le (by linarith)
    have hcentre (x : g.X) : ‖(D.centres V x : Amb (d+1)) - g.T D.φ D.incoming.K V x‖ ≤
        Cc * (D.tests.τ ^ 2 * g.majorant ac V x + g.majorant ac V x ^ 2) :=
      (hcent.2.2.2.2 V hV4 x).2.2
    obtain ⟨hnear, _, hbond⟩ := hgeom g hg (by omega) D.φ D.incoming.K hPsum hPred D.tests.τ hτ
      hτc' V (fun b => (hV b).le) (fun x => (D.centres V x : Amb (d+1))) hcentre
    have hσ8 : D.tests.σ ≤ D.tests.τ / 128 := hστ.trans_eq (by ring)
    refine ⟨e, hE', ?_⟩
    refine
      { orth := fun x a => ?_
        valid := hvalid
        σ_le := by linarith
        b_pos := hb
        chartV := hV4
        near := fun q hq => ⟨fun b => ?_, fun Y => ?_⟩
        smoothU := hstep.1
        history := ⟨Ch, ch, vh, hvh.le, hhist⟩ }
    · have h := (hE x).2.2 a
      rwa [he x] at h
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
    · refine mean_ne_zero hφ hg hL10 V q (fun x => ?_) Y
      have s := norm_sub_le_norm_sub_add_norm_sub (q x : Amb (d+1))
        (D.centres V x : Amb (d+1)) (V (g.index x) : Amb (d+1))
      have h1 := hq x
      have h2 := hnear x
      linarith
  refine ⟨fun V hV E hE => ?_, fun V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ => ?_⟩
  · obtain ⟨e, rfl, H⟩ := setting V hV E hE
    exact ⟨partition_pos H emb, contDiffOn_diskBase H emb, diskBase_bounds H emb⟩
  · obtain ⟨e₀, rfl, H₀⟩ := setting V₀ hV₀ E₀ hE₀
    obtain ⟨e₁, rfl, H₁⟩ := setting V₁ hV₁ E₁ hE₁
    exact log_increment H₀ H₁ emb

end SigmaModel
