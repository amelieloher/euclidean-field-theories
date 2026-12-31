module

public import SigmaModel.Proofs.Del.DiskChange.Proof
public import SigmaModel.Proofs.Del.Insertion.Tools

/-!
# The first line of p.del.insert
The insertion cost under the law at level zero, by the common initial histories and the
microscopic insertion. P2:L3949-3953, L3985-4001.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open SigmaModel.DelDiskChange
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelInsertion

/-- One face, one phase and one sign. -/
theorem zero_pair (hN : HistoryNormalisation.Stmt) (hI : DelInitialRecovery.Stmt)
    (t : Tests) (ht : t.Valid) (hpen : ∀ s ≥ t.ε, 0 < t.B t.δ s)
    (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ ∀ radius : ℕ, ∃ C' b₀ : ℝ, 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := 3) t →
    ∀ d : NoNoise R 3 (InitialLabel R), b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    IsProbabilityMeasure (torusLaw d.b R R 3) →
    ∀ (p : Site R R) (T : Spins R 3 → Spins R 3) (I : Set (Spins R 3)) (M : ℝ),
      let A := Compact.ball p radius
      let μ₀ := omittedLaw t d.b (initialEnergy d.b (fun q => d.Z ∅ (spinState q))) ∅
      1 ≤ M → Measurable T → MeasurableSet I →
      (∀ q x, x ∉ A → T q x = q x) →
      (∀ q r, (∀ x ∈ A, r x = q x) → (r ∈ I ↔ q ∈ I) ∧ ∀ x ∈ A, T r x = T q x) →
      (μ₀.restrict I).map T ≤ ENNReal.ofReal M • μ₀ →
    ∀ f : Spins R 3 → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      Measurable (initialTest d f) ∧
      ∫⁻ q in I, ENNReal.ofReal (‖initialTest d f (T q)-initialTest d f q‖^2) ∂μ₀ ≤
        ENNReal.ofReal (C'*M) *
          ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist p x)) *
            ENNReal.ofReal (∫ q, complexSiteSq f q x ∂torusLaw d.b R R 3) +
        6*∫⁻ q in I, ENNReal.ofReal (‖f (T q)-f q‖^2) ∂torusLaw d.b R R 3 := by
  obtain ⟨u₀,cr,hu₀,hcr,hI⟩ := hI 3 le_rfl t ht hpen C P c₀ cPath hC hc hcP
  let v := min u₀ (1/2)
  have hv : 0 < v := lt_min hu₀ (by norm_num)
  refine ⟨v,hv,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro radius
  obtain ⟨CP,b₀,hCP,hb₀,hI⟩ := hI v hv (min_le_left _ _) radius
  refine ⟨6*CP,b₀,by positivity,hb₀,?_⟩
  intro R hR _ _ hg d hd hRP hRS hIS hprob p T I M A μ₀ hM hT hI' hTA hTl himg f hf1 hf2
  have hb1 : 1 ≤ d.b := hb₀.trans hd
  obtain ⟨κ,hκM,hκ1,hκ2,hκ3,hκ4⟩ := hI R hR hg d hd hRP hRS hIS p
  obtain ⟨K₀,hK₀s,hK₀,hund,hprobπ⟩ := history_kernel hN hR d hC hc hcP hRP hRS
  obtain ⟨K,hK0,hK⟩ := bounded_smooth hf2
  set μ := torusLaw d.b R R 3 with hμ
  have hfin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    have h := hκ3 ∅ Set.univ MeasurableSet.univ
    simp only [Set.mem_univ,Set.ofPred_true,measure_univ,lintegral_one] at h
    exact h.trans_lt (by norm_num)
  have hfinM : IsFiniteMeasure (ENNReal.ofReal M • μ₀) := by
    refine ⟨?_⟩
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hspin : Measurable (fun q : Spins R 3 => spinState q) :=
    measurable_id.prodMk measurable_const
  have hρ : Measurable (Function.uncurry fun (q : Spins R 3) (γ : d.Collection) =>
      restored d q γ) :=
    hund.comp ((hspin.comp measurable_fst).prodMk measurable_snd)
  have hFeq : ∀ q, initialTest d f q = ∫ γ, f (restored d q γ) ∂K₀ (spinState q) := by
    intro q
    rw [hK₀]
    rfl
  have hFm : Measurable (initialTest d f) := by
    have h : StronglyMeasurable (Function.uncurry fun (r : State (Site R R) Empty 3)
        (γ : d.Collection) => f (Collection.undo γ r).1) := (hf1.comp hund).stronglyMeasurable
    have h2 := (h.integral_kernel_prod_right' (κ := K₀)).measurable.comp hspin
    exact (funext hFeq : initialTest d f = _) ▸ h2
  refine ⟨hFm,?_⟩
  have hFb : ∀ q, ‖initialTest d f q‖ ≤ K := by
    intro q
    have h1 : spinState q ∈ d.chart := by rw [hIS.2.2.1]; trivial
    have := hprobπ _ h1
    rw [hFeq,hK₀]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun γ =>
      hK (restored d q γ))).trans ?_
    simp
  have hsupp : ∀ᵐ q ∂μ₀, Ecut t.rate q < 8*t.T := by
    filter_upwards [omitted_support (t := t) d.b
      (initialEnergy d.b (fun q => d.Z ∅ (spinState q))) ∅] with q hq
    exact hq.2
  have hpairm : Measurable fun q => (T q,q) := hT.prodMk measurable_id
  let ν := (μ₀.restrict I).map fun q => (T q,q)
  have hν1 : ν.map Prod.fst ≤ ENNReal.ofReal M • μ₀ := by
    rw [Measure.map_map measurable_fst hpairm]
    exact himg
  have hν2 : ν.map Prod.snd ≤ μ₀ := by
    rw [Measure.map_map measurable_snd hpairm]
    refine le_trans (b := μ₀.restrict I) (le_of_eq ?_) Measure.restrict_le_self
    exact Measure.map_id
  let S : Set (Spins R 3 × Spins R 3) := {z | z.2 ∈ I ∧ z.1 = T z.2}
  have hS : MeasurableSet S := (measurable_snd hI').inter
    (measurableSet_eq_fun measurable_fst (hT.comp measurable_snd))
  have hgood : ∀ᵐ q ∂μ₀.restrict I, q ∈ I ∧ Ecut t.rate q < 8*t.T ∧
      Ecut t.rate (T q) < 8*t.T := by
    have h1 : ∀ᵐ q ∂μ₀.restrict I, Ecut t.rate (T q) < 8*t.T :=
      ae_of_ae_map hT.aemeasurable (ae_mono himg (Measure.ae_smul_measure hsupp _))
    filter_upwards [h1,ae_restrict_of_ae hsupp,ae_restrict_mem hI'] with q a b c
    exact ⟨c,b,a⟩
  have hκE : ∀ q, Ecut t.rate q < 8*t.T → Ecut t.rate (T q) < 8*t.T → κ (T q) = κ q ∧
      ∀ᵐ γ ∂κ (T q), agreesOff A (restored d (T q) γ) (restored d q γ) := fun q h1 h2 =>
    hκ2 (T q) q h2 h1 fun x hx => hTA q x hx
  have hemb : MeasurableEmbedding fun q : Spins R 3 => (T q,q) := by
    refine MeasurableEmbedding.of_measurable_inverse hpairm ?_ measurable_snd fun q => rfl
    have h : Set.range (fun q : Spins R 3 => (T q,q)) = {z | z.1 = T z.2} := by
      ext z
      constructor
      · rintro ⟨q,rfl⟩; rfl
      · intro h; exact ⟨z.2,Prod.ext h.symm rfl⟩
    rw [h]
    exact measurableSet_eq_fun measurable_fst (hT.comp measurable_snd)
  let W : Site R R → ℝ := fun x => Real.exp (-v*siteDist p x)*∫ q, complexSiteSq f q x ∂μ
  have hW : ∀ x, 0 ≤ W x := fun x => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun q => siteSq_nonneg f q x)
  have hWs : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have e2 : Real.exp (-cr*d.b) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hB0 : 0 ≤ CP*Real.exp (-cr*d.b)*∑ x, W x := by positivity
  have hrec : ∀ᵐ z ∂ν, ∀ᵐ γ ∂κ z.1, (restored d z.1 γ,restored d z.2 γ) ∈ S := by
    refine hemb.ae_map_iff.2 ?_
    filter_upwards [hgood] with q hq
    obtain ⟨h1,h2⟩ := hκE q hq.2.1 hq.2.2
    have h3 := (hκ1 (T q) hq.2.2).2.2
    have h4 := (hκ1 q hq.2.1).2.2
    rw [← h1] at h4
    filter_upwards [h2,h3,h4] with γ g2 g3 g4
    obtain ⟨l1,l2⟩ := hTl q (restored d q γ) g4
    refine ⟨l1.2 hq.1,?_⟩
    funext x
    by_cases hx : x ∈ A
    · change restored d (T q) γ x = T (restored d q γ) x
      rw [g3 x hx,l2 x hx]
    · change restored d (T q) γ x = T (restored d q γ) x
      rw [hTA _ x hx]
      exact g2 x hx
  have hmarg : ∀ B, MeasurableSet B → ∫⁻ q, κ q {γ | restored d q γ ∈ B}
      ∂(ENNReal.ofReal M • μ₀) ≤ 2*(ENNReal.ofReal M • μ) B := by
    intro B hB
    rw [lintegral_smul_measure,Measure.smul_apply]
    refine (mul_le_mul_right (hκ3 ∅ B hB) _).trans (le_of_eq ?_)
    simp only [smul_eq_mul]
    ring
  have hbias0 := hκ4 ∅ f hf1 hf2
  have hbias1 : ∫ q, ‖(∫ γ, f (restored d q γ) ∂κ q)-initialTest d f q‖^2
      ∂(ENNReal.ofReal M • μ₀) ≤ M*(CP*Real.exp (-cr*d.b)*∑ x, W x) := by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (by linarith),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hbias0 (by linarith)
  have hbias2 := hbias0.trans (le_mul_of_one_le_left hB0 hM)
  obtain ⟨Θ,-,hΘ2,hΘS,hΘ⟩ := recovered_pair κ (fun q γ => restored d q γ) hρ f
    (initialTest d f) hf1 hK ν (μ₁ := ENNReal.ofReal M • μ) (μ₂ := μ) hν1 hν2
    hFm.aemeasurable hFm.aemeasurable
    (Filter.Eventually.of_forall hFb) (Filter.Eventually.of_forall hFb)
    (by refine hemb.ae_map_iff.2 ?_
        filter_upwards [hgood] with q hq
        exact (hκE q hq.2.1 hq.2.2).1)
    S hS hrec hmarg (hκ3 ∅) hbias1 hbias2
  have hFν : pairCost (initialTest d f) ν =
      ∫⁻ q in I, ENNReal.ofReal (‖initialTest d f (T q)-initialTest d f q‖^2) ∂μ₀ := by
    unfold pairCost
    exact hemb.lintegral_map _
  have hG : Measurable fun q : Spins R 3 => ENNReal.ofReal (‖f (T q)-f q‖^2) :=
    (((hf1.comp hT).sub hf1).norm.pow_const 2).ennreal_ofReal
  have hΘf : pairCost f Θ ≤ 2*∫⁻ q in I, ENNReal.ofReal (‖f (T q)-f q‖^2) ∂μ := by
    unfold pairCost
    calc ∫⁻ z, ENNReal.ofReal (‖f z.1-f z.2‖^2) ∂Θ
        ≤ ∫⁻ z, I.indicator (fun q => ENNReal.ofReal (‖f (T q)-f q‖^2)) z.2 ∂Θ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hΘS] with z hz
          rw [Set.indicator_of_mem hz.1,hz.2]
      _ = ∫⁻ q, I.indicator (fun q => ENNReal.ofReal (‖f (T q)-f q‖^2)) q
            ∂Θ.map Prod.snd := (lintegral_map (hG.indicator hI') measurable_snd).symm
      _ ≤ ∫⁻ q, I.indicator (fun q => ENNReal.ofReal (‖f (T q)-f q‖^2)) q
            ∂(ENNReal.ofReal 2 • μ) := lintegral_mono' hΘ2 le_rfl
      _ = _ := by
          rw [lintegral_smul_measure,lintegral_indicator hI',smul_eq_mul]
          norm_num
  rw [← hFν]
  refine hΘ.trans ?_
  have hsum : ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist p x)) *
      ENNReal.ofReal (∫ q, complexSiteSq f q x ∂μ) = ENNReal.ofReal (∑ x, W x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hW x]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [hsum]
  have hb : ENNReal.ofReal (M*(CP*Real.exp (-cr*d.b)*∑ x, W x)) ≤
      ENNReal.ofReal (CP*M) * ENNReal.ofReal (∑ x, W x) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 ≤ CP*M*∑ x, W x := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e2 h1]
  calc _ ≤ 3*(ENNReal.ofReal (CP*M) * ENNReal.ofReal (∑ x, W x) +
        2*∫⁻ q in I, ENNReal.ofReal (‖f (T q)-f q‖^2) ∂μ +
        ENNReal.ofReal (CP*M) * ENNReal.ofReal (∑ x, W x)) :=
        mul_le_mul_right (add_le_add (add_le_add hb hΘf) hb) _
    _ = _ := by
        rw [mul_assoc 6 CP M,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6),
          show ENNReal.ofReal 6 = 6 by norm_num]
        ring

theorem ball_weight {R : ℕ} [NeZero R] {β : ℝ} (_ : IsProbabilityMeasure (torusLaw β R R 3))
    {f : Spins R 3 → ℂ} (hf : ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ))
    {v : ℝ} (hv : 0 < v) (o : Site R R) (ρ : ℕ) (S : Finset (Site R R))
    (hS : S ⊆ Compact.ball o ρ) :
    ∫⁻ q, ENNReal.ofReal (∑ x ∈ S, complexSiteSq f q x) ∂torusLaw β R R 3 ≤
      ENNReal.ofReal (Real.exp (v*(2*ρ))) *
        ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist o x)) *
          ENNReal.ofReal (∫ q, complexSiteSq f q x ∂torusLaw β R R 3) := by
  set μ := torusLaw β R R 3
  have hint : ∀ x, Integrable (fun q => complexSiteSq f q x) μ := fun x => by
    obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((siteSq_continuous hf x).continuousOn (s := Set.univ))
    exact Integrable.of_bound (siteSq_continuous hf x).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q => hM q (Set.mem_univ q))
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun x _ => hint x)
    (Filter.Eventually.of_forall fun q => Finset.sum_nonneg fun x _ => siteSq_nonneg f q x),
    integral_finsetSum _ fun x _ => hint x,
    ENNReal.ofReal_sum_of_nonneg fun x _ => integral_nonneg fun q => siteSq_nonneg f q x,
    Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun x hx => ?_)
    (Finset.sum_le_sum_of_subset (Finset.subset_univ S))
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine le_mul_of_one_le_left zero_le ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
  have h1 : siteDist o x ≤ 2*ρ := by
    rw [siteDist_comm']
    exact dist_of_mem_ball (hS hx)
  have h3 : ((siteDist o x : ℕ) : ℝ) ≤ 2*ρ := by exact_mod_cast h1
  nlinarith

variable {L : ℕ} {r : Rules 3 L} {H β : ℝ} {R : ℕ} {hs : (r.schedule H β R).Valid}

/-- The first line of p.del.insert. -/
theorem insert_zero (hN : HistoryNormalisation.Stmt) (hI : DelInitialRecovery.Stmt)
    (hG : DelInsertionGeometry.Stmt) (hM : DelMicroscopicInsertion.Stmt)
    (hIm : DelInsertionImage.Stmt) (hS : CompactScheduleLegal.Stmt) :
    ∀ (L : ℕ) (r : Rules 3 L), r.Valid → ∀ (a : ℝ), 0 < a →
    ∀ ψ, InsertionCutoff ψ → ∀ frame, Del.IsFrame frame → ∀ η : ℝ, 0 < η →
    ∃ Dmin : ℝ, 1 ≤ Dmin ∧ ∀ ratio ≥ Dmin,
    ∃ smin : ℝ, 1 ≤ smin ∧ ∀ scale ≥ smin,
    ∃ C H₀ : ℝ, 0 < C ∧ scale^2 ≤ H₀ ∧
    ∀ H ≥ H₀, ∃ β₀ : ℝ, H ≤ β₀ ∧
    ∀ (β : ℝ) (R : ℕ), β₀ ≤ β → a*rBeta 3 β ≤ R →
    ∀ hs : (r.schedule H β R).Valid,
    ∀ D : Chain (r.schedule H β R) hs, r.ChainValid D →
    ∀ K : ReverseKernels (r.schedule H β R) hs false,
      ReverseIdentities D r.φ r.t K →
    letI := (r.schedule H β R).levelNeZero hs false 0
    ∀ f : Config ((r.schedule H β R).LevelSite false 0) 3 → ℂ,
      Measurable f → ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      Jcost (r := r) D ψ ratio scale frame K f 0 ≤
        ENNReal.ofReal (C * Real.exp ((4*Real.pi+η)*β) * Ecost hs f) := by
  intro L r hr a ha ψ hψ frame hf η hη
  have hr' := hr
  obtain ⟨-,hL10,hLd,-,ht,-,-,-,-,-,-,-,-,-,-,-,hC1,-,-,-,-,-,-,-,-,-,hCm,hcD,hcP,-⟩ := hr'
  obtain ⟨D₁,hD₁,hIm⟩ := hIm L r hr ψ hψ frame hf η hη
  obtain ⟨D₂,hD₂,hM⟩ := hM ψ hψ frame hf η hη
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),fun ratio hratio => ?_⟩
  obtain ⟨s₁,hs₁,hIm⟩ := hIm ratio ((le_max_left _ _).trans hratio)
  obtain ⟨s₂,hs₂,hM⟩ := hM ratio ((le_max_right _ _).trans hratio)
  refine ⟨max (max s₁ s₂) 4,(hs₁.trans (le_max_left _ _)).trans (le_max_left _ _),
    fun scale hscale => ?_⟩
  simp only [ge_iff_le,max_le_iff] at hscale hratio
  obtain ⟨⟨hsc1,hsc2⟩,hsc3⟩ := hscale
  obtain ⟨H₁,hH₁,hIm⟩ := hIm scale hsc1
  obtain ⟨C₂,hC₂,hM⟩ := hM scale hsc2
  obtain ⟨v,hv,hv1,hZ⟩ := zero_pair hN hI r.t ht (reserved hr) r.Cmove r.Pmove r.cDrop
    r.cPath hCm hcD hcP
  let ρ := 2*(Nat.ceil (20*ratio*scale)+1)
  obtain ⟨C₁,b₁,hC₁,hb₁,hZ⟩ := hZ ρ
  obtain ⟨Hs,hHs,hS⟩ := hS 3 L le_rfl (le_trans (by norm_num) hL10) hLd a (r.C₁+2) r.t.mesh
    (Nat.ceil (100000*(ratio*scale+r.s₀+1))+1) ha (by linarith)
    ht.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨(C₁+6*C₂*Real.exp (v*(2*ρ)))*(4/v)^2,max H₁ (max b₁ Hs),by positivity,
    hH₁.trans (le_max_left _ _),?_⟩
  intro H hH
  simp only [ge_iff_le,max_le_iff] at hH
  obtain ⟨hH1,hH2,hH3⟩ := hH
  obtain ⟨βs,hβs,hS⟩ := hS H hH3
  refine ⟨βs,hβs,?_⟩
  intro β R hβ hR hs D hD K hK f hf1 hf2
  obtain ⟨hs',hside,hleg⟩ := hS β hβ R hR
  let _ : NeZero ((r.schedule H β R).sideAt false 0) := (r.schedule H β R).levelNeZero hs false 0
  let _ := (r.schedule H β R).levelNeZero hs false 0
  let _ : LinearOrder (InitialLabel ((r.schedule H β R).sideAt false 0)) :=
    (D.initial false).order
  let _ : LinearOrder (InitialLabel ((r.schedule H β R).sideAt false
      ((0 : Fin ((r.schedule H β R).J+1)) : ℕ))) := (D.initial false).order
  have h3 : 3 ≤ (r.schedule H β R).sideAt false 0 :=
    hs.2.2.2.2.2.2.2.2.1 false _ (Nat.zero_le _)
  have hsd : 100000*(ratio*scale+r.s₀+1) < ((r.schedule H β R).sideAt false 0 : ℝ) := by
    have h1 := hside false 0 (Nat.zero_le _)
    have h2 : (Nat.ceil (100000*(ratio*scale+r.s₀+1)) : ℝ)+1 ≤
        ((r.schedule H β R).sideAt false 0 : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (100000*(ratio*scale+r.s₀+1))]
  have hsd' : 100000*(ratio*scale+1) < ((r.schedule H β R).sideAt false 0 : ℝ) := by
    have : (0:ℝ) ≤ r.s₀ := Nat.cast_nonneg _
    linarith
  have hguard := (hD.2.2.2.2.1 false 0).1
  have hH1' : 1 ≤ H := hs.2.2.2.2.1
  have hbj : H ≤ D.b (0 : ℕ) := hD.2.2.2.1.2.2.1 _ (Nat.zero_le _)
  have hb0 : D.b 0 = β := hD.2.2.2.1.1.2.1
  obtain ⟨hRP,hRS,hIS,hdb,hZi⟩ := (hD.1 false).2.1
  have hprob : IsProbabilityMeasure (torusLaw (D.initial false).data.b
      ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) 3) :=
    isProbabilityMeasure_torusLaw (by norm_num) _ _ _
  have hdβ : (D.initial false).data.b = β := hdb
  have hom : (D.laws false).LevelLaw r.t D.b 0 =
      omittedLaw r.t (D.initial false).data.b (initialEnergy (D.initial false).data.b
        fun q => (D.initial false).data.Z ∅ (spinState q)) ∅ := by
    have h1 : (D.laws false).LevelLaw r.t D.b 0 =
        omittedLaw r.t (D.b (0:ℕ)) ((D.laws false).U 0) ∅ := (omitted_empty hguard _ _).symm
    rw [h1,hdb]
    have h2 : D.b (0:ℕ) = (r.schedule H β R).β := hb0
    rw [h2]
    refine omitted_congr r.t _ (fun q hq => ?_) ∅
    rw [((hD.1 false).1.2.1 q hq).2,hZi]
  have hF0 : ∀ q ∈ chart r.t.τ, projected K f 0 q =
      initialTest (D.initial false).data f q := by
    intro q hq
    have h8 := hK.2.2.2.2.1 q hq
    refine Eq.trans ?_ (reverse_initial hN h3 (D.initial false).data hCm hcD hcP hRP hRS hIS
      hf1 hf2 q)
    change ((∫ x, (f x).re ∂K.initial q : ℝ) : ℂ)+
      Complex.I*((∫ x, (f x).im ∂K.initial q : ℝ) : ℂ) = _
    rw [h8]
    rfl
  let F := initialTest (D.initial false).data f
  let μ := torusLaw (D.initial false).data.b
    ((r.schedule H β R).sideAt false 0) ((r.schedule H β R).sideAt false 0) 3
  let μ₀ := (D.laws false).LevelLaw r.t D.b 0
  let M := Real.exp ((4*Real.pi+η)*D.b (0:ℕ))
  have hM1 : 1 ≤ M := Real.one_le_exp (by
    have : 0 ≤ D.b (0:ℕ) := by linarith
    have := Real.pi_pos
    positivity)
  have hchart : ∀ᵐ q ∂μ₀, q ∈ chart r.t.τ := by
    change ∀ᵐ q ∂(D.laws false).LevelLaw r.t D.b 0, q ∈ chart r.t.τ
    rw [hom]
    filter_upwards [omitted_support (t := r.t) (D.initial false).data.b
      (initialEnergy (D.initial false).data.b
        fun q => (D.initial false).data.Z ∅ (spinState q)) ∅] with q hq
    exact hq.1
  let W : (r.schedule H β R).LevelSite false 0 → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (∫ q, complexSiteSq f q x ∂μ)
  have hds : 4 ≤ ratio*scale := by nlinarith [hD₁.trans hratio.1]
  obtain ⟨hbase,hgeo⟩ := hG ψ hψ frame hf ratio scale (hD₁.trans hratio.1) (by linarith) hds
    ((r.schedule H β R).sideAt false 0) hsd'
  have hgeo := hgeo scale (by linarith) le_rfl
  have hW : ∑ x, W x = ENNReal.ofReal (Ecost hs f) := by
    have h := micro_energy (R := (r.schedule H β R).sideAt false 0)
      (β := (D.initial false).data.b) hf2
    simp only [W,μ]
    rw [hdb] at h ⊢
    exact h
  -- one face
  have face : ∀ p : (r.schedule H β R).LevelSite false 0,
      insertionCostOn ψ ratio scale frame (baseSite ratio scale) μ₀ (projected K f 0) {p} ≤
        ENNReal.ofReal ((C₁+6*C₂*Real.exp (v*(2*ρ)))*M) *
          ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist p x))*W x := by
    intro p
    obtain ⟨g1,g2,-⟩ := hgeo p
    let T : Fin 2 → Sph 2 → Config ((r.schedule H β R).LevelSite false 0) 3 →
        Config ((r.schedule H β R).LevelSite false 0) 3 := fun sign w q =>
      insertionMap ψ (ratio*scale) scale frame p (baseSite ratio scale p) w sign q
    have himg := fun w sign => hIm H β R hH1 hs D hD 0 hsd p w sign
    have hone : ∀ sign w, ∫⁻ q in insertionEvent ratio scale p,
        ENNReal.ofReal (‖projected K f 0 (T sign w q)-projected K f 0 q‖^2) ∂μ₀ ≤
        ENNReal.ofReal (C₁*M) * ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist p x))*W x +
        6*∫⁻ q in insertionEvent ratio scale p, ENNReal.ofReal (‖f (T sign w q)-f q‖^2) ∂μ := by
      intro sign w
      obtain ⟨hTm,himg⟩ := himg w sign
      have himg' : ((omittedLaw r.t (D.initial false).data.b
          (initialEnergy (D.initial false).data.b
            fun q => (D.initial false).data.Z ∅ (spinState q)) ∅).restrict
          (insertionEvent ratio scale p)).map (T sign w) ≤ ENNReal.ofReal M •
            omittedLaw r.t (D.initial false).data.b (initialEnergy (D.initial false).data.b
              fun q => (D.initial false).data.Z ∅ (spinState q)) ∅ := by
        rw [← hom]; exact himg
      have hTA : ∀ q x, x ∉ Compact.ball p ρ → T sign w q x = q x := by
        intro q x hx
        refine g2 w sign q x ?_
        by_contra hlt
        refine hx (mem_testSquare_ball (mem_testSquare_of_norm (by linarith) ?_))
        exact (not_le.1 hlt).le.trans (by nlinarith)
      have hTl : ∀ q q', (∀ x ∈ Compact.ball p ρ, q' x = q x) →
          (q' ∈ insertionEvent ratio scale p ↔ q ∈ insertionEvent ratio scale p) ∧
          ∀ x ∈ Compact.ball p ρ, T sign w q' x = T sign w q x := by
        intro q q' h
        refine ⟨event_local fun x hx => h x (mem_testSquare_ball hx),fun x hx => ?_⟩
        exact insertion_local ψ _ _ frame p _ w sign (h _ (mem_testSquare_ball
          (mem_testSquare_of_norm (by linarith) (hbase p).2))) (h x hx)
      have h9 := (hZ _ h3 hguard (D.initial false).data
        (by rw [hdβ]; exact hH2.trans (hbj.trans hb0.le)) hRP hRS hIS hprob p (T sign w)
        (insertionEvent ratio scale p) M hM1 hTm (event_measurable _ _ _) hTA hTl himg'
        f hf1 hf2).2
      refine le_trans (le_of_eq ?_) h9
      refine Eq.trans ?_ (congrArg (fun m => ∫⁻ q in insertionEvent ratio scale p,
        ENNReal.ofReal (‖initialTest (D.initial false).data f (T sign w q)-
          initialTest (D.initial false).data f q‖^2) ∂m) hom)
      refine lintegral_congr_ae ?_
      have a1 : ∀ᵐ q ∂μ₀.restrict (insertionEvent ratio scale p),
          T sign w q ∈ chart r.t.τ :=
        ae_of_ae_map hTm.aemeasurable (ae_mono himg (Measure.ae_smul_measure hchart _))
      filter_upwards [a1,ae_restrict_of_ae hchart] with q b1 b2
      rw [hF0 _ b1,hF0 _ b2]
    have hsf : SFinite μ₀ := by
      change SFinite ((D.laws false).LevelLaw r.t D.b 0)
      rw [hom]; exact omitted_sfinite
    have hPm : Measurable (projected K f 0) := by
      have := hK.1
      have h1 : Measurable fun q => ∫ x, (f x).re ∂K.initial q :=
        ((Complex.measurable_re.comp hf1).stronglyMeasurable.integral_kernel).measurable
      have h2 : Measurable fun q => ∫ x, (f x).im ∂K.initial q :=
        ((Complex.measurable_im.comp hf1).stronglyMeasurable.integral_kernel).measurable
      exact (Complex.measurable_ofReal.comp h1).add
        ((Complex.measurable_ofReal.comp h2).const_mul Complex.I)
    have := isProbabilityMeasure_sphUnif (n := 2) (by norm_num)
    have hTj : Measurable (fun z : Config ((r.schedule H β R).LevelSite false 0) 3 ×
        Sph 2 × Fin 2 => T z.2.2 z.2.1 z.1) := g1
    have hmic := hM _ hsd' (D.initial false).data.b
      (by rw [hdβ]; linarith [hb0.symm.le,hb0.le]) f hf1 hf2 p
    have hsub : testSquare ratio scale p ⊆ Compact.ball p ρ := fun x hx =>
      mem_testSquare_ball hx
    refine (cost_swap T (fun _ _ _ => rfl) hTj μ₀ hsf hPm).le.trans ?_
    refine (average_le (sphUnif 2) (c := 6) (by norm_num) hone).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_right ((cost_swap T (fun _ _ _ => rfl) hTj μ
      (sfinite_of_probability hprob) hf1).symm.le.trans (hmic.trans (mul_le_mul_right
      (ball_weight hprob hf2 hv p ρ _ hsub) _))) _)).trans (le_of_eq ?_)
    rw [show (4*Real.pi+η)*(D.initial false).data.b = (4*Real.pi+η)*D.b (0:ℕ) by
      rw [hdβ]; congr 1; exact hb0.symm]
    exact collect_constants hC₁.le hC₂.le (Real.exp_pos _).le (by linarith) _
  have hJ : Jcost (r := r) D ψ ratio scale frame K f 0 =
      ∑ p, insertionCostOn ψ ratio scale frame (baseSite ratio scale) μ₀ (projected K f 0) {p} :=
    cost_sum μ₀ (projected K f 0)
  rw [hJ]
  refine (Finset.sum_le_sum fun p _ => face p).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (weight_overlap (fun p => p) Function.injective_id hv hv1 W) _).trans
    (le_of_eq ?_)
  rw [hW,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [M]
  rw [show D.b (0:ℕ) = β from hb0]
  ring

end SigmaModel.DelInsertion
