module

public import SigmaModel.Proofs.Del.DiskChange.Comparison
import SigmaModel.Proofs.Ends.ChordSearch.TorusExpSum

/-!
# Assembly of p.del.disk
The comparison at the microscopic level from the named statements. P2:L4529-4532.
-/

@[expose] public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad SigmaModel.Del
open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

namespace SigmaModel.DelDiskChange

theorem siteDist_comm' {R : ℕ} (x y : Site R R) : siteDist x y = siteDist y x := by
  unfold siteDist
  rw [← neg_sub y.1,← neg_sub y.2,ZMod.natAbs_valMinAbs_neg,ZMod.natAbs_valMinAbs_neg]

theorem micro_pair (hN : HistoryNormalisation.Stmt) (hI : DelInitialRecovery.Stmt)
    (hJ : JoinLattice.Stmt) (hE : DelMicroscopicPathEnvelope.Stmt)
    (hB : DelMicroscopicBalls.Stmt) (t : Tests) (ht : t.Valid)
    (hpen : ∀ s ≥ t.ε, 0 < t.B t.δ s)
    (C : ℝ) (P : ℕ) (c₀ cPath : ℝ) (hC : 1 ≤ C) (hc : 0 < c₀) (hcP : 0 < cPath) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ ∀ eps : ℝ, 0 < eps → ∀ radius : ℕ,
    ∃ (C' b₀ : ℝ) (Rmin : ℕ), 0 < C' ∧ 1 ≤ b₀ ∧
    ∀ R : ℕ, 3 ≤ R → Rmin ≤ R → ∀ [NeZero R] [LinearOrder (InitialLabel R)],
      CutoffGuards (R := R) (n := 3) t →
    ∀ d : NoNoise R 3 (InitialLabel R), b₀ ≤ d.b →
      RuleProperties d C P c₀ cPath → RuleSmooth d C P → InitialStep d t →
    IsProbabilityMeasure (torusLaw d.b R R 3) →
    ∀ (o : Site R R) (ν : Measure (Spins R 3 × Spins R 3)) (E E' : Finset (Site R R)),
      let U := initialEnergy d.b (fun q => d.Z ∅ (spinState q))
      (∀ᵐ z ∂ν, agreesOff (Compact.ball o radius) z.1 z.2) →
      ν.map Prod.fst ≤ omittedLaw t d.b U E → ν.map Prod.snd ≤ omittedLaw t d.b U E' →
    ∀ f : Spins R 3 → ℂ, Measurable f →
      ContDiffOn ℝ ∞ (normalizedExtension f) (ambientChart Set.univ) →
      pairCost (initialTest d f) ν ≤ ENNReal.ofReal (C'*Real.exp (7*eps*d.b)) *
        ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist o x)) *
          ENNReal.ofReal (∫ q, complexSiteSq f q x ∂torusLaw d.b R R 3) := by
  obtain ⟨u₀,cr,hu₀,hcr,hI⟩ := hI 3 le_rfl t ht hpen C P c₀ cPath hC hc hcP
  let v := min u₀ (1/2)
  have hv : 0 < v := lt_min hu₀ (by norm_num)
  refine ⟨v,hv,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro eps heps radius
  obtain ⟨CP,b₀,hCP,hb₀,hI⟩ := hI v hv (min_le_left _ _) radius
  obtain ⟨R₁,len,hR₁,hlen,hJ⟩ := hJ radius eps heps
  obtain ⟨Bm,hBm,hB⟩ := hB eps (len+1) R₁ heps (by linarith)
  refine ⟨6*CP+6*Bm*Real.exp (v*(2*R₁)),b₀,2*R₁+3,by positivity,hb₀,?_⟩
  intro R hR hR' _ _ hg d hd hRP hRS hIS hprob o ν E E' U hag hν1 hν2 f hf1 hf2
  have hb1 : 1 ≤ d.b := hb₀.trans hd
  obtain ⟨κ,hκM,hκ1,hκ2,hκ3,hκ4⟩ := hI R hR hg d hd hRP hRS hIS o
  obtain ⟨K₀,hK₀s,hK₀,hund,hprobπ⟩ := history_kernel hN hR d hC hc hcP hRP hRS
  obtain ⟨S,hS,hS1,hS2⟩ := hE R (Compact.ball o R₁) eps len heps hlen
  obtain ⟨K,hK0,hK⟩ := bounded_smooth hf2
  set μ := torusLaw d.b R R 3 with hμ
  have hfin : ∀ E, IsFiniteMeasure (omittedLaw t d.b U E) := by
    intro E
    refine ⟨?_⟩
    have h := hκ3 E Set.univ MeasurableSet.univ
    simp only [Set.mem_univ,Set.ofPred_true,measure_univ,lintegral_one] at h
    exact h.trans_lt (by norm_num)
  have := hfin E
  have := hfin E'
  have hνfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    have h := hν1 Set.univ
    rw [Measure.map_apply measurable_fst MeasurableSet.univ] at h
    exact h.trans_lt (measure_lt_top _ _)
  have hsupp : ∀ E, ∀ᵐ q ∂omittedLaw t d.b U E, Ecut t.rate q < 8*t.T := fun E => by
    filter_upwards [omitted_support (t := t) d.b U E] with q hq
    exact hq.2
  have hpair : ∀ᵐ z ∂ν, Ecut t.rate z.1 < 8*t.T ∧ Ecut t.rate z.2 < 8*t.T := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (ae_mono hν1 (hsupp E))
    have h2 := ae_of_ae_map measurable_snd.aemeasurable (ae_mono hν2 (hsupp E'))
    filter_upwards [h1,h2] with z hz1 hz2
    exact ⟨hz1,hz2⟩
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
  have hFb : ∀ q, ‖initialTest d f q‖ ≤ K := by
    intro q
    have h1 : spinState q ∈ d.chart := by rw [hIS.2.2.1]; trivial
    have := hprobπ _ h1
    rw [hFeq,hK₀]
    refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun γ =>
      hK (restored d q γ))).trans ?_
    simp
  let W : Site R R → ℝ := fun x => Real.exp (-v*siteDist o x)*∫ q, complexSiteSq f q x ∂μ
  have hW : ∀ x, 0 ≤ W x := fun x => mul_nonneg (Real.exp_pos _).le
    (integral_nonneg fun q => siteSq_nonneg f q x)
  have hsum : ∑ x, ENNReal.ofReal (Real.exp (-v*siteDist o x)) *
      ENNReal.ofReal (∫ q, complexSiteSq f q x ∂μ) = ENNReal.ofReal (∑ x, W x) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hW x]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  obtain ⟨Θ,hΘ1,hΘ2,hΘS,hΘ⟩ := recovered_pair κ (fun q γ => restored d q γ) hρ f
    (initialTest d f) hf1 hK ν (μ₁ := μ) (μ₂ := μ) hν1 hν2 hFm.aemeasurable hFm.aemeasurable
    (Filter.Eventually.of_forall hFb) (Filter.Eventually.of_forall hFb)
    (by filter_upwards [hpair,hag] with z hz1 hz2
        exact (hκ2 z.1 z.2 hz1.1 hz1.2 hz2).1) S hS
    (by filter_upwards [hpair,hag] with z hz1 hz2
        filter_upwards [(hκ2 z.1 z.2 hz1.1 hz1.2 hz2).2] with γ hγ
        refine hS1 _ _ ?_
        exact hJ R (Or.inr hR') o Finset.univ (Finset.subset_univ _) _ _ hγ)
    (hκ3 E) (hκ3 E') (hκ4 E f hf1 hf2) (hκ4 E' f hf1 hf2)
  have hballs : pairCost f Θ ≤ ENNReal.ofReal 2 *
      (ENNReal.ofReal (Bm*Real.exp (7*eps*d.b)) *
        ENNReal.ofReal (Real.exp (v*(2*R₁))*∑ x, W x)) := by
    refine pairCost_scaled f (by norm_num) hΘ1 hΘ2 hΘS fun p hp1 hp2 hpS => ?_
    refine (hB R hR d.b hb1 o p hp1 hp2 ⟨S,hS,hpS,hS2⟩ f hf1 hf2).trans ?_
    refine mul_le_mul_right ?_ _
    have hint : ∀ x, Integrable (fun q => complexSiteSq f q x) μ := fun x => by
      have h := (siteSq_continuous hf2 x).continuousOn (s := Set.univ)
      obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h
      exact Integrable.of_bound (siteSq_continuous hf2 x).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun q => hM q (Set.mem_univ q))
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun x _ => hint x)
      (Filter.Eventually.of_forall fun q => Finset.sum_nonneg fun x _ => siteSq_nonneg f q x),
      integral_finsetSum _ fun x _ => hint x]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (Compact.ball o R₁)) fun x _ _ =>
        mul_nonneg (Real.exp_pos _).le (hW x))
    have h1 : siteDist o x ≤ 2*R₁ := by
      rw [siteDist_comm']
      exact dist_of_mem_ball hx
    have h2 : (1:ℝ) ≤ Real.exp (v*(2*R₁))*Real.exp (-v*siteDist o x) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h3 : ((siteDist o x : ℕ) : ℝ) ≤ 2*R₁ := by exact_mod_cast h1
      nlinarith
    have h4 : 0 ≤ ∫ q, complexSiteSq f q x ∂μ := integral_nonneg fun q => siteSq_nonneg f q x
    simp only [W]
    rw [← mul_assoc]
    nlinarith
  refine hΘ.trans ?_
  rw [hsum]
  have hWs : 0 ≤ ∑ x, W x := Finset.sum_nonneg fun x _ => hW x
  have e1 : 1 ≤ Real.exp (7*eps*d.b) := Real.one_le_exp (by positivity)
  have e2 : Real.exp (-cr*d.b) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hbias : ENNReal.ofReal (CP*Real.exp (-cr*d.b)*∑ x, W x) ≤
      ENNReal.ofReal (CP*Real.exp (7*eps*d.b)*∑ x, W x) := by
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hWs)
    exact mul_le_mul_of_nonneg_left (e2.trans e1) hCP.le
  calc _ ≤ 3*(ENNReal.ofReal (CP*Real.exp (7*eps*d.b)*∑ x, W x)+ENNReal.ofReal 2 *
      (ENNReal.ofReal (Bm*Real.exp (7*eps*d.b)) *
        ENNReal.ofReal (Real.exp (v*(2*R₁))*∑ x, W x))+
          ENNReal.ofReal (CP*Real.exp (7*eps*d.b)*∑ x, W x)) :=
        mul_le_mul_right (add_le_add (add_le_add hbias hballs) hbias) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end SigmaModel.DelDiskChange
