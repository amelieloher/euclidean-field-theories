module

public import SigmaModel.Statements.Grad.Projection
import SigmaModel.Proofs.Grad.HistoryCoupling.Compare
import SigmaModel.Proofs.Grad.HistoryCoupling.Joint
import SigmaModel.Proofs.Hist.BirthRates.Closed.HistoryWordSum
import SigmaModel.Proofs.Hist.BirthRates.Rates
import SigmaModel.Proofs.Hist.Moments.Proof

/-!
# `GradHistoryCoupling` (P2:L3553–3569, Step 2 of the proof of `t.grad.project`)

The history is drawn from `π_r` at `r = (q, V)`, where `q` is the compact spin of the coupling of
`l.grad.lift`. The change of the velocity under the undo map is `GradHistoryBlock`
(P2:L3531–3551), a spin moves with probability at most the first history moment, and the two values
of the metric are compared before any pairing with the gradient.

`GradHistoryCoupling.proof_of` takes `GradHistoryBlock.Stmt` as its only hypothesis.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Grad SigmaModel.Stiff SigmaModel.Hist
open scoped ENNReal NNReal

namespace SigmaModel

open GradHistoryCoupling

/-- P2:L3553–3569, from `GradHistoryBlock` (P2:L3531–3551). -/
theorem GradHistoryCoupling.proof_of (blk : GradHistoryBlock.Stmt) :
    GradHistoryCoupling.Stmt := by
  intro d L hd _ C α c₀ cPath a B c aW BW Kvel hC hα hc₀ hcP ha hB hc haW hBW hK P sStar
  obtain ⟨B₁, c₁, b₁, hB₁, hc₁, _, Hblk⟩ := blk (d+1) (by omega) C α c₀ cPath (α/16) hC hα
    hc₀ hcP (by positivity) le_rfl P sStar
  have hMom : HistoryMoments.Stmt :=
    HistoryMoments.proof_of HistoryWordSum.proof HistoryBirthRates.proof
  obtain ⟨B₂, c₂, b₂, hB₂, hc₂, _, Hmom⟩ :=
    hMom (d+1) (by omega) α hα C P c₀ cPath sStar hC hc₀ hcP 1 le_rfl
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  set A₁ := Real.sqrt (B₁ * (4 * B^2 * C + 1)) + B with hA₁
  set A₂ := 2 * Real.sqrt B₂ + B with hA₂
  set Λ := BW * expSum aW + BW + 49 with hΛ
  set S := C * expSum a ^ 2 with hS
  set B₃ := (4 * Kvel + 3000) * ((2 * A₁ * (A₁ + 2 * B) + 2 * B^2 * A₂) * (2 * Λ * S)) with hB₃
  have hA₁0 : 0 ≤ A₁ := add_nonneg (Real.sqrt_nonneg _) hB.le
  have hA₂0 : 0 ≤ A₂ := add_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hB.le
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ expSum aW := sq_nonneg _
    positivity
  have hS0 : 0 ≤ S := mul_nonneg hC0 (sq_nonneg _)
  have hK0 : 0 ≤ Kvel := by linarith
  have hB₃0 : 0 ≤ B₃ := by positivity
  set c' := min (c₁/2) (min (c₂/2) c) with hc'
  have hc'0 : 0 < c' := lt_min (half_pos hc₁) (lt_min (half_pos hc₂) hc)
  refine ⟨A₁ + A₂ + B₃ + 1, c', max (max b₁ b₂) 1, by linarith, hc'0, le_max_right _ _, ?_⟩
  intro g _ D h θ alloc _ hb hin W hW V _ w hw E hE u _ _ ν hν joint X Y v
  obtain ⟨hleg, _, _, _, hDb, _, hcg, _, hprops, hsmooth, hinc, _, hobs, _⟩ := hin
  obtain ⟨hprob, hfst, hqmap, htan, hmom, _⟩ := hν
  obtain ⟨hblock, hobsBlock, _, hchart, _⟩ := hobs
  have hR : 3 ≤ g.coarse := hleg.1
  have hbD1 : 1 ≤ D.b := (le_max_right _ _).trans hb
  have hbD0 : 0 ≤ D.b := zero_le_one.trans hbD1
  have hbh₁ : b₁ ≤ h.b := hDb ▸ (le_max_left _ _).trans ((le_max_left _ _).trans hb)
  have hbh₂ : b₂ ≤ h.b := hDb ▸ (le_max_right _ _).trans ((le_max_left _ _).trans hb)
  have hτ : 0 < D.tests.τ := hcg.1.2.2.2.2.1
  have hτ1 : D.tests.τ < 1 := hcg.1.2.2.2.2.2.1
  -- the rates
  set ε := Real.exp (-c' * D.b) with hε
  have hε0 : 0 ≤ ε := (Real.exp_pos _).le
  have hexp : ∀ e : ℝ, c' ≤ e → Real.exp (-e * D.b) ≤ ε := fun e he => by
    rw [hε, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_right (neg_le_neg he) hbD0
  have hε1 : ε ≤ 1 := by
    rw [hε, Real.exp_le_one_iff]
    nlinarith
  have he₁ : Real.exp (-c₁ * D.b / 2) ≤ ε := by
    rw [show -c₁ * D.b / 2 = -(c₁/2) * D.b by ring]
    exact hexp _ (min_le_left _ _)
  have he₂ : Real.exp (-c₂ * D.b / 2) ≤ ε := by
    rw [show -c₂ * D.b / 2 = -(c₂/2) * D.b by ring]
    exact hexp _ ((min_le_right _ _).trans (min_le_left _ _))
  have he : Real.exp (-c * D.b) ≤ ε := hexp _ ((min_le_right _ _).trans (min_le_right _ _))
  have he1 : Real.exp (-c * D.b) ≤ 1 := he.trans hε1
  -- the joint law
  obtain ⟨κ, hsf, hκ, hbind, hum, hlaw⟩ :=
    exists_historyKernel h hd hC hc₀ hcP hR hprops hsmooth V
  have : IsProbabilityMeasure ν := hprob
  have hjoint : joint = ν.compProd κ := hbind ν inferInstance
  have hrchart : ∀ᵐ z ∂ν, (z.2.1, V) ∈ h.chart := by
    have h1 := ae_chart D V
    rw [← hqmap] at h1
    have hm : Measurable fun z : EuclidCoords g.X d × SpinVelocity g d => z.2.1 :=
      measurable_fst.comp measurable_snd
    filter_upwards [ae_of_ae_map hm.aemeasurable h1] with z hz
    rw [hchart]
    exact hz
  obtain ⟨hmp, hjp⟩ := measurePreserving_history h V ν κ hκ hrchart fun r hr => (hlaw r hr).1
  have hrm : Measurable fun z : EuclidCoords g.X d × SpinVelocity g d => (z.2.1, V) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_const
  have hXm : Measurable X := hum.comp ((hrm.comp measurable_fst).prodMk measurable_snd)
  have hYm : Measurable Y := measurable_historyVelocity h hsmooth hum V w
  -- the regular side
  obtain ⟨qs, hqsm, hqs, hnormq⟩ := exists_regularConfig D hτ hτ1 V E hE
  set μ := euclidLaw D.b (D.W V E) with hμ
  have hmpμ : MeasurePreserving (fun z : EuclidCoords g.X d × SpinVelocity g d => z.1) ν μ :=
    ⟨measurable_fst, hfst⟩
  have : IsProbabilityMeasure μ := by
    rw [← hfst]
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 hprob
  have hmpJ : MeasurePreserving (fun z : (EuclidCoords g.X d × SpinVelocity g d) ×
      h.Collection => z.1.1) (ν.compProd κ) μ := hmpμ.comp hmp
  set lv := liftVelocity D V E w u with hlv
  set H := fun x => D.H a w x with hHdef
  have hH0 : ∀ x, 0 ≤ H x := fun x =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hv4 : ∀ x, MemLp (fun y => lv y x) 4 μ := fun x => (hmom x).2.2.2.1
  have hv4b : ∀ x, euclidLp μ 4 (fun y => lv y x) ≤ B * H x := fun x => (hmom x).2.2.2.2.2.2
  -- the velocities of the coupling
  have hvcm : ∀ x, MemLp (fun z => z.2.2 x) 2 ν := fun x => (hmom x).1
  have hvcv : ∀ x, euclidLp ν 2 (fun z => z.2.2 x - lv z.1 x) ≤
      B * Real.exp (-c * D.b) * H x := fun x => (hmom x).2.2.2.2.2.1
  have hvcb : ∀ x, euclidLp ν 2 (fun z => z.2.2 x) ≤ 2 * B * H x := by
    intro x
    have h0 := memLp_two_of_four (hv4 x) (hv4b x)
    have h1 := memLp_two_comp hmpμ h0.1
    have h2 := (memLp_two_add (hmom x).2.2.1 h1.1 (hvcv x) (h1.2.le.trans h0.2)).2
    simp only [sub_add_cancel] at h2
    have h3 : B * Real.exp (-c * D.b) * H x ≤ B * H x :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hB.le he1) (hH0 x)
    linarith
  -- the change of velocity under the undo map and the moving spins
  have hzero : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension fun _ : Config g.X (d+1) =>
      (0 : ℂ)) (ambientChart (Prod.fst '' h.chart)) := by
    refine (contDiffOn_const (c := (0 : ℂ))).congr fun v hv => ?_
    classical
    rw [normalizedExtension, dite_eq_left hv.1]
  have hblock' := velocity_change h D hprops hC0 hblock hobsBlock V w hw ν κ hκ hrchart htan
    (b := D.b) (a := a) (B := B) (c₁ := c₁) hDb hB₁
    (fun r hr => (Hblk g.coarse hR g.X g.Y g.TestLabel h hbh₁ hprops hsmooth hinc
      (fun _ => 0) measurable_const hzero r hr).2.2.1) hvcm hvcb hYm
  have hspin := spin_change h hprops V ν κ hκ hrchart hum hlaw (b := D.b) (c₂ := c₂) hDb hB₂
    (fun r hr o => Hmom g.coarse hR g.X g.Y g.TestLabel h hbh₂ hprops hsmooth hinc ∅
      MeasurableSet.empty r hr o)
  -- the differences to the regular side
  have hdv : ∀ x, MemLp (fun z => Y z x - lv z.1.1 x) 2 (ν.compProd κ) ∧
      euclidLp (ν.compProd κ) 2 (fun z => Y z x - lv z.1.1 x) ≤ A₁ * ε * H x := by
    intro x
    have h1 := hblock' x
    have h2 := memLp_two_comp hmp (hmom x).2.2.1
    have h4 := h1.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he₁ (Real.sqrt_nonneg _)) (hH0 x))
    have h5 := (h2.2.le.trans (hvcv x)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he hB.le) (hH0 x))
    have h6 := memLp_two_add h1.1 h2.1 h4 h5
    simp only [sub_add_sub_cancel] at h6
    exact ⟨h6.1, h6.2.trans (le_of_eq (by rw [hA₁]; ring))⟩
  have hdq : ∀ x, MemLp (fun z => (X z x : Amb (d+1)) - (qs z.1.1 x : Amb (d+1))) 2
      (ν.compProd κ) ∧ euclidLp (ν.compProd κ) 2
        (fun z => (X z x : Amb (d+1)) - (qs z.1.1 x : Amb (d+1))) ≤ A₂ * ε := by
    intro x
    have h1 := hspin x
    have h2 := memLp_two_comp hmp (hmom x).2.1
    have h3 : euclidLp ν 2 (fun z => (z.2.1 x : Amb (d+1)) - D.q V E z.1 x) ≤
        B * Real.exp (-c * D.b) := (hmom x).2.2.2.2.1
    have h4 := h1.2.trans (mul_le_mul_of_nonneg_left he₂
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg B₂)))
    have h5 := (h2.2.le.trans h3).trans (mul_le_mul_of_nonneg_left he hB.le)
    have h6 := memLp_two_add h1.1 h2.1 h4 h5
    simp only [sub_add_sub_cancel, ← hqs] at h6
    exact ⟨h6.1, h6.2.trans (le_of_eq (by rw [hA₂]; ring))⟩
  -- the metric
  have hsumH : ∑ x, H x ^ 2 ≤ S * countSq w := by
    refine sum_envelope_sq_le g.index hC0 ha (fun o => ?_) w
    refine le_trans (Nat.cast_le.2 ?_) (hprops.blockSize o)
    refine Finset.card_le_card_of_injOn Sum.inl (fun x hx => ?_) Sum.inl_injective.injOn
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    change h.block x = o
    rw [hblock]
    exact (Finset.mem_filter.1 hx).2
  have hmain := integral_metric_coupled_le (ν.compProd κ) μ (fun z => z.1.1) hmpJ hK0 haW
    hBW.le W hW X qs Y lv hXm.aestronglyMeasurable hqsm.aestronglyMeasurable
    hYm.aestronglyMeasurable H hH0 hsumH hA₁0 hA₂0 hB.le hε0 hε1 hv4 hv4b hdv hdq
  have hRHS : ∫ y, Grad.metric Kvel W (qs y) (lv y) ∂μ =
      ∫ y, normalizedExtension (fun q => Grad.metric Kvel W q (lv y)) (D.q V E y) ∂μ :=
    integral_congr_ae (.of_forall fun y =>
      (hnormq (fun q => Grad.metric Kvel W q (lv y)) y).symm)
  -- the conclusions
  have hB1 : A₁ ≤ A₁ + A₂ + B₃ + 1 := by linarith
  have hB2 : A₂ ≤ A₁ + A₂ + B₃ + 1 := by linarith
  have hB3' : B₃ ≤ A₁ + A₂ + B₃ + 1 := by linarith
  rw [hjoint]
  refine ⟨hjp, hXm, hYm.aemeasurable,
    .of_forall fun z => tangent_undoVelocity hsmooth (z.1.2.1, V) z.2 _,
    fun x => ?_, hmain.1, ?_⟩
  · have h1 := (hdq x).2
    simp only [hqs] at h1
    refine ⟨(hdv x).1, (hdv x).2.trans ?_, h1.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1 hε0) (hH0 x)
    · exact mul_le_mul_of_nonneg_right hB2 hε0
  · refine hmain.2.trans (add_le_add hRHS.le ?_)
    have hw0 : 0 ≤ countSq w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (4 * Kvel + 3000) * ((2 * A₁ * (A₁ + 2 * B) + 2 * B^2 * A₂) *
        (2 * Λ * (S * countSq w))) * ε = B₃ * ε * countSq w := by
      rw [hB₃]
      ring
    exact h2.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3' hε0) hw0)

end SigmaModel
