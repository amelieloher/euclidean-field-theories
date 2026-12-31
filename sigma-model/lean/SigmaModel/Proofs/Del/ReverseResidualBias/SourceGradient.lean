module

public import SigmaModel.Proofs.Del.ReverseResidualBias.SourceDensity
public import SigmaModel.Proofs.Del.ReverseResidualBias.CutoffDerivative
public import SigmaModel.Proofs.Hist.LocalAgreement.Absence
public import SigmaModel.Proofs.Del.ReverseResidualBias.AvoidanceFine
public import SigmaModel.Proofs.Grad.ProjectionVariance.History

/-!
# Differentiating the source history average

P2:L3825–3835. The source average is the empty-history cutoff times the
probability of avoiding the cutoff region, divided by the restriction mass.
-/

public section

open MeasureTheory
open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff SigmaModel.Grad
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

variable {g : Grid} [LinearOrder g.TestLabel]

open HistoryLogIncrement (absence)
open HistoryLocalAgreement (meeting meetingWords)

/-- Factor the source cutoff into its empty-history cutoff and the avoidance indicator. -/
theorem source_cut_eq_mul_absence (p : StepData g.X g.Y g.Y g.TestLabel 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) (v : ℝ)
    (q : Config g.X 3) (γ : p.Collection) :
    DelJointCut p F S χ v (q,γ) =
      DelJointCut p F S χ v (q,Hist.empty) * absence p F γ := by
  classical
  have hno : (∀ w ∈ memberList γ, Disjoint w.sites F) ↔ γ ∉ meeting p F := by
    constructor
    · intro h
      rintro ⟨j,hj⟩
      cases he : γ j with
      | inl u => simp [he] at hj
      | inr w =>
        have hw := h w ((HistoryLocalAgreement.mem_memberList_iff p γ w).mpr ⟨j,he⟩)
        have hn : (w.sites ∩ F).Nonempty := by simpa [he, meetingWords] using hj
        rw [Finset.disjoint_iff_inter_eq_empty.mp hw] at hn
        exact Finset.not_nonempty_empty hn
    · intro h w hw
      by_contra! hn
      obtain ⟨j,hj⟩ := (HistoryLocalAgreement.mem_memberList_iff p γ w).mp hw
      apply h
      refine ⟨j,?_⟩
      rw [hj]
      exact Finset.nonempty_iff_ne_empty.mpr (mt Finset.disjoint_iff_inter_eq_empty.mpr hn)
  have h0 : memberList (Hist.empty : p.Collection) = [] := by
    have hm : members (Hist.empty : p.Collection) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun j _ => by simp [Hist.empty]
    simp [memberList, hm]
  unfold DelJointCut absence
  by_cases h : γ ∉ meeting p F
  · rw [ite_eq_left (hno.mpr h), Set.indicator_of_mem h, mul_one]
    simp only [h0, List.not_mem_nil, false_implies, implies_true, ite_true]
  · rw [ite_eq_right (mt hno.mp h), Set.indicator_of_notMem h, mul_zero]

/-- A cutoff jet bound and a localized avoidance jet bound give the localized jet
bound on the source density. -/
theorem source_mean_jet_le (D : ConditionalData g 2)
    (p : StepData g.X g.Y g.Y g.TestLabel 3) (V : Config g.Y 3)
    (F : Finset g.Y) (S : Config g.X 3) (χ : PassProfile (1/2) 1) {v : ℝ} (hv : 0 < v)
    (o : g.Y) (radius : ℕ) (hF : ∀ y ∈ F, siteDist o y ≤ radius)
    (hZ : 1 / 2 ≤ ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V)
    {τ : ℝ} (hprob : ∀ q ∈ chart τ, IsProbabilityMeasure (p.π ∅ (q,V)))
    {ρ C₁ C₂ : ℝ} (hρ : 0 ≤ ρ) (hC₁ : 0 ≤ C₁)
    (hcut : ∀ (q : Config g.X 3) (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (fun u => DelJointCut p F S χ v (u,Hist.empty)) q ![x] ![w]| ≤
        if g.index x ∈ F then C₁ else 0)
    (hab : ContDiffOn ℝ (⊤ : ℕ∞)
      (normalizedExtension (fun q => ∫ γ, absence p F γ ∂p.π ∅ (q,V))) (ambientChart (chart τ)))
    (habJet : ∀ q ∈ chart τ, ∀ (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (fun u => ∫ γ, absence p F γ ∂p.π ∅ (u,V)) q ![x] ![w]| ≤
        C₂ * Real.exp (-ρ * siteDist o (g.index x))) :
    ∀ q ∈ chart τ, ∀ (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
      |jet (fun q => ∫ γ, DelSourceDensity D p V F S χ v (q,γ) ∂p.π ∅ (q,V)) q ![x] ![w]| ≤
        2 * (C₁ * Real.exp (ρ * radius) + C₂) * Real.exp (-ρ * siteDist o (g.index x)) := by
  intro q hq x w hw
  let Q (q : Config g.X 3) := DelJointCut p F S χ v (q,Hist.empty)
  let P (q : Config g.X 3) := ∫ γ, absence p F γ ∂p.π ∅ (q,V)
  let Z := ∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V
  let c := Bg.ambientConfig q
  let w₁ : g.X → Amb 3 := Pi.single x w
  have hQ : |Q q| ≤ 1 := by
    unfold Q DelJointCut
    split
    · rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ => (χ.bounds _).1)]
      exact Finset.prod_le_one₀ (fun _ _ => (χ.bounds _).1) (fun _ _ => (χ.bounds _).2)
    · simp
  have hP : |P q| ≤ 1 := by
    have := hprob q hq
    have ht : ∀ᵐ γ ∂p.π ∅ (q,V), ‖absence p F γ‖ ≤ 1 :=
      .of_forall fun γ => by simpa only [Real.norm_eq_abs] using
        HistoryLogIncrement.absence_bound p F γ
    rw [← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const ht
  have hne : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  have hfactor (q : Config g.X 3) :
      (∫ γ, DelSourceDensity D p V F S χ v (q,γ) ∂p.π ∅ (q,V)) = Q q * P q / Z := by
    unfold DelSourceDensity P
    rw [← integral_const_mul, ← integral_div]
    exact integral_congr_ae (.of_forall fun γ =>
      congrArg (fun y : ℝ => y / Z) (source_cut_eq_mul_absence p F S χ v q γ))
  have hdiffQ : DifferentiableAt ℝ (normalizedExtension Q) c :=
    ((smooth_empty_cut p F S χ hv).contDiffAt
      ((CompactLocalCentres.isOpen_ambientChart _ isOpen_univ).mem_nhds
        (CompactLocalCentres.ambientChart_coe _ q trivial))).differentiableAt (by simp)
  have hdiffP : DifferentiableAt ℝ (normalizedExtension P) c := (hab.contDiffAt
    ((CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart _)).mem_nhds
      (CompactLocalCentres.ambientChart_coe _ q hq))).differentiableAt (by simp)
  have he : normalizedExtension (fun q =>
      ∫ γ, DelSourceDensity D p V F S χ v (q,γ) ∂p.π ∅ (q,V)) =
        fun y => normalizedExtension Q y * normalizedExtension P y / Z := by
    funext y
    unfold normalizedExtension
    by_cases hy : ∀ x, y x ≠ 0
    · simpa only [dite_eq_left hy] using hfactor (fun x => unitSpin (y x) (hy x))
    · simp only [dite_eq_right hy, mul_zero, zero_div]
  have hmul := (hdiffQ.hasFDerivAt.mul hdiffP.hasFDerivAt).mul_const Z⁻¹
  have hd := hmul.fderiv
  unfold jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change |fderiv ℝ _ c w₁| ≤ _
  rw [he]
  simp only [div_eq_mul_inv]
  change |fderiv ℝ (fun y => (normalizedExtension Q * normalizedExtension P) y * Z⁻¹) c w₁| ≤ _
  rw [hd]
  simp only [smul_apply, add_apply, smul_eq_mul]
  have hQcoe : normalizedExtension Q c = Q q := CompactLocalCentres.normalizedExtension_coe Q q
  have hPcoe : normalizedExtension P c = P q := CompactLocalCentres.normalizedExtension_coe P q
  rw [hQcoe, hPcoe]
  have hcov (a : Config g.X 3 → ℝ) : fderiv ℝ (normalizedExtension a) c w₁ =
      jet a q ![x] ![w] := by
    unfold jet
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
    rfl
  rw [hcov Q, hcov P]
  have hcl : |jet Q q ![x] ![w]| ≤ C₁ * Real.exp (ρ * radius) *
      Real.exp (-ρ * siteDist o (g.index x)) := by
    refine (hcut q x w hw).trans ?_
    by_cases hx : g.index x ∈ F
    · have hx' : (siteDist o (g.index x) : ℝ) ≤ radius := by exact_mod_cast hF _ hx
      rw [ite_eq_left hx, mul_assoc, ← Real.exp_add]
      exact le_mul_of_one_le_right hC₁ (Real.one_le_exp
        (by linarith [mul_le_mul_of_nonneg_left hx' hρ]))
    · rw [ite_eq_right hx]
      positivity
  have hadd : |Q q * jet P q ![x] ![w] + P q * jet Q q ![x] ![w]| ≤
      (C₁ * Real.exp (ρ * radius) + C₂) * Real.exp (-ρ * siteDist o (g.index x)) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, add_mul, add_comm (C₁ * Real.exp (ρ * radius) * _) (C₂ * _)]
    exact add_le_add
      ((mul_le_mul_of_nonneg_right hQ (abs_nonneg _)).trans
        ((one_mul _).le.trans (habJet q hq x w hw)))
      ((mul_le_mul_of_nonneg_right hP (abs_nonneg _)).trans ((one_mul _).le.trans hcl))
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hne.le)]
  have hz : 0 ≤ (C₁ * Real.exp (ρ * radius) + C₂) * Real.exp (-ρ * siteDist o (g.index x)) :=
    (abs_nonneg _).trans hadd
  refine (mul_le_mul_of_nonneg_left hadd (inv_nonneg.mpr hne.le)).trans ?_
  have hZ' : Z⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by simpa using hZ)
  exact (mul_le_mul_of_nonneg_right hZ' hz).trans_eq (by ring)

/-- Quantitative source-density derivative on the chart, with constants uniform in the grid
and the strength. -/
theorem source_mean_derivative_decay {α C c₀ cPath : ℝ}
    (hα : 0 < α) (hC : 1 ≤ C) (hc : 0 < c₀) (hP : 0 < cPath) (P s₀ : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ H : ℝ, 1 ≤ H ∧
    ∀ (χ : PassProfile (1/2) 1) (v : ℝ), 0 < v → ∀ radius : ℕ,
      ∃ K : ℝ, 0 < K ∧ ∀ (g : Grid) [LinearOrder g.TestLabel], 3 ≤ g.coarse →
      ∀ (D : ConditionalData g 2) (p : StepData g.X g.Y g.Y g.TestLabel 3), H ≤ p.b →
      RuleProperties p C P c₀ cPath → RuleSmooth p C P → Incoming p C P α s₀ →
      p.chart = {r | r.1 ∈ chart D.tests.τ} → p.block = g.index →
      ∀ (V : Config g.Y 3) (F : Finset g.Y) (o : g.Y) (S : Config g.X 3),
      (∀ y ∈ F, siteDist o y ≤ radius) →
      1/2 ≤ (∫ z, DelJointCut p F S χ v z ∂DelJointDraw D p V) →
      ∀ q ∈ chart D.tests.τ, ∀ (x : g.X) (w : Amb 3), ‖w‖ ≤ 1 →
        |jet (fun q' => ∫ γ, DelSourceDensity D p V F S χ v (q',γ) ∂p.π ∅ (q',V))
          q ![x] ![w]| ≤ K * Real.exp (-ρ * siteDist o (g.index x)) := by
  obtain ⟨ρ₀, hρ₀, H, hH, hAbs⟩ := absence_mean_jet_decay 3 le_rfl hα hC hc hP P s₀
  let ρ := ρ₀ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, H, hH, ?_⟩
  intro χ v hv radius
  obtain ⟨A, hA, hAb⟩ := hAbs radius
  obtain ⟨B, hB, hCut⟩ := empty_cut_jet_bound χ hv
  refine ⟨2 * (B * Real.exp (ρ * radius) + Real.sqrt A), by positivity, ?_⟩
  intro g _ hR D p hb hp hs hi hchart hblock V F o S hF hZ
  have hchartV (q : Config g.X 3) (hq : q ∈ chart D.tests.τ) : (q,V) ∈ p.chart := by
    rw [hchart]
    exact hq
  have hprob (q : Config g.X 3) (hq : q ∈ chart D.tests.τ) :
      IsProbabilityMeasure (p.π ∅ (q,V)) := (GradProjectionVariance.law_facts p le_rfl hR hp hs
        (hchartV q hq)).1
  have hab := GradProjectionVariance.contDiffOn_restrict
    (H := (fun r => ∫ γ, absence p F γ ∂p.π ∅ r) ∘ splitState)
    V (smooth_absence_mean p le_rfl hR hp hs F) (fun q hq => hchartV q hq)
  refine source_mean_jet_le D p V F S χ hv o radius hF hZ hprob hρ.le hB.le
    (fun q => hCut g p F q S) hab ?_
  intro q hq x w hw
  rw [fine_absence_jet_eq p F le_rfl hR hp hs (hchartV q hq) x w]
  have hb := hAb g.coarse hR g.X g.Y g.TestLabel p ‹H ≤ p.b› hp hs hi
    (q,V) (hchartV q hq) F o hF (Sum.inl x) w hw
  change ‖complexJet _ (q,V) ![.inl x] ![w]‖ ^ 2 ≤
    A * Real.exp (-ρ₀ * siteDist o (p.block x)) at hb
  have hex := Real.sqrt_le_sqrt hb
  have hsqrt : √(Real.exp (-ρ₀ * siteDist o (p.block x))) =
      Real.exp (-ρ * siteDist o (p.block x)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 1
    dsimp [ρ]
    ring
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hA.le, hsqrt] at hex
  have he : p.block x = g.index x := congrFun hblock x
  simp only [he] at hex
  exact hex

end SigmaModel.DelReverseResidualBias
