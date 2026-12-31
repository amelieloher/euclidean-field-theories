module

public import SigmaModel.Proofs.Hist.LocalAgreement.Coverage
public import SigmaModel.Proofs.Hist.LocalAgreement.Retained
public import SigmaModel.Proofs.Hist.LocalAgreement.DensityComparison
public import SigmaModel.Proofs.Hist.Log.Tools
public import SigmaModel.Statements.Hist.Inverse
public import SigmaModel.Proofs.Hist.InverseSupport.Main
public import SigmaModel.Proofs.Hist.Normalisation.Proof

/-!
# HistoryLocalAgreement, P2:L2146–2147 and L2176–2180

On one grid the retained histories use their original labels, marks and cap.
Only the energy increments need a quantitative comparison.
-/

public section

open MeasureTheory

namespace SigmaModel.HistoryLocalAgreement

open Compact Hist
noncomputable section

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {C c₀ cPath α : ℝ} {P sStar : ℕ}

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J]
  [LinearOrder J] [NeZero R] in
private theorem measurableSet_leaving (B : Finset (Site R R)) :
    MeasurableSet {g : d.Word | ¬ g.sites ⊆ B} :=
  (measurable_shape d (fun s => ¬ s.1.biUnion (fun j => (d.rules j).patch) ⊆ B)).setOf

omit [DecidableEq X] [DecidableEq Y] in
private theorem active_retained_iff {r r' : State X Y n} (hr : r ∈ d.chart) (hr' : r' ∈ d.chart)
    {B L : Finset (Site R R)} (hBL : B ⊆ L) (hagr : d.Agree L r r')
    (hd : RuleProperties d C P c₀ cPath)
    {E E' : Set d.Word} (hE : ∀ g : d.Word, g.sites ⊆ L → (g ∈ E ↔ g ∈ E'))
    (γ : d.Collection) :
    d.active (E ∪ {g | ¬ g.sites ⊆ B}) r γ ↔
      d.active (E' ∪ {g | ¬ g.sites ⊆ B}) r' γ := by
  simp only [StepData.active, hr, hr', true_and, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not]
  refine and_congr_right fun hγ => forall₂_congr fun g hg => ?_
  have hist : g.IsHistory d.cap := by
    obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).mp hg
    exact (hγ.1 j g hj).1
  by_cases hs : g.sites ⊆ B
  · have hsub := hs.trans hBL
    have hw := localWeight_eq_of_agree hd g hist (fun z hz => hagr z (hsub hz))
    simp only [hs, and_true, hw, hE g hsub]
  · simp [hs]

private theorem retained_weights_compare
    (hd : RuleProperties d C P c₀ cPath) (hi : Incoming d C P α sStar)
    (hundo : ∀ r ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, r ∈ d.closedSupport g) → Collection.undo γ r ∈ d.chart)
    {r r' : State X Y n} (hr : r ∈ d.chart) (hr' : r' ∈ d.chart)
    {A : Finset (Site R R)} {s t l : ℕ} (hst : s + t ≤ l) (ht : sStar ≤ t)
    (hagr : d.Agree (Compact.neighbourhood A l) r r')
    {E E' : Set d.Word} (hE : ∀ g : d.Word, g.sites ⊆ Compact.neighbourhood A l →
      (g ∈ E ↔ g ∈ E')) (γ : d.Collection) :
    let B := Compact.neighbourhood A s
    let w := d.weight (E ∪ {g | ¬ g.sites ⊆ B}) r γ
    let w' := d.weight (E' ∪ {g | ¬ g.sites ⊆ B}) r' γ
    let ε := C * d.b ^ (P + 1) * B.card * Real.exp (-α * t)
    w ≤ Real.exp ε * w' ∧ w' ≤ Real.exp ε * w := by
  classical
  dsimp only
  let B := Compact.neighbourhood A s
  let L := Compact.neighbourhood A l
  let D : Set d.Word := {g | ¬ g.sites ⊆ B}
  have hBL : B ⊆ L := by
    intro x hx
    obtain ⟨y, hy, hyd⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, by omega⟩
  change d.weight (E ∪ D) r γ ≤ _ * d.weight (E' ∪ D) r' γ ∧
    d.weight (E' ∪ D) r' γ ≤ _ * d.weight (E ∪ D) r γ
  have hactive := active_retained_iff hr hr' hBL hagr hd hE γ
  by_cases ha : d.active (E ∪ D) r γ
  · have ha' := hactive.mp ha
    have hsites : ∀ g ∈ memberList γ, g.IsHistory d.cap ∧ g.sites ⊆ B := by
      intro g hg
      obtain ⟨j, hj⟩ := (mem_memberList_iff d γ g).mp hg
      have := fun h : ¬ g.sites ⊆ B => (ha.2.2 g hg).1 (Or.inr h)
      exact ⟨(ha.2.1.1 j g hj).1, not_not.mp this⟩
    have hlocal : (memberList γ).map (fun g => d.localWeight g r) =
        (memberList γ).map (fun g => d.localWeight g r') := by
      apply List.map_congr_left
      intro g hg
      exact localWeight_eq_of_agree hd g (hsites g hg).1
        (fun z hz => hagr z (hBL ((hsites g hg).2 hz)))
    have hprod : 0 ≤ ((memberList γ).map fun g => d.localWeight g r').prod := by
      refine List.prod_nonneg ?_
      intro x hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (ha'.2.2 g hg).2.le
    have hu := hundo r hr γ ha.2.1
      (fun g hg => subset_closure (show 0 < d.localWeight g r from (ha.2.2 g hg).2))
    have hu' := hundo r' hr' γ ha'.2.1
      (fun g hg => subset_closure (show 0 < d.localWeight g r' from (ha'.2.2 g hg).2))
    have hnb : Compact.neighbourhood B t ⊆ L := by
      refine (HistLog.neighbourhood_neighbourhood A s t).trans ?_
      intro x hx
      obtain ⟨y, hy, hyd⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy, hyd.trans hst⟩
    have hf := undo_fixed hd (r := r) γ (fun g hg => ⟨(hsites g hg).1.1, (hsites g hg).2⟩)
    have hf' := undo_fixed hd (r := r') γ
      (fun g hg => ⟨(hsites g hg).1.1, (hsites g hg).2⟩)
    have he := hi.increment B t ht r hr _ hu r' hr' _ hu' hf hf'
      (fun z hz => hagr z (hnb hz)) (fun z hz => undo_agree hd γ hagr z (hnb hz))
    have hx : |d.exponent r γ - d.exponent r' γ| ≤
        C * d.b ^ (P + 1) * B.card * Real.exp (-α * t) := by
      unfold StepData.exponent
      rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg (by linarith [hd.positive.2.1])]
      calc
        _ ≤ d.b * (C * d.b ^ P * B.card * Real.exp (-α * t)) :=
          mul_le_mul_of_nonneg_left he (by linarith [hd.positive.2.1])
        _ = _ := by rw [pow_succ]; ring
    unfold StepData.weight
    rw [ite_eq_left ha, ite_eq_left ha', hlocal]
    simp only [← mul_assoc, ← Real.exp_add]
    exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).2]))
      hprod, mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hx).1])) hprod⟩
  · have ha' : ¬ d.active (E' ∪ D) r' γ := fun h => ha (hactive.mpr h)
    unfold StepData.weight
    simp [ha, ha']

omit [DecidableEq X] [DecidableEq Y] in
private theorem coverage_bound {r : State X Y n} {E : Set d.Word} {A : Finset (Site R R)}
    [IsProbabilityMeasure (d.π E r)] {F : d.Collection → ℂ} (hF : localTest d A F)
    (hF₁ : ∀ γ, ‖F γ‖ ≤ 1) {q : ℝ} (hq : ∀ x, d.moment E r x 1 ≤ q) :
    ‖(∫ γ, F γ ∂d.π E r) - F empty‖ ≤ 2 * A.card * q := by
  refine (local_mean_sub_empty_le d E r A hF hF₁).trans ?_
  have hs : (∑ x ∈ A, d.moment E r x 1) ≤ (A.card : ℝ) * q := by
    simpa using (Finset.sum_le_sum (s := A) fun x _ => hq x)
  linarith

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
private theorem retained_mean_le
    {r r' : State X Y n} {E E' : Set d.Word}
    (hm : Measurable (d.weight E r)) (hm' : Measurable (d.weight E' r'))
    (hin : Integrable (d.weight E r) (d.weights E).reference)
    (hin' : Integrable (d.weight E' r') (d.weights E').reference)
    (hn : ∀ γ, 0 ≤ d.weight E r γ) (hn' : ∀ γ, 0 ≤ d.weight E' r' γ)
    (hZ : 1 ≤ d.Z E r) (hZ' : 1 ≤ d.Z E' r')
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcomp : ∀ γ, d.weight E r γ ≤ Real.exp ε * d.weight E' r' γ ∧
      d.weight E' r' γ ≤ Real.exp ε * d.weight E r γ)
    {F : d.Collection → ℂ} (hF : Measurable F) (hF₁ : ∀ γ, ‖F γ‖ ≤ 1) :
    ‖(∫ γ, F γ ∂d.π E r) - ∫ γ, F γ ∂d.π E' r'‖ ≤ 4 * ε := by
  simp only [StepData.π, HistoryWeights.law, HistoryWeights.Z, StepData.weights]
  simp only [StepData.weights] at hin hin'
  exact norm_mean_sub_le_of_exp_le hm hm' hin hin' hn hn'
    (lt_of_lt_of_le zero_lt_one hZ) (lt_of_lt_of_le zero_lt_one hZ')
    hε hcomp hF.aestronglyMeasurable hF₁

private theorem spatial_estimate {a K C₀ b : ℝ} {q l : ℕ}
    {A : Finset (Site R R)} (ha : 0 < a) (_hC : 0 ≤ C₀) (_hK : 0 < K)
    (hb : 1 ≤ b)
    (hsq : 9 * (2 * (l : ℝ) + 1) ^ 2 ≤ K * Real.exp (a / 4 * l)) :
    4 * (C₀ * b ^ q * (Compact.neighbourhood A (l / 4)).card *
      Real.exp (-a * (l / 2 : ℕ))) ≤
      (4 * C₀ * K * Real.exp a) * b ^ q * A.card * Real.exp (-(a / 4) * l) := by
  have hcard : ((Compact.neighbourhood A (l / 4)).card : ℝ) ≤
      (A.card : ℝ) * (9 * (2 * (l : ℝ) + 1) ^ 2) := by
    have h := HistLog.card_neighbourhood_le A (l / 4)
    have hc : (2 * ((l / 4 : ℕ) : ℝ) + 1) ≤ 2 * (l : ℝ) + 1 := by
      have hh : ((l / 4 : ℕ) : ℝ) ≤ l := Nat.cast_le.mpr (Nat.div_le_self _ _)
      linarith
    have h' : ((Compact.neighbourhood A (l / 4)).card : ℝ) ≤
        (A.card : ℝ) * (2 * ((l / 4 : ℕ) : ℝ) + 1) ^ 2 := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    nlinarith [sq_nonneg (2 * (l : ℝ) + 1), sq_nonneg (2 * ((l / 4 : ℕ) : ℝ) + 1)]
  have htime : (l : ℝ) ≤ 2 * ((l / 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show l ≤ 2 * (l / 2) + 2 by omega)
  have hexp : Real.exp (-a * (l / 2 : ℕ)) ≤ Real.exp (a - a / 2 * l) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hcard' := hcard.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))
  calc
    _ ≤ 4 * (C₀ * b ^ q * (A.card * (K * Real.exp (a / 4 * l))) *
        Real.exp (a - a / 2 * l)) := by
      gcongr
    _ = _ := by
      rw [show Real.exp (a - a / 2 * l) = Real.exp a * Real.exp (-(a / 2 * l)) by
        rw [← Real.exp_add, sub_eq_add_neg]]
      have he : Real.exp (a / 4 * l) * Real.exp (-(a / 2 * l)) =
          Real.exp (-(a / 4) * l) := by rw [← Real.exp_add]; congr 1; ring
      rw [← he]
      ring

private theorem interpolate_coverage {x K A b c a H : ℝ} {q l : ℕ}
    (hx : 0 ≤ x) (hK : 0 ≤ K) (hA : 0 ≤ A) (hb : 1 ≤ b)
     (h₁ : x ≤ K * A * Real.exp (-c * b))
    (h₂ : x ≤ K * b ^ q * A * Real.exp (-a * l))
    (hpoly : b ^ q * Real.exp (-(c / 4) * b) ≤ H) :
    x ≤ K * H * A * Real.exp (-(c / 4) * b - (a / 2) * l) := by
  have hbq : 1 ≤ b ^ q := one_le_pow₀ hb
  have h₁' : x ≤ (K * b ^ q * A) * Real.exp (-(c * b)) := by
    refine h₁.trans ?_
    rw [neg_mul]
    gcongr
    exact le_mul_of_one_le_right hK hbq
  have h₂' : x ≤ (K * b ^ q * A) * Real.exp (-(a * l)) := by simpa only [neg_mul] using h₂
  refine (HistLog.interpolate (by positivity) h₁' h₂' hx).trans ?_
  have he : -(c * b + a * l) / 2 =
      -(c / 4) * b + (-(c / 4) * b - (a / 2) * l) := by ring
  rw [he, Real.exp_add]
  calc
    _ = K * (b ^ q * Real.exp (-(c / 4) * b)) * A *
        Real.exp (-(c / 4) * b - (a / 2) * l) := by ring
    _ ≤ _ := by gcongr

private theorem exp_budget_mono {b c c' v v' : ℝ} {l : ℕ} (hb : 0 ≤ b)
    (hc : c ≤ c') (hv : v ≤ v') :
    Real.exp (-c' * b - v' * l) ≤ Real.exp (-c * b - v * l) := by
  apply Real.exp_le_exp.mpr
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  nlinarith


private theorem mean_spatial_estimate
    (hd : RuleProperties d C P c₀ cPath) (hi : Incoming d C P α sStar)
    (hundo : ∀ u ∈ d.chart, ∀ γ : d.Collection, Collection.Valid d.cap γ →
      (∀ g ∈ memberList γ, u ∈ d.closedSupport g) → Collection.undo γ u ∈ d.chart)
    {r r' : State X Y n} (hr : r ∈ d.chart) (hr' : r' ∈ d.chart)
    {A : Finset (Site R R)} {l : ℕ} (hmargin : sStar ≤ l / 2)
    (hagr : d.Agree (Compact.neighbourhood A l) r r') {E E' : Set d.Word}
    (hexcl : ∀ g : d.Word, g.sites ⊆ Compact.neighbourhood A l → (g ∈ E ↔ g ∈ E'))
    {F : d.Collection → ℂ} (hF : Measurable F) (hF₁ : ∀ γ, ‖F γ‖ ≤ 1)
    {K : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hsq : 9 * (2 * (l : ℝ) + 1) ^ 2 ≤ K * Real.exp (α / 4 * l))
    {D : Set d.Word} (hD : D = {g | ¬ g.sites ⊆ Compact.neighbourhood A (l / 4)})
    (hm : Measurable (d.weight (E ∪ D) r)) (hm' : Measurable (d.weight (E' ∪ D) r'))
    (hin : Integrable (d.weight (E ∪ D) r) (d.weights (E ∪ D)).reference)
    (hin' : Integrable (d.weight (E' ∪ D) r') (d.weights (E' ∪ D)).reference)
    (hn : ∀ γ, 0 ≤ d.weight (E ∪ D) r γ) (hn' : ∀ γ, 0 ≤ d.weight (E' ∪ D) r' γ)
    (hZ : 1 ≤ d.Z (E ∪ D) r) (hZ' : 1 ≤ d.Z (E' ∪ D) r') :
    ‖(∫ γ, F γ ∂d.π (E ∪ D) r) - ∫ γ, F γ ∂d.π (E' ∪ D) r'‖ ≤
      (4 * C * K * Real.exp α) * d.b ^ (P + 1) * A.card * Real.exp (-(α / 4) * l) := by
  subst D
  have h1b := hd.positive.2.1
  have hc := hd.positive.1
  let ε := C * d.b ^ (P + 1) * (Compact.neighbourhood A (l / 4)).card *
    Real.exp (-α * (l / 2 : ℕ))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hcomp := retained_weights_compare hd hi hundo hr hr'
    (s := l / 4) (t := l / 2) (show l / 4 + l / 2 ≤ l by omega) hmargin hagr hexcl
  exact (retained_mean_le hm hm' hin hin' hn hn' hZ hZ' hε hcomp hF hF₁).trans
    (spatial_estimate hα (le_trans zero_le_one hc) hK h1b hsq)

private theorem quarter_margin {b c cr v vr : ℝ} {l : ℕ} (hb : 0 ≤ b)
    (hc : c ≤ cr) (hv : v ≤ vr / 4) (hvr : 0 ≤ vr) :
    Real.exp (-cr * b - vr * (l / 4 : ℕ)) ≤ Real.exp vr * Real.exp (-c * b - v * l) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl : (l : ℝ) ≤ 4 * ((l / 4 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (show l ≤ 4 * (l / 4) + 4 by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hb,
    mul_nonneg (sub_nonneg.mpr hv) (Nat.cast_nonneg (α := ℝ) l)]

private theorem short_margin {b c cm v : ℝ} {l L : ℕ} (hb : 0 ≤ b)
    (hc : c ≤ cm) (hv : 0 ≤ v) (hl : l ≤ L) :
    Real.exp (-cm * b) ≤ Real.exp (v * L) * Real.exp (-c * b - v * l) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hl' : (l : ℝ) ≤ L := Nat.cast_le.mpr hl
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) hb, mul_nonneg hv (sub_nonneg.mpr hl')]

private theorem norm_sub_four {V : Type*} [SeminormedAddCommGroup V] (a b a' b' : V) :
    ‖a - b‖ ≤ ‖a - a'‖ + ‖a' - b'‖ + ‖b - b'‖ := by
  simp only [← dist_eq_norm]
  exact (dist_triangle a a' b).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl (dist_triangle_right a' b b'))

/-- Same-grid local agreement. -/
theorem _root_.SigmaModel.HistoryLocalAgreement.proof_of
    (hRestrict : HistoryRestriction.Stmt) (hMom : HistoryMoments.Stmt) :
    HistoryLocalAgreement.Stmt := by
  intro α hα
  obtain ⟨vr, hvr, hRest⟩ := hRestrict α hα
  let v := min (vr / 4) (α / 8)
  refine ⟨v, lt_min (by positivity) (by positivity), ?_⟩
  intro n hn C P c₀ cPath sStar hC hc₀ hcPath
  obtain ⟨Br, cr, br, hBr, hcr, hbr, hRest⟩ :=
    hRest n hn C P c₀ cPath sStar hC hc₀ hcPath 1 zero_lt_one
  obtain ⟨Bm, cm, bm, hBm, hcm, hbm, hMom⟩ :=
    hMom n hn α hα C P c₀ cPath sStar hC hc₀ hcPath 1 le_rfl
  obtain ⟨K, hK, hsq⟩ := HistLog.square_exp (c := α / 4) (by positivity)
  obtain ⟨H, hH, hpoly⟩ := HistLog.poly_exp (P + 1) (c := cm / 4) (by positivity)
  let L₀ : ℕ := max 4 (2 * sStar)
  let c := min cr (cm / 4)
  let M := max (4 * Bm) (4 * C * K * Real.exp α)
  let B := 2 * Br * Real.exp vr + M * H + 4 * Bm * Real.exp (v * L₀)
  have hM : 0 < M := (by positivity : 0 < 4 * Bm).trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hcr (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, c, max br bm, hB, hc, hbr.trans (le_max_left _ _), ?_⟩
  intro R hR _ X Y J _ _ _ _ _ _ d hb hd hs hi E E' hE hE' r hr r' hr' A l hA
    hagr hexcl F hF hF₁
  have h1b : 1 ≤ d.b := hd.positive.2.1
  have normData := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs
  have momData := hMom R hR X Y J d ((le_max_right _ _).trans hb) hd hs hi
  have hcov (D : Set d.Word) (hD : MeasurableSet D) (u : State X Y n) (hu : u ∈ d.chart) :
      ‖(∫ γ, F γ ∂d.π D u) - F empty‖ ≤ 2 * A.card * (Bm * Real.exp (-cm * d.b)) := by
    let := ((normData D hD).2.2.2.2.2 u hu).2.2.1
    exact coverage_bound hF hF₁ (momData D hD u hu)
  have hrare (D D' : Set d.Word) (hD : MeasurableSet D) (hD' : MeasurableSet D') :
      ‖(∫ γ, F γ ∂d.π D r) - ∫ γ, F γ ∂d.π D' r'‖ ≤
        4 * Bm * A.card * Real.exp (-cm * d.b) := by
    calc
      _ ≤ ‖(∫ γ, F γ ∂d.π D r) - F empty‖ +
          ‖(∫ γ, F γ ∂d.π D' r') - F empty‖ := by
        simpa [dist_eq_norm] using dist_triangle_right
          (∫ γ, F γ ∂d.π D r) (∫ γ, F γ ∂d.π D' r') (F empty)
      _ ≤ _ := by linarith [hcov D hD r hr, hcov D' hD' r' hr']
  by_cases hl : L₀ ≤ l
  · let D : Set d.Word := {g | ¬ g.sites ⊆ Compact.neighbourhood A (l / 4)}
    have hD : MeasurableSet D := measurableSet_leaving _
    have hrestrict (E₀ : Set d.Word) (hE₀ : MeasurableSet E₀) (u) (hu : u ∈ d.chart) :
        ‖(∫ γ, F γ ∂d.π E₀ u) - ∫ γ, F γ ∂d.π (E₀ ∪ D) u‖ ≤
          Br * A.card * Real.exp (-cr * d.b - vr * (l / 4 : ℕ)) :=
      hRest R hR X Y J d ((le_max_left _ _).trans hb) hd hs hi E₀ D hE₀ hD u hu A _
        hA (fun _ hg => Or.inl hg) F hF hF₁
    have hmargin : sStar ≤ l / 2 := by dsimp [L₀] at hl; omega
    have hlarge : 1 ≤ l := (by dsimp [L₀] at hl; omega)
    have hundo := (HistoryInverseSupport.proof n hn C P c₀ cPath hC hc₀ hcPath R hR X Y J d hd hs).1
    obtain ⟨-, -, hm, -, hnn, hdata⟩ := normData (E ∪ D) (hE.union hD)
    obtain ⟨-, -, hm', -, hnn', hdata'⟩ := normData (E' ∪ D) (hE'.union hD)
    obtain ⟨hin, hZ, -, -⟩ := hdata r hr
    obtain ⟨hin', hZ', -, -⟩ := hdata' r' hr'
    let x := ‖(∫ γ, F γ ∂d.π (E ∪ D) r) - ∫ γ, F γ ∂d.π (E' ∪ D) r'‖
    have hmr : Measurable (d.weight (E ∪ D) r) :=
      hm.comp (measurable_const.prodMk measurable_id)
    have hmr' : Measurable (d.weight (E' ∪ D) r') :=
      hm'.comp (measurable_const.prodMk measurable_id)
    have hspace := mean_spatial_estimate hd hi (fun u hu γ hh hc => (hundo u hu γ hh hc).1)
      hr hr' hmargin hagr hexcl hF.1 hF₁ hα hK (hsq l hlarge) rfl hmr hmr' hin hin'
      (hnn r hr) (hnn' r' hr') hZ hZ'
    have hret := interpolate_coverage (x := x) (q := P + 1) (l := l) (norm_nonneg _) hM.le
      (Nat.cast_nonneg A.card) h1b
      ((hrare _ _ (hE.union hD) (hE'.union hD)).trans (by
        gcongr; exact le_max_left _ _))
      (hspace.trans (by gcongr; exact le_max_right _ _)) (hpoly d.b h1b)
    have herr := quarter_margin (l := l) (show 0 ≤ d.b by linarith)
      (show c ≤ cr from min_le_left _ _) (show v ≤ vr / 4 from min_le_left _ _) hvr.le
    have hinter : Real.exp (-(cm / 4) * d.b - (α / 4 / 2) * l) ≤
        Real.exp (-c * d.b - v * l) :=
      exp_budget_mono (by linarith) (min_le_right _ _) (by
        have hv : v ≤ α / 8 := min_le_right _ _
        linarith)
    have htriangle := norm_sub_four (∫ γ, F γ ∂d.π E r) (∫ γ, F γ ∂d.π E' r')
      (∫ γ, F γ ∂d.π (E ∪ D) r) (∫ γ, F γ ∂d.π (E' ∪ D) r')
    refine htriangle.trans ((add_le_add
      (add_le_add (hrestrict E hE r hr) hret) (hrestrict E' hE' r' hr')).trans ?_)
    calc
      _ ≤ Br * A.card * (Real.exp vr * Real.exp (-c * d.b - v * l)) +
          M * H * A.card * Real.exp (-c * d.b - v * l) +
          Br * A.card * (Real.exp vr * Real.exp (-c * d.b - v * l)) := by gcongr
      _ ≤ _ := by
        have hpos : 0 ≤ 4 * Bm * Real.exp (v * L₀) * A.card *
            Real.exp (-c * d.b - v * l) := by positivity
        dsimp only [B]
        linarith
  · have hv : 0 ≤ v := le_min (by positivity) (by positivity)
    have hcm' : c ≤ cm := (min_le_right _ _).trans (by linarith)
    have hshort := short_margin (show 0 ≤ d.b by linarith) hcm' hv (Nat.le_of_not_ge hl)
    refine (hrare E E' hE hE').trans ?_
    calc
      _ ≤ 4 * Bm * A.card * (Real.exp (v * L₀) * Real.exp (-c * d.b - v * l)) := by
        gcongr
      _ ≤ _ := by
        have hpos : 0 ≤ (2 * Br * Real.exp vr + M * H) * A.card *
            Real.exp (-c * d.b - v * l) := by positivity
        dsimp only [B]
        linarith

end
end SigmaModel.HistoryLocalAgreement
