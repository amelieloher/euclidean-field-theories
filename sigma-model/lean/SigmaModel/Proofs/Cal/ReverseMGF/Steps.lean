module

public import SigmaModel.Proofs.Cal.ReverseMGF.History
public import SigmaModel.Proofs.Cal.ReverseMGF.Concentration
public import SigmaModel.Statements.Hist.Law
public import SigmaModel.Proofs.Hist.Normalisation.Proof
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.WithDensity

/-!
# The two kinds of reverse kernels, for `CalReverseMGF` (P2:L4756–4777)

An appended or terminal reverse kernel draws histories and undoes them: its window sums have the
exponential moments of local history tests. A reverse step first draws the residual field, so the
conditional means of the windows given this field must concentrate too.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel.CalReverseMGF

open Compact Hist Cal

/-- Undoing histories drawn at a fixed input: the appended and terminal reverse kernels. -/
theorem log_exp_history_le {R n : ℕ} [NeZero R] {J : Type} [Fintype J] [LinearOrder J]
    (d : StepData (Site R R) Empty (Site R R) J n) (hblock : d.block = id)
    {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n) (hC : 1 ≤ C) (hc₀ : 0 < c₀) (hcPath : 0 < cPath)
    (hR : 3 ≤ R) (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    (v : State (Site R R) Empty n) (hv : v ∈ d.chart) {m : ℕ}
    (A : Fin m → Finset (Site R R)) (f : ∀ a, Config (A a) n → ℝ)
    (hf : ∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1) {B t : ℝ}
    (hmgf : ∀ F : Fin m → d.Collection → ℝ,
      (∀ a, localTest d (A a) (fun γ => (F a γ : ℂ)) ∧ ∀ γ, |F a γ| ≤ 1) →
      Real.log (∫ γ, Real.exp (t*((∑ a, F a γ) - ∫ η, ∑ a, F a η ∂d.π ∅ v)) ∂d.π ∅ v) ≤
        B*m*t^2) :
    let K := (d.weights ∅).reverse v
    let F := fun q : Config (Site R R) n => ∑ a, f a (restrictField (A a) q)
    Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂K)) ∂K) ≤ B*m*t^2 := by
  intro K F
  have norm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀ hcPath R hR _ _ _ d hd hs ∅
    MeasurableSet.empty
  obtain ⟨-, -, -, hmu, -, hdata⟩ := norm
  obtain ⟨-, -, hprob, hact⟩ := hdata v hv
  have hvalid : ∀ᵐ γ ∂d.π ∅ v, Collection.Valid d.cap γ := hact.mono fun _ h => h.2.1
  let U : d.Collection → Config (Site R R) n := fun γ => (d.weights ∅).undo v γ
  have hU : Measurable U := hmu.comp (measurable_prodMk_left (x := v))
  have hK : K = (d.π ∅ v).map U := rfl
  have hFm : Measurable F := Finset.measurable_sum _ fun a _ =>
    (hf a).1.comp (Measurable.of_eval fun x : A a => measurable_pi_apply x.val)
  have hint : ∀ a, Integrable (fun γ => f a (read d v (A a) γ)) (d.π ∅ v) := fun a =>
    Integrable.of_bound ((hf a).1.comp (measurable_read hmu v (A a))).aestronglyMeasurable 1
      (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact (hf a).2 _)
  have hmean : ∫ q', F q' ∂K = ∑ a, windowMean d (A a) (f a) v := by
    rw [hK, integral_map hU.aemeasurable hFm.aestronglyMeasurable]
    exact integral_finsetSum _ fun a _ => hint a
  have h := integral_exp_windows_le (d := d) (r := v) (W := A) (A := A) hd hmu hvalid
    (fun a x hx => by rw [hblock]; exact hx) f hf hmgf
  have heq : ∫ q, Real.exp (t*(F q - ∫ q', F q' ∂K)) ∂K =
      ∫ γ, Real.exp (t*((∑ a, f a (read d v (A a) γ)) - ∑ a, windowMean d (A a) (f a) v))
        ∂d.π ∅ v := by
    rw [hmean, hK]
    exact integral_map hU.aemeasurable (Real.measurable_exp.comp
      ((hFm.sub_const _).const_mul t)).aestronglyMeasurable
  rw [heq]
  refine (Real.log_le_log (integral_exp_pos ?_) h).trans_eq (Real.log_exp _)
  have hsm : Measurable fun γ => ∑ a, f a (read d v (A a) γ) :=
    Finset.measurable_sum _ fun a _ => (hf a).1.comp (measurable_read hmu v (A a))
  refine Integrable.of_bound (Real.measurable_exp.comp
    ((hsm.sub_const _).const_mul t)).aestronglyMeasurable
    (Real.exp (abs t * (m + abs (∑ a, windowMean d (A a) (f a) v))))
    (ae_of_all _ fun γ => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum fun a _ => (hf a).2 _).trans (by simp)

/-- A reverse step: the residual field, then the histories at this field. -/
theorem log_exp_step_le {g : Grid} (hg : g.Legal) [LinearOrder g.TestLabel] {n : ℕ}
    (d : StepData g.X g.Y g.Y g.TestLabel n) (hblock : d.block = g.index)
    {C c₀ cPath : ℝ} {P : ℕ} (hn : 3 ≤ n) (hC : 1 ≤ C) (hc₀' : 0 < c₀) (hcPath : 0 < cPath)
    (hR : 3 ≤ g.coarse) (hd : RuleProperties d C P c₀ cPath) (hs : RuleSmooth d C P)
    {τ σ : ℝ} (hchart : d.chart = {r | r.1 ∈ chart τ})
    (res : Measure (Config g.X n)) [IsProbabilityMeasure res]
    (hres : ∀ᵐ q ∂res, q ∈ chart τ) (V : Config g.Y n) (c : Config g.X n)
    (hmargin : ∀ q, Admissible c σ q → q ∈ chart τ)
    {κ c₁ : ℝ} (p : Pinning res c σ κ c₁) (hκ : 0 ≤ κ) (hc₁ : 0 < c₁)
    {E v K₁ : ℝ} (hE : 0 ≤ E) (hv : 0 < v) (hK₁ : 0 ≤ K₁)
    (hsq : ∀ δ : ℕ, 1 ≤ δ → ((δ : ℝ)+1)^2 ≤ K₁ * Real.exp (c₁/4*δ))
    (hagree : ∀ r ∈ d.chart, ∀ r' ∈ d.chart, ∀ (A : Finset g.Y) (l : ℕ), A.Nonempty →
      d.Agree (Compact.neighbourhood A l) r r' →
      ∀ F : d.Collection → ℂ, localTest d A F → (∀ γ, ‖F γ‖ ≤ 1) →
      ‖(∫ γ, F γ ∂d.π ∅ r) - ∫ γ, F γ ∂d.π ∅ r'‖ ≤ E * A.card * Real.exp (-v*l))
    {m N mult : ℕ} (A : Fin m → Finset g.X) (hA : ∀ a, ((A a).image g.index).Nonempty)
    (hAN : ∀ a, ((A a).image g.index).card ≤ N)
    (hmult : ∀ z, (Finset.univ.filter fun a => z ∈ (A a).image g.index).card ≤ mult)
    (f : ∀ a, Config (A a) n → ℝ) (hf : ∀ a, Measurable (f a) ∧ ∀ x, |f a x| ≤ 1)
    {B t : ℝ}
    (hmgf : ∀ r ∈ d.chart, ∀ F : Fin m → d.Collection → ℝ,
      (∀ a, localTest d ((A a).image g.index) (fun γ => (F a γ : ℂ)) ∧ ∀ γ, |F a γ| ≤ 1) →
      Real.log (∫ γ, Real.exp (t*((∑ a, F a γ) - ∫ η, ∑ a, F a η ∂d.π ∅ r)) ∂d.π ∅ r) ≤
        B*m*t^2) :
    let K := (res.bind fun q => (d.weights ∅).joint (q, V)).map
      (fun z => (d.weights ∅).undo z.1 z.2)
    let F := fun q : Config g.X n => ∑ a, f a (restrictField (A a) q)
    Real.log (∫ q, Real.exp (t*(F q - ∫ q', F q' ∂K)) ∂K) ≤
      (B + residualConstant g.L N mult E v κ c₁ K₁)*m*t^2 := by
  intro K F
  have norm := HistoryNormalisation.proof n hn C P c₀ cPath hC hc₀' hcPath g.coarse hR _ _ _ d
    hd hs ∅ MeasurableSet.empty
  obtain ⟨hfin, -, hmw, hmu, hnn, hdata⟩ := norm
  have : IsFiniteMeasure (d.weights ∅).reference := hfin
  have hin : ∀ q : Config g.X n, q ∈ chart τ → (q, V) ∈ d.chart := fun q hq => by
    rw [hchart]; exact hq
  have hpair : Measurable fun z : Config g.X n × d.Collection => ((z.1, V), z.2) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hw : Measurable fun z : Config g.X n × d.Collection =>
      (d.weights ∅).weight (z.1, V) z.2 := hmw.comp hpair
  have hZ : Measurable fun q : Config g.X n => (d.weights ∅).Z (q, V) :=
    (hw.stronglyMeasurable.integral_prod_right' (ν := (d.weights ∅).reference)).measurable
  let dens : Config g.X n → d.Collection → ℝ≥0∞ := fun q γ =>
    ENNReal.ofReal ((d.weights ∅).weight (q, V) γ / (d.weights ∅).Z (q, V))
  have hdens : Measurable (Function.uncurry dens) :=
    ENNReal.measurable_ofReal.comp (hw.div (hZ.comp measurable_fst))
  let κπ : Kernel (Config g.X n) d.Collection :=
    (Kernel.const (Config g.X n) (d.weights ∅).reference).withDensity dens
  have happ : ∀ q, κπ q = d.π ∅ (q, V) := fun q => by
    rw [show κπ q = (Kernel.const (Config g.X n) (d.weights ∅).reference q).withDensity (dens q)
      from Kernel.withDensity_apply _ hdens q]
    rfl
  have hle : ∀ q, κπ q Set.univ ≤ 1 := fun q => by
    rw [happ]
    by_cases hq : (q, V) ∈ d.chart
    · obtain ⟨-, -, hprob, -⟩ := hdata _ hq
      exact prob_le_one
    · have h0 : (fun γ => ENNReal.ofReal
          ((d.weights ∅).weight (q, V) γ / (d.weights ∅).Z (q, V))) = 0 := by
        funext γ
        have : (d.weights ∅).weight (q, V) γ = 0 := by
          change d.weight ∅ (q, V) γ = 0
          unfold StepData.weight
          exact ite_eq_right fun h => hq h.1
        simp [this]
      change (HistoryWeights.law (d.weights ∅) (q, V)) Set.univ ≤ 1
      unfold HistoryWeights.law
      rw [h0]
      simp
  have : IsFiniteKernel κπ := ⟨⟨1, ENNReal.one_lt_top, hle⟩⟩
  let U : Config g.X n × d.Collection → Config g.X n := fun z =>
    (d.weights ∅).undo (z.1, V) z.2
  have hU : Measurable U := hmu.comp hpair
  let J : Kernel (Config g.X n) ((State g.X g.Y n) × d.Collection) :=
    (Kernel.id ×ₖ κπ).map fun z => ((z.1, V), z.2)
  have hJ : ∀ q, J q = (d.π ∅ (q, V)).map fun γ => ((q, V), γ) := fun q => by
    rw [Kernel.map_apply _ hpair, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hpair measurable_prodMk_left, happ]
    rfl
  have hbind : (res.bind fun q => (d.weights ∅).joint (q, V)) = res.bind J :=
    congrArg res.bind (funext fun q => (hJ q).symm)
  have hUz : Measurable fun z : (State g.X g.Y n) × d.Collection =>
      (d.weights ∅).undo z.1 z.2 := hmu
  have hint : ∀ H : Config g.X n → ℝ, Measurable H → (∃ M, ∀ q, |H q| ≤ M) →
      ∫ q, H q ∂K = ∫ q, ∫ γ, H (U (q, γ)) ∂κπ q ∂res := by
    intro H hH ⟨M, hM⟩
    have h1 : ∫ q, H q ∂K = ∫ z, H ((d.weights ∅).undo z.1 z.2) ∂(J ∘ₘ res) := by
      change ∫ q, H q ∂(Measure.map _ (res.bind fun q => (d.weights ∅).joint (q, V))) = _
      rw [hbind]
      exact integral_map hUz.aemeasurable hH.aestronglyMeasurable
    have hfinJ : IsFiniteKernel J := by
      simp only [J]; infer_instance
    have hHU : Integrable (fun z : (State g.X g.Y n) × d.Collection =>
        H ((d.weights ∅).undo z.1 z.2)) (J ∘ₘ res) :=
      Integrable.of_bound (hH.comp hUz).aestronglyMeasurable M
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hM _)
    rw [Measure.comp_eq_comp_const_apply] at hHU h1
    rw [h1, Kernel.integral_comp hHU, Kernel.const_apply]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have hm : Measurable fun γ : d.Collection => ((q, V), γ) := measurable_prodMk_left
    change ∫ z, H ((d.weights ∅).undo z.1 z.2) ∂J q = _
    rw [hJ, ← happ]
    exact integral_map hm.aemeasurable (hH.comp hUz).aestronglyMeasurable
  let W : ∀ a, Config g.X n → ℝ := fun a q =>
    ∫ γ, f a (read d (q, V) (A a) γ) ∂κπ q
  have hreadm : ∀ a, Measurable fun z : Config g.X n × d.Collection =>
      read d (z.1, V) (A a) z.2 := fun a =>
    Measurable.of_eval fun x : A a => (measurable_pi_apply x.val).comp hU
  have hWm : ∀ a, Measurable (W a) := fun a =>
    (((hf a).1.comp (hreadm a)).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κπ)).measurable
  have hW1 : ∀ a q, |W a q| ≤ 1 := fun a q => by
    have h := norm_integral_le_of_norm_le_const (μ := κπ q)
      (f := fun γ => f a (read d (q, V) (A a) γ)) (C := 1)
      (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact (hf a).2 _)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [one_mul]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle q)
  have hWmean : ∀ a q, W a q = windowMean d (A a) (f a) (q, V) := fun a q => by
    simp only [W, windowMean, happ]
  have hWloc : ∀ (a : Fin m) (l : ℕ) (q q' : Config g.X n), Admissible c σ q →
      Admissible c σ q' →
      (∀ x, g.index x ∈ Compact.neighbourhood ((A a).image g.index) l → q x = q' x) →
      |W a q - W a q'| ≤ E * ((A a).image g.index).card * Real.exp (-v*l) := by
    intro a l q q' hq hq' hag
    have hqc := hin q (hmargin q hq)
    have hqc' := hin q' (hmargin q' hq')
    obtain ⟨-, -, hprob, hact⟩ := hdata _ hqc
    obtain ⟨-, -, hprob', hact'⟩ := hdata _ hqc'
    have hagr : d.Agree (Compact.neighbourhood ((A a).image g.index) l) (q, V) (q', V) := by
      intro z hz
      cases z with
      | inl x =>
        refine hag x ?_
        rw [← hblock] at hz ⊢
        exact hz
      | inr y => rfl
    rw [hWmean, hWmean]
    exact abs_windowMean_sub_le hd (A := (A a).image g.index)
      (fun x hx => by rw [hblock]; exact Finset.mem_image_of_mem _ hx) l hagr
      (hact.mono fun _ h => h.2.1) (hact'.mono fun _ h => h.2.1)
      (hagree _ hqc _ hqc' _ l (hA a) hagr) hmu (hf a).1 (hf a).2
  have hFm : Measurable F := Finset.measurable_sum _ fun a _ =>
    (hf a).1.comp (Measurable.of_eval fun x : A a => measurable_pi_apply x.val)
  have hFb : ∀ q, |F q| ≤ m := fun q => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a _ => (hf a).2 _).trans (by simp)
  have hreadq : ∀ q a, Measurable fun γ => f a (read d (q, V) (A a) γ) := fun q a =>
    (hf a).1.comp (measurable_read hmu (q, V) (A a))
  have hcst : ∫ q', F q' ∂K = ∫ q, ∑ a, W a q ∂res := by
    rw [hint F hFm ⟨m, hFb⟩]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have h : ∀ a, Integrable (fun γ => f a (read d (q, V) (A a) γ)) (κπ q) := fun a =>
      Integrable.of_bound (hreadq q a).aestronglyMeasurable 1
        (ae_of_all _ fun γ => by rw [Real.norm_eq_abs]; exact (hf a).2 _)
    exact integral_finsetSum _ fun a _ => h a
  set cst := ∫ q', F q' ∂K with hcstdef
  set Kres := residualConstant g.L N mult E v κ c₁ K₁ with hKres
  have hexpm : Measurable fun q => Real.exp (t*(F q - cst)) :=
    Real.measurable_exp.comp ((hFm.sub_const _).const_mul t)
  have hexpb : ∀ u : ℝ, |u| ≤ m → |Real.exp (t*(u - cst))| ≤ Real.exp (abs t*(m + abs cst)) := by
    intro u hu
    rw [Real.abs_exp]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hu le_rfl)) (abs_nonneg _)
  have hres2 := integral_exp_residual_le p hg hκ hc₁ hE hv hK₁ hsq
    (fun a => (A a).image g.index) hA hAN hmult W hWm hW1 hWloc t
  rw [← hcst, ← hKres] at hres2
  have hsumW : Measurable fun q => ∑ a, W a q := Finset.measurable_sum _ fun a _ => hWm a
  have hsumWb : ∀ q, |∑ a, W a q| ≤ m := fun q => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum fun a _ => hW1 a q).trans (by simp)
  have hintW : Integrable (fun q => Real.exp (t*((∑ a, W a q) - cst))) res :=
    Integrable.of_bound (Real.measurable_exp.comp
      ((hsumW.sub_const _).const_mul t)).aestronglyMeasurable _
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hexpb _ (hsumWb q))
  have hinner : ∀ᵐ q ∂res, ∫ γ, Real.exp (t*(F (U (q, γ)) - cst)) ∂κπ q ≤
      Real.exp (B*m*t^2) * Real.exp (t*((∑ a, W a q) - cst)) := by
    filter_upwards [hres] with q hq
    have hqc := hin q hq
    obtain ⟨-, -, hprob, hact⟩ := hdata _ hqc
    have h := integral_exp_windows_le (d := d) (r := (q, V)) (W := A)
      (A := fun a => (A a).image g.index) hd hmu (hact.mono fun _ h => h.2.1)
      (fun a x hx => by rw [hblock]; exact Finset.mem_image_of_mem _ hx) f hf
      (hmgf _ hqc)
    have hsplit : ∀ γ, Real.exp (t*(F (U (q, γ)) - cst)) =
        Real.exp (t*((∑ a, W a q) - cst)) *
        Real.exp (t*((∑ a, f a (read d (q, V) (A a) γ)) -
          ∑ a, windowMean d (A a) (f a) (q, V))) := by
      intro γ
      rw [← Real.exp_add]
      simp only [← hWmean]
      congr 1
      have : F (U (q, γ)) = ∑ a, f a (read d (q, V) (A a) γ) := rfl
      rw [this]
      ring
    simp only [hsplit]
    rw [integral_const_mul, happ, mul_comm (Real.exp (B*m*t^2))]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  have hmain : ∫ q, Real.exp (t*(F q - cst)) ∂K ≤ Real.exp ((B + Kres)*m*t^2) := by
    rw [hint _ hexpm ⟨_, fun q => hexpb _ (hFb q)⟩]
    have h1 : ∫ q, ∫ γ, Real.exp (t*(F (U (q, γ)) - cst)) ∂κπ q ∂res ≤
        ∫ q, Real.exp (B*m*t^2) * Real.exp (t*((∑ a, W a q) - cst)) ∂res :=
      integral_mono_of_nonneg (ae_of_all _ fun q => integral_nonneg fun γ => (Real.exp_pos _).le)
        (hintW.const_mul _) hinner
    refine h1.trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hres2 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hpos : 0 < ∫ q, Real.exp (t*(F q - cst)) ∂K := by
    have : IsProbabilityMeasure K := by
      have h1 := hint (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
      have h2 : ∫ q, ∫ _γ, (1 : ℝ) ∂κπ q ∂res = 1 := by
        have h3 : ∀ᵐ q ∂res, ∫ _γ, (1 : ℝ) ∂κπ q = 1 := by
          filter_upwards [hres] with q hq
          obtain ⟨-, -, hprob, -⟩ := hdata _ (hin q hq)
          rw [happ]
          simp
        rw [integral_congr_ae h3]
        simp
      rw [h2, integral_const, smul_eq_mul, mul_one, Measure.real,
        ENNReal.toReal_eq_one_iff] at h1
      exact ⟨h1⟩
    exact integral_exp_pos (Integrable.of_bound hexpm.aestronglyMeasurable _
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hexpb _ (hFb q)))
  exact (Real.log_le_log hpos hmain).trans_eq (Real.log_exp _)

end SigmaModel.CalReverseMGF
