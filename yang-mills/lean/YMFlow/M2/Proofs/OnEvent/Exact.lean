module

public import YMFlow.M2.Proofs.OnEvent.Kappa
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# OnEvent: derivatives of `-log ∫ exp(-ℒ(B, q(x))) dμ(x)` (09:325-343)

`ℒ` is a smooth function on `E × M`, `q` takes values in a compact space mapped continuously into `M`. With
`D_v φ = ∂_vφ - φ ∂_vℒ` one has `∂_v E_B[φ] = E_B[D_vφ] - E_B[φ]E_B[D_v1]` for the normalised averages, so the
iterated derivatives of the orders one, two, three are the combinations `kapL` of the averages of the iterated
`D_{v_l}⋯D_{v_1}1`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory

/-- The iterated directional derivative along `v_b`, the head of the list being the last one taken. -/
def itD {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E) (f : E → ℝ) : List ι → E → ℝ
  | [] => f
  | b :: L => fun B => fderiv ℝ (itD v f L) B (v b)

section Smooth

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : ι → E}

theorem contDiffAt_itD {f : E → ℝ} {B : E} (L : List ι) : ∀ {n : ℕ}, ContDiffAt ℝ (n + L.length : ℕ) f B →
    ContDiffAt ℝ n (itD v f L) B := by
  induction L with
  | nil => intro n h; simpa [itD] using h
  | cons b L ih =>
    intro n h
    have h1 : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (itD v f L) B := ih (by
      rw [List.length_cons] at h; rwa [show n + 1 + L.length = n + (L.length + 1) by ring])
    exact (h1.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const

theorem natCast_ne_inf (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp

theorem itD_add {f g : E → ℝ} {B : E} (L : List ι) (hf : ContDiffAt ℝ L.length f B)
    (hg : ContDiffAt ℝ L.length g B) : itD v (fun x => f x + g x) L B = itD v f L B + itD v g L B := by
  suffices h : ∀ L' : List ι, L'.length ≤ L.length →
      itD v (fun x => f x + g x) L' =ᶠ[nhds B] fun x => itD v f L' x + itD v g L' x from
    (h L le_rfl).self_of_nhds
  intro L'
  induction L' with
  | nil => exact fun _ => .rfl
  | cons b L' ih =>
    intro hl
    rw [List.length_cons] at hl
    have e1 := ih (by omega)
    have f1 := (hf.of_le (m := ((1 + L'.length : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)).eventually (natCast_ne_inf _)
    have g1 := (hg.of_le (m := ((1 + L'.length : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)).eventually (natCast_ne_inf _)
    filter_upwards [e1.eventuallyEq_nhds, f1, g1] with y hy hf' hg'
    have df := (contDiffAt_itD (v := v) L' hf').differentiableAt (by simp)
    have dg := (contDiffAt_itD (v := v) L' hg').differentiableAt (by simp)
    simp only [itD, hy.fderiv_eq, fderiv_fun_add df dg, _root_.add_apply]

theorem itD_const_mul {f : E → ℝ} {B : E} (c : ℝ) (L : List ι) (hf : ContDiffAt ℝ L.length f B) :
    itD v (fun x => c * f x) L B = c * itD v f L B := by
  suffices h : ∀ L' : List ι, L'.length ≤ L.length →
      itD v (fun x => c * f x) L' =ᶠ[nhds B] fun x => c * itD v f L' x from (h L le_rfl).self_of_nhds
  intro L'
  induction L' with
  | nil => exact fun _ => .rfl
  | cons b L' ih =>
    intro hl
    rw [List.length_cons] at hl
    have f1 := (hf.of_le (m := ((1 + L'.length : ℕ) : WithTop ℕ∞)) (by norm_cast; omega)).eventually (natCast_ne_inf _)
    filter_upwards [(ih (by omega)).eventuallyEq_nhds, f1] with y hy hf'
    have df := (contDiffAt_itD (v := v) L' hf').differentiableAt (by simp)
    simp only [itD, hy.fderiv_eq, fderiv_const_mul df, _root_.smul_apply, smul_eq_mul]

theorem itD_sum {κ : Type*} {f : κ → E → ℝ} {B : E} (s : Finset κ) (L : List ι)
    (hf : ∀ k ∈ s, ContDiffAt ℝ L.length (f k) B) :
    itD v (fun x => ∑ k ∈ s, f k x) L B = ∑ k ∈ s, itD v (f k) L B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := itD_const_mul (v := v) (f := fun _ => (0 : ℝ)) (B := B) 0 L contDiffAt_const
    simpa using h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [itD_add L (hf a (Finset.mem_insert_self _ _))
      (ContDiffAt.sum fun k hk => hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

end Smooth

section Abstract

variable {E M Q X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [TopologicalSpace Q] [CompactSpace Q] [MeasurableSpace Q]
  [OpensMeasurableSpace Q] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {jm : Q → M} {q : X → Q}

/-- The partial derivative along `v` in the first variable. -/
def pdv (v : E) (φ : E × M → ℝ) : E × M → ℝ := fun z => fderiv ℝ φ z (v, 0)

/-- `D_v φ = ∂_vφ - φ ∂_vℒ`. -/
def DDv (ℒ : E × M → ℝ) (v : E) (φ : E × M → ℝ) : E × M → ℝ := fun z => pdv v φ z - φ z * pdv v ℒ z

/-- The iterated `D_{v_b}⋯1`. -/
def DLx (ℒ : E × M → ℝ) (v : ι → E) : List ι → E × M → ℝ
  | [] => fun _ => 1
  | b :: L => DDv ℒ (v b) (DLx ℒ v L)

/-- `C^∞`. -/
abbrev CInf (φ : E × M → ℝ) : Prop := ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ

omit [FiniteDimensional ℝ E] in
theorem CInf.pdv {φ : E × M → ℝ} (h : CInf φ) (v : E) : CInf (pdv v φ) :=
  (h.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
theorem CInf.DDv {ℒ φ : E × M → ℝ} (hℒ : CInf ℒ) (h : CInf φ) (v : E) : CInf (DDv ℒ v φ) :=
  (h.pdv v).sub (h.mul (hℒ.pdv v))

omit [FiniteDimensional ℝ E] in
theorem CInf.DLx {ℒ : E × M → ℝ} (hℒ : CInf ℒ) (v : ι → E) (L : List ι) : CInf (DLx ℒ v L) := by
  induction L with
  | nil => exact contDiff_const
  | cons b L ih => exact hℒ.DDv ih _

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] [NormedSpace ℝ E] [NormedSpace ℝ M] [CompactSpace Q] in
theorem meas_comp [SecondCountableTopology E] (hj : Continuous jm) (hq : Measurable q)
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F] {g : E × M → F}
    (hg : Continuous g) (B : E) : AEStronglyMeasurable (fun x => g (B, jm (q x))) μ := by
  borelize F
  exact ((hg.comp (continuous_const.prodMk hj)).measurable.comp hq).aestronglyMeasurable

omit [NormedSpace ℝ M] [MeasurableSpace Q] [OpensMeasurableSpace Q] in
theorem bound_ball (hj : Continuous jm) {F : Type*} [NormedAddCommGroup F] {g : E × M → F} (hg : Continuous g)
    (B : E) : ∃ C : ℝ, ∀ B' ∈ Metric.closedBall B 1, ∀ k, ‖g (B', jm k)‖ ≤ C := by
  have hc : IsCompact (Metric.closedBall B 1 ×ˢ (Set.univ : Set Q)) :=
    (isCompact_closedBall B 1).prod isCompact_univ
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (f := fun p : E × Q => g (p.1, jm p.2))
    (hg.comp (continuous_fst.prodMk (hj.comp continuous_snd))).continuousOn
  exact ⟨C, fun B' hB' k => hC (B', k) ⟨hB', trivial⟩⟩

omit [NormedSpace ℝ M] in
theorem integrable_comp (hj : Continuous jm) (hq : Measurable q) {g : E × M → ℝ} (hg : Continuous g) (B : E) :
    Integrable (fun x => g (B, jm (q x))) μ := by
  obtain ⟨C, hC⟩ := bound_ball hj hg B
  exact Integrable.of_bound (meas_comp hj hq hg B) C
    (ae_of_all _ fun x => hC B (Metric.mem_closedBall_self zero_le_one) (q x))

theorem hasFDerivAt_int (hj : Continuous jm) (hq : Measurable q) {φ : E × M → ℝ} (hφ : CInf φ) (B : E) :
    HasFDerivAt (fun B => ∫ x, φ (B, jm (q x)) ∂μ)
      (∫ x, (fderiv ℝ φ (B, jm (q x))).comp (ContinuousLinearMap.inl ℝ E M) ∂μ) B := by
  have hc : Continuous fun z => (fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ E M) :=
    (hφ.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := bound_ball hj hc B
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
    (F' := fun B x => (fderiv ℝ φ (B, jm (q x))).comp (ContinuousLinearMap.inl ℝ E M))
    (Metric.ball_mem_nhds B one_pos) (Filter.Eventually.of_forall fun B' => meas_comp hj hq hφ.continuous B')
    (integrable_comp hj hq hφ.continuous B) (meas_comp hj hq hc B)
    (ae_of_all _ fun x B' hB' => hC B' (Metric.ball_subset_closedBall hB') (q x)) (integrable_const C)
    (ae_of_all _ fun x B' _ => ?_)
  have h1 : HasFDerivAt φ (fderiv ℝ φ (B', jm (q x))) (B', jm (q x)) :=
    (hφ.differentiable (by simp) _).hasFDerivAt
  exact h1.comp B' (hasFDerivAt_prodMk_left B' (jm (q x)))

/-- `∫ φ e^{-ℒ}`. -/
def Wx (μ : Measure X) (jm : Q → M) (q : X → Q) (ℒ φ : E × M → ℝ) (B : E) : ℝ :=
  ∫ x, φ (B, jm (q x)) * Real.exp (-ℒ (B, jm (q x))) ∂μ

theorem hasFDerivAt_Wx (hj : Continuous jm) (hq : Measurable q) {ℒ φ : E × M → ℝ} (hℒ : CInf ℒ) (hφ : CInf φ)
    (B : E) : DifferentiableAt ℝ (Wx μ jm q ℒ φ) B ∧
      ∀ v, fderiv ℝ (Wx μ jm q ℒ φ) B v = Wx μ jm q ℒ (DDv ℒ v φ) B := by
  have hg : CInf fun z => φ z * Real.exp (-ℒ z) := hφ.mul (Real.contDiff_exp.comp hℒ.neg)
  have h := hasFDerivAt_int (μ := μ) hj hq hg B
  refine ⟨h.differentiableAt, fun v => ?_⟩
  have hc : Continuous fun z => (fderiv ℝ (fun z => φ z * Real.exp (-ℒ z)) z).comp
      (ContinuousLinearMap.inl ℝ E M) := (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨C, hC⟩ := bound_ball hj hc B
  have hi : Integrable (fun x => (fderiv ℝ (fun z => φ z * Real.exp (-ℒ z)) (B, jm (q x))).comp
      (ContinuousLinearMap.inl ℝ E M)) μ := Integrable.of_bound (meas_comp hj hq hc B) C
    (ae_of_all _ fun x => hC B (Metric.mem_closedBall_self zero_le_one) (q x))
  have e : fderiv ℝ (Wx μ jm q ℒ φ) B = _ := h.fderiv
  rw [e, ContinuousLinearMap.integral_apply hi, Wx]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h1 : HasFDerivAt φ (fderiv ℝ φ (B, jm (q x))) (B, jm (q x)) :=
    (hφ.differentiable (by simp) _).hasFDerivAt
  have h2 : HasFDerivAt ℒ (fderiv ℝ ℒ (B, jm (q x))) (B, jm (q x)) :=
    (hℒ.differentiable (by simp) _).hasFDerivAt
  have h3 : fderiv ℝ (fun z => φ z * Real.exp (-ℒ z)) (B, jm (q x)) = _ := (h1.mul h2.neg.exp).fderiv
  simp only [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    _root_.add_apply, _root_.smul_apply, _root_.neg_apply, smul_eq_mul, DDv, pdv,
    Pi.neg_apply]
  ring

/-- The normalised average at `B`. -/
def Mx (μ : Measure X) (jm : Q → M) (q : X → Q) (ℒ φ : E × M → ℝ) (B : E) : ℝ :=
  Wx μ jm q ℒ φ B / Wx μ jm q ℒ (fun _ => 1) B

theorem Wx_pos (hμ : μ ≠ 0) (hj : Continuous jm) (hq : Measurable q) {ℒ : E × M → ℝ} (hℒ : CInf ℒ) (B : E) :
    0 < Wx μ jm q ℒ (fun _ => 1) B := by
  have hg : Continuous fun z => (1 : ℝ) * Real.exp (-ℒ z) :=
    continuous_const.mul (Real.continuous_exp.comp hℒ.continuous.neg)
  have : NeZero μ := ⟨hμ⟩
  unfold Wx
  simp only [one_mul]
  have hi := integrable_comp (μ := μ) hj hq hg B
  simp only [one_mul] at hi
  exact integral_exp_pos hi

theorem fderiv_Mx (hμ : μ ≠ 0) (hj : Continuous jm) (hq : Measurable q) {ℒ φ : E × M → ℝ} (hℒ : CInf ℒ)
    (hφ : CInf φ) (B : E) : DifferentiableAt ℝ (Mx μ jm q ℒ φ) B ∧
      ∀ v, fderiv ℝ (Mx μ jm q ℒ φ) B v =
        Mx μ jm q ℒ (DDv ℒ v φ) B - Mx μ jm q ℒ φ B * Mx μ jm q ℒ (DDv ℒ v fun _ => 1) B := by
  obtain ⟨d1, e1⟩ := hasFDerivAt_Wx (μ := μ) hj hq hℒ hφ B
  obtain ⟨d2, e2⟩ := hasFDerivAt_Wx (μ := μ) hj hq hℒ (φ := fun _ => 1) contDiff_const B
  have hp := (Wx_pos hμ hj hq hℒ B).ne'
  have h := d1.hasFDerivAt.fun_mul ((hasDerivAt_inv hp).comp_hasFDerivAt B d2.hasFDerivAt)
  refine ⟨h.differentiableAt, fun v => ?_⟩
  have e : fderiv ℝ (Mx μ jm q ℒ φ) B = _ := h.fderiv
  rw [e]
  simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, e1, e2, Mx, Function.comp_apply]
  field_simp
  ring

/-- **The derivatives of `-log ∫ e^{-ℒ}`.** -/
theorem itD_neglog (hμ : μ ≠ 0) (hj : Continuous jm) (hq : Measurable q) {ℒ : E × M → ℝ} (hℒ : CInf ℒ)
    {H : E → ℝ} {c : ℝ} (hH : ∀ B, H B = c - Real.log (Wx μ jm q ℒ (fun _ => 1) B)) (v : ι → E) (L : List ι)
    (hL : L ≠ []) (hL3 : L.length ≤ 3) (B : E) :
    itD v H L B = kapL L fun L' => Mx μ jm q ℒ (DLx ℒ v L') B := by
  have hD := fun L' => CInf.DLx hℒ v (L' : List ι)
  have dM := fun L' B => fderiv_Mx (μ := μ) hμ hj hq hℒ (hD L') B
  have one : ∀ a, itD v H [a] = fun B => -Mx μ jm q ℒ (DLx ℒ v [a]) B := fun a => by
    funext B
    obtain ⟨d2, e2⟩ := hasFDerivAt_Wx (μ := μ) hj hq hℒ (φ := fun _ => 1) contDiff_const B
    have hp := (Wx_pos hμ hj hq hℒ B).ne'
    have h := ((d2.hasFDerivAt.log hp).const_sub c).fderiv
    simp only [itD]
    rw [funext hH, h]
    simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, e2, Mx, DLx]
    field_simp
  have two : ∀ a b, itD v H [b, a] = fun B => -Mx μ jm q ℒ (DLx ℒ v [b, a]) B +
      Mx μ jm q ℒ (DLx ℒ v [a]) B * Mx μ jm q ℒ (DLx ℒ v [b]) B := fun a b => by
    funext B
    rw [itD, one a]
    obtain ⟨d, e⟩ := dM [a] B
    have h := d.hasFDerivAt.fun_neg.fderiv
    beta_reduce
    rw [h, _root_.neg_apply, e]
    simp only [DLx]
    ring
  match L with
  | [] => exact absurd rfl hL
  | [a] => rw [one]; rfl
  | [b, a] => rw [two]; rfl
  | [c', b, a] =>
    rw [itD, two a b]
    obtain ⟨d1, e1⟩ := dM [b, a] B
    obtain ⟨d2, e2⟩ := dM [a] B
    obtain ⟨d3, e3⟩ := dM [b] B
    have h := (d1.hasFDerivAt.fun_neg.fun_add (d2.hasFDerivAt.fun_mul d3.hasFDerivAt)).fderiv
    beta_reduce
    rw [h]
    simp only [_root_.add_apply, _root_.neg_apply, _root_.smul_apply, smul_eq_mul, e1, e2, e3, kapL]
    simp only [DLx]
    ring
  | _ :: _ :: _ :: _ :: _ => simp at hL3; omega

end Abstract

end YMFlow.M2.Proofs.OnEvent
