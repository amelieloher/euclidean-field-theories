module

public import SigmaModel.Proofs.FormCalc.Restrict.CodiffSmooth
public import SigmaModel.Proofs.Bg.Forms.Smoothing.Proof
public import SigmaModel.Proofs.Bg.Forms.Graph.ExtGraphClosed

/-! The closed adjoint on forms supported in the child region (L4836–L4840, L5924–L5927). -/

public section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

namespace SigmaModel.FormCalc.Restrict

open Bg FibreFields

variable {𝕜 : Type} [RCLike 𝕜] {n p t w : ℕ} (R : Region n t w)

private theorem adjoint_of_smooth {ι : Type} [Fintype ι] {ν : Measure (Config ι n)}
    [IsFiniteMeasure ν] (sp : ι → ℝ) (V : FormSp 𝕜 ν (p + 1)) (f : FormSp 𝕜 ν p)
    (h : ∀ a : Smooth 𝕜 ι n p,
      ⟪f, cls ν a.val⟫_𝕜 = ⟪V, cls ν (a.ext sp)⟫_𝕜) :
    GraphAdjoint (extGraph 𝕜 ν sp p) V f := by
  let S : Set (WithLp 2 (FormSp 𝕜 ν p × FormSp 𝕜 ν (p + 1))) :=
    {P | ⟪f, P.fst⟫_𝕜 = ⟪V, P.snd⟫_𝕜}
  have hS : IsClosed S := isClosed_eq (by fun_prop) (by fun_prop)
  change (extGraph 𝕜 ν sp p : Set _) ⊆ S
  rw [extGraph_eq_closure]
  apply closure_minimal _ hS
  rintro _ ⟨a, rfl⟩
  obtain ⟨hV, hT, _⟩ := testPair_class ν sp a
  obtain ⟨hV', hT', _⟩ := (SmoothFormClass.proof 𝕜 ι n p a sp).2.2 ν
  have heV : (testPair ν sp a).fst = cls ν a.val := Subtype.ext (Lp.ext (hV.trans hV'.symm))
  have heT : (testPair ν sp a).snd = cls ν (a.ext sp) := Subtype.ext (Lp.ext (hT.trans hT'.symm))
  change ⟪f, (testPair ν sp a).fst⟫_𝕜 = ⟪V, (testPair ν sp a).snd⟫_𝕜
  rw [heV, heT]
  exact h a

/-- Exterior derivatives in omitted spins pair to zero with a form supported in the child. -/
theorem Region.adjoint_inside (sp : R.Q → ℝ) (V : FormSp 𝕜 R.ν (p + 1))
    (f : FormSp 𝕜 R.ν p) (hG : GraphAdjoint (extGraph 𝕜 R.ν sp p) V f)
    (W : Config R.Q n → Idx R.Q n (p + 1) → 𝕜) (hV : IsClass V W)
    (hW : ∀ q I, (∃ k, (I k).1.val ∉ R.Y) → W q I = 0) :
    GraphAdjoint (extGraph 𝕜 R.ν (R.insideSpeed sp) p) V f := by
  apply adjoint_of_smooth
  intro a
  obtain ⟨_, ha, hga⟩ := (SmoothFormClass.proof 𝕜 R.Q n p a sp).2.2 R.ν
  obtain ⟨_, hb, _⟩ := (SmoothFormClass.proof 𝕜 R.Q n p a (R.insideSpeed sp)).2.2 R.ν
  have h := hG _ hga
  change ⟪f, cls R.ν a.val⟫_𝕜 = ⟪V, cls R.ν (a.ext sp)⟫_𝕜 at h
  rw [h]
  rw [(FieldClass.proof 𝕜 R.Q n (p + 1) R.ν).2.1 _ _ _ _ hV ha |>.2,
    (FieldClass.proof 𝕜 R.Q n (p + 1) R.ν).2.1 _ _ _ _ hV hb |>.2]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro q
  apply Finset.sum_congr rfl
  intro I _
  by_cases hI : ∃ k, (I k).1.val ∉ R.Y
  · simp [hW q I hI]
  · have he : a.ext sp q I = a.ext (R.insideSpeed sp) q I := by
      unfold Smooth.ext
      exact Finset.sum_congr rfl fun k _ => by
        have hk : (I k).1.val ∈ R.Y := by
          by_contra hn
          exact hI ⟨k,hn⟩
        simp [Region.insideSpeed,hk]
    rw [he]

private theorem codiff_class {ι : Type} [Fintype ι] {U : (ι → Amb n) → ℝ}
    (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (sp : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)) :
    IsClass (cls (expLaw U) (a.codiff U sp)) (a.codiff U sp) ∧ Continuous (a.codiff U sp) := by
  let := Bg.Codifferential.finite_expLaw hU.continuous
  obtain ⟨b, hb⟩ := (SmoothFormCodiff.proof 𝕜 ι n p U hU sp a).1
  rw [← hb]
  exact ⟨((SmoothFormClass.proof 𝕜 ι n p b sp).2.2 (expLaw U)).1,
    (SmoothFormClass.proof 𝕜 ι n p b sp).2.1⟩

private theorem codiff_shift {ι : Type} [Fintype ι] (U : (ι → Amb n) → ℝ) (c : ℝ)
    (sp : ι → ℝ) (a : Smooth 𝕜 ι n (p + 1)) :
    a.codiff (fun u => U u + c) sp = a.codiff U sp := by
  funext q I
  simp only [Smooth.codiff, fderiv_add_const]

private theorem approximate_adjoint {ι : Type} [Fintype ι] (hn : 2 ≤ n)
    {U : (ι → Amb n) → ℝ} (hU : ContDiff ℝ (↑(⊤ : ℕ∞)) U) (sp : ι → ℝ)
    (V : FormSp 𝕜 (expLaw U) (p + 1)) (f : FormSp 𝕜 (expLaw U) p)
    (hG : GraphAdjoint (extGraph 𝕜 (expLaw U) sp p) V f) :
    ∃ a : ℕ → Smooth 𝕜 ι n (p + 1),
      Summable (fun k => ‖cls (expLaw U) (a k).val - V‖ ^ 2) ∧
      Summable (fun k => ‖cls (expLaw U) ((a k).codiff U sp) - f‖ ^ 2) := by
  obtain ⟨M, hM, hstrong, hg⟩ := FormSmoothing.proof 𝕜 ι n hn U hU
  obtain ⟨g, hg', hlim⟩ := (hg p sp f V).2 hG
  choose b hb using fun k => hM (p + 1) k V
  have he (k : ℕ) : g k = cls (expLaw U) ((b k).codiff U sp) := by
    have hh := hg' k
    rw [hb k] at hh
    have hh' := (SmoothFormCodiff.proof 𝕜 ι n p U hU sp (b k)).2
    apply (ExtGraphClosed.proof 𝕜 ι n p U hU sp).2.1.eq_of_inner_left 𝕜
    rintro v ⟨t, ht⟩
    exact (hh (WithLp.toLp 2 (v,t)) ht).trans (hh' (WithLp.toLp 2 (v,t)) ht).symm
  have hVlim : Tendsto (fun k => cls (expLaw U) (b k).val) atTop (𝓝 V) :=
    (hstrong (p + 1) V).congr hb
  have hflim : Tendsto (fun k => cls (expLaw U) ((b k).codiff U sp)) atTop (𝓝 f) :=
    hlim.congr he
  have h (k : ℕ) : ∃ j,
      ‖cls (expLaw U) (b j).val - V‖ < (1 / 2 : ℝ) ^ k ∧
      ‖cls (expLaw U) ((b j).codiff U sp) - f‖ < (1 / 2 : ℝ) ^ k := by
    have hv := tendsto_iff_norm_sub_tendsto_zero.mp hVlim
    have hf := tendsto_iff_norm_sub_tendsto_zero.mp hflim
    exact ((hv.eventually_lt_const (by positivity : 0 < (1 / 2 : ℝ) ^ k)).and
      (hf.eventually_lt_const (by positivity : 0 < (1 / 2 : ℝ) ^ k))).exists
  choose j hj using h
  have hs : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  refine ⟨fun k => b (j k), ?_, ?_⟩
  · apply hs.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    have hone : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [(hj k).1, norm_nonneg (cls (expLaw U) (b (j k)).val - V)]
  · apply hs.of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    have hone : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [(hj k).2, norm_nonneg (cls (expLaw U) ((b (j k)).codiff U sp) - f)]

private theorem parent_approximate (sp : R.Q → ℝ) (V : FormSp 𝕜 R.ν (p + 1))
    (f : FormSp 𝕜 R.ν p) (hG : GraphAdjoint (extGraph 𝕜 R.ν sp p) V f) :
    ∃ a : ℕ → Smooth 𝕜 R.Q n (p + 1),
      Summable (fun k => ‖cls R.ν (a k).val - V‖ ^ 2) ∧
      Summable (fun k => ‖cls R.ν ((a k).codiff (bondPotential R.β R.Q R.η) sp) - f‖ ^ 2) ∧
      (∀ k, IsClass (cls R.ν ((a k).codiff (bondPotential R.β R.Q R.η) sp))
          ((a k).codiff (bondPotential R.β R.Q R.η) sp) ∧
        Continuous ((a k).codiff (bondPotential R.β R.Q R.η) sp)) := by
  obtain ⟨c,hc⟩ := condLaw_potential (by have := R.hn; omega) R.β R.Q R.η
  let U := bondPotential R.β R.Q R.η
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => U u + c) :=
    (bondPotential_smooth R.β R.Q R.η).add contDiff_const
  have he : R.ν = expLaw (fun u => U u + c) := hc
  change ∃ a : ℕ → Smooth 𝕜 R.Q n (p + 1),
      Summable (fun k => ‖cls R.ν (a k).val - V‖ ^ 2) ∧
      Summable (fun k => ‖cls R.ν ((a k).codiff U sp) - f‖ ^ 2) ∧
      (∀ k, IsClass (cls R.ν ((a k).codiff U sp)) ((a k).codiff U sp) ∧
        Continuous ((a k).codiff U sp))
  generalize hν : R.ν = ν at V f hG he ⊢
  clear hν
  subst ν
  obtain ⟨a,ha,hb⟩ := approximate_adjoint R.hn hU sp V f hG
  simp_rw [codiff_shift] at hb
  refine ⟨a,ha,hb,fun k => ?_⟩
  simpa only [codiff_shift] using codiff_class hU sp (a k)

private theorem child_adjoint (q : Config R.Q n) (sp : R.Q → ℝ)
    (a : Smooth 𝕜 R.Q n (p + 1)) :
    GraphAdjoint (extGraph 𝕜 (R.μ q) (sp ∘ R.s) p)
      (cls (R.μ q) (R.restrictField a.val q))
      (cls (R.μ q) (R.restrictField (a.codiff (bondPotential R.β R.Q R.η)
        (R.insideSpeed sp)) q)) := by
  rw [← R.pull_val, ← R.pull_codiff]
  obtain ⟨c,hc⟩ := condLaw_potential (by have := R.hn; omega) R.β R.Y (R.g q)
  let U := bondPotential R.β R.Y (R.g q)
  have hU : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun u => U u + c) :=
    (bondPotential_smooth R.β R.Y (R.g q)).add contDiff_const
  have he : R.μ q = expLaw (fun u => U u + c) := hc
  rw [he]
  simpa only [codiff_shift] using (SmoothFormCodiff.proof 𝕜 R.Y n p _ hU (sp ∘ R.s) (R.pull q a)).2

theorem Region.adjoint_restrict (sp : R.Q → ℝ)
    (V : FormSp 𝕜 R.ν (p + 1)) (f : FormSp 𝕜 R.ν p)
    (hG : GraphAdjoint (extGraph 𝕜 R.ν sp p) V f)
    (W : Config R.Q n → Idx R.Q n (p + 1) → 𝕜) (hW : Measurable W) (hV : IsClass V W)
    (hSupp : ∀ q I, (∃ k, (I k).1.val ∉ R.Y) → W q I = 0)
    (D : Config R.Q n → Idx R.Q n p → 𝕜) (hD : Measurable D) (hf : IsClass f D) :
    ∀ᵐ q ∂R.ν, GraphAdjoint (extGraph 𝕜 (R.μ q) (sp ∘ R.s) p)
      (cls (R.μ q) (R.restrictField W q)) (cls (R.μ q) (R.restrictField D q)) := by
  have hi := R.adjoint_inside sp V f hG W hV hSupp
  obtain ⟨a,ha,hb,hc⟩ := parent_approximate R (R.insideSpeed sp) V f hi
  have hv := R.ae_restrict_classes_limit (fun k => (a k).val) W _ V
    (fun k => (SmoothFormClass.proof 𝕜 R.Q n (p + 1) (a k) sp).2.1.measurable) hW
    (fun k => ((SmoothFormClass.proof 𝕜 R.Q n (p + 1) (a k) sp).2.2 R.ν).1) hV ha
  have hfd := R.ae_restrict_classes_limit
    (fun k => (a k).codiff (bondPotential R.β R.Q R.η) (R.insideSpeed sp)) D _ f
    (fun k => (hc k).2.measurable) hD (fun k => (hc k).1) hf hb
  filter_upwards [hv, hfd] with q hq hq'
  intro P hP
  have he (k : ℕ) := child_adjoint R q sp (a k) P hP
  exact tendsto_nhds_unique
    ((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hq')
    (((continuous_inner.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp
      hq).congr fun k => (he k).symm)

end SigmaModel.FormCalc.Restrict
