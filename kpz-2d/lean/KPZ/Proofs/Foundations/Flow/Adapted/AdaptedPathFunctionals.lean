module

public import KPZ.Statements.Foundations.Adapted
import KPZ.Proofs.Foundations.Flow.Adapted.JointTime
import KPZ.Proofs.Foundations.Locality.Series
import KPZ.Proofs.Foundations.Profile.Covariance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adaptedness of tests of path laws

The regional series has the same value almost surely as the ambient noise at each
supported test. Fubini transfers this equality to the path integrals and then to time.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ.Foundations

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type*} [MeasurableSpace Ω] {ξ : NoiseSpace l → Ω → ℝ}
variable {n : ℕ} {G : ℝ → (Fin n → Path) → ℝ}

private noncomputable def testIntegrand (η : Mollifier) (d v : ℝ) {l : ℝ≥0∞}
    {Ω : Type*} {n : ℕ} (ξ : NoiseSpace l → Ω → ℝ) (G : ℝ → (Fin n → Path) → ℝ)
    (q : (ℝ × Ω) × (Fin n → Path)) : ℝ :=
  G q.1.1 q.2 * ∏ i, weight η d v ξ (Icc 0 q.1.1) (q.2 i) q.1.2

private theorem measurable_testIntegrand (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hG : Measurable (Function.uncurry G)) :
    Measurable (testIntegrand η d v ξ G) := by
  let A := (ℝ × Ω) × (Fin n → Path)
  have hg : Measurable (fun q : A => G q.1.1 q.2) :=
    hG.comp (measurable_fst.fst.prodMk measurable_snd)
  have hw0 : Measurable (fun p : (ℝ × Path) × Ω => weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2) :=
    measurable_weight_endTime (η := η) hd hv hl hξ 0
  have hw (i : Fin n) : Measurable (fun q : A => weight η d v ξ (Icc 0 q.1.1) (q.2 i) q.1.2) := by
    let j (q : A) : (ℝ × Path) × Ω := ((q.1.1, q.2 i), q.1.2)
    have hi : Measurable j :=
      (measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd)).prodMk
        measurable_fst.snd
    change Measurable ((fun p : (ℝ × Path) × Ω =>
      weight η d v ξ (Icc 0 p.1.1) p.1.2 p.2) ∘ j)
    exact hw0.comp hi
  change Measurable (fun q : A => G q.1.1 q.2 *
    ∏ i, weight η d v ξ (Icc 0 q.1.1) (q.2 i) q.1.2)
  exact hg.mul (Finset.measurable_prod Finset.univ fun i _ => hw i)

private theorem measurable_testAt_joint (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    (hξ : Measurable (Function.uncurry ξ)) (hG : Measurable (Function.uncurry G))
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] :
    Measurable (fun p : ℝ × Ω => testAt η d v ξ p.1 Λ (G p.1) p.2) :=
  (StronglyMeasurable.integral_prod_right' (ν := Λ)
    (measurable_testIntegrand (η := η) hd hv hl hξ hG).stronglyMeasurable).measurable

private theorem profile_supported_endTime (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {r t : ℝ} (hrt : r ≤ t) (X : Path) :
    ∀ᵐ p ∂spaceTimeMeasure l, p ∉ Icc 0 t ×ˢ (univ : Set Plane) →
      pathProfile η d v l (Icc 0 r) X p = 0 := by
  have hfin : volume (Icc 0 r) < ∞ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  filter_upwards [Profile.ae_profile_eq η hd hv hl measurableSet_Icc hfin X] with p hp hout
  have hnot : p.1 ∉ Icc 0 r := fun hmem => hout ⟨⟨hmem.1, hmem.2.trans hrt⟩, mem_univ _⟩
  rw [hp, pathProfileFun, indicator_of_notMem hnot, mul_zero, zero_mul]

private theorem testAt_series_ae_eq (hd : 0 < d) (hv : 0 ≤ v) (hl : 0 < l)
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsWhiteNoise l ξ P)
    (hG : Measurable (Function.uncurry G)) (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ]
    {r t : ℝ} (hrt : r ≤ t) (E : Regional.Basis l (Icc 0 t ×ˢ (univ : Set Plane)))
    (hE : Measurable (Function.uncurry (E.series ξ))) :
    testAt η d v ξ r Λ (G r) =ᵐ[P] testAt η d v (E.series ξ) r Λ (G r) := by
  let f (X : Fin n → Path) (ω : Ω) := testIntegrand η d v ξ G ((r, ω), X)
  let g (X : Fin n → Path) (ω : Ω) := testIntegrand η d v (E.series ξ) G ((r, ω), X)
  have hmap : Measurable (fun q : (Fin n → Path) × Ω => ((r, q.2), q.1)) :=
    (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  have hf : Measurable (Function.uncurry f) :=
    (measurable_testIntegrand (η := η) hd hv hl hξ.measurable_uncurry hG).comp hmap
  have hg : Measurable (Function.uncurry g) :=
    (measurable_testIntegrand (η := η) hd hv hl hE hG).comp hmap
  have hX (X : Fin n → Path) : ∀ᵐ ω ∂P, f X ω = g X ω := by
    have h := ae_all_iff.2 (fun i : Fin n =>
      E.series_ae_eq hξ (profile_supported_endTime (η := η) hd hv hl hrt (X i)))
    filter_upwards [h] with ω hω
    unfold f g testIntegrand
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    unfold weight
    rw [hω i]
  filter_upwards [(Measure.ae_ae_comm (μ := Λ) (ν := P) (measurableSet_eq_fun hf hg)).mp
    (Eventually.of_forall hX)] with ω hω
  exact integral_congr_ae hω

private theorem measurable_prod_of_le {A B : Type*} [mA : MeasurableSpace A]
    {mB mB' : MeasurableSpace B} (h : mB ≤ mB') :
    @Measurable (A × B) (A × B) (mA.prod mB') (mA.prod mB) id := by
  let : MeasurableSpace B := mB'
  exact Measurable.prodMk measurable_fst
    ((measurable_id'' h).comp measurable_snd)

public theorem adaptedPathFunctionals : AdaptedPathFunctionals.Stmt := by
  intro η d v l hd hv hdl Ω mΩ P _ ξ hξ n Λ _ G hG _ t _
  have hl := (ENNReal.ofReal_pos.mpr hd).trans_le hdl
  let R := Icc 0 t ×ˢ (univ : Set Plane)
  obtain ⟨E⟩ := Regional.basis_nonempty (l := l) R
  let ξ' := E.series ξ
  have hE := E.measurable_series (ξ := ξ)
  have hR : noiseSigma ξ R ≤ mΩ := Regional.noiseSigma_le hξ
  have hE' : Measurable (Function.uncurry ξ') :=
    hE.comp (measurable_prod_of_le hR)
  let ψ (p : ℝ × Ω) := testAt η d v ξ' p.1 Λ (G p.1) p.2
  have hψ : Measurable[(inferInstance : MeasurableSpace ℝ).prod (noiseSigma ξ R)] ψ :=
    @measurable_testAt_joint η d v l Ω (noiseSigma ξ R) ξ' n G hd hv hl hE hG Λ _
  have hψ' : Measurable ψ := hψ.comp (measurable_prod_of_le hR)
  have heq (r : ℝ) (hr : r ≤ t) :
      testAt η d v ξ r Λ (G r) =ᵐ[P] fun ω => ψ (r, ω) :=
    testAt_series_ae_eq hd hv hl hξ hG Λ hr E hE'
  refine ⟨⟨fun ω => ψ (t, ω), ?_, heq t le_rfl⟩, ψ, hψ, ?_⟩
  · let : MeasurableSpace Ω := noiseSigma ξ R
    exact hψ.comp (measurable_const.prodMk measurable_id)
  · have hm := measurable_testAt_joint (η := η) hd hv hl hξ.measurable_uncurry hG Λ
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hψ')).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with r hr
    exact heq r hr.2

end KPZ.Foundations
