module

public import KPZ.Proofs.Sec05.Gauss.PeriodicFactor
public import KPZ.Proofs.Sec05.Gauss.ContactField

/-!
Periodization and lifting of the two-contact vector field.
-/

open Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology

namespace KPZ

/-- The periodic inverse-distance weight of a contact. -/
@[expose] public noncomputable def gaussPeriodicContactWeight (l : ℝ≥0∞) (ε : ℝ) (z : Plane) : ℝ :=
  periodize l (gaussContactCutoff ε) z

public theorem gauss_periodicContactWeight_nonneg (l : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) (x : Plane) :
    0 ≤ gaussPeriodicContactWeight l ε x :=
  tsum_nonneg fun _ => gauss_contactCutoff_nonneg hε _

public theorem gauss_periodicContactWeight_smooth {l : ℝ≥0∞} (hl : 2 ≤ l.toReal)
    {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (gaussPeriodicContactWeight l ε) := by
  apply contDiff_iff_contDiffAt.2
  intro x
  rcases gauss_lattice_local_translates hl x with ⟨β, hβ⟩ | hX
  · have hloc := gauss_periodize_eq_single hβ (fun _ => gauss_contactCutoff_zero ε)
    exact ((gauss_contactCutoff_smooth hε).comp (contDiff_id.sub
      (contDiff_const (c := (β : Plane))))).contDiffAt.congr_of_eventuallyEq hloc
  · exact contDiffAt_const.congr_of_eventuallyEq
      (gauss_periodize_eq_zero hX (fun _ => gauss_contactCutoff_zero ε))

private noncomputable def field (l : ℝ≥0∞) (ε : ℝ) (p : Plane × Plane) : Plane × Plane :=
  ∑' β : lattice l × lattice l,
    gaussTwoContactCutoffField ε (p.1 - β.1, p.2 - β.2)

private theorem field_local {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) (ε : ℝ) (p : Plane × Plane) :
    (∃ (β γ : lattice l),
      field l ε =ᶠ[𝓝 p] (fun q => gaussTwoContactCutoffField ε (q.1 - β, q.2 - γ)) ∧
        gaussPeriodicContactWeight l ε p.1 = gaussContactCutoff ε (p.1 - β) ∧
        gaussPeriodicContactWeight l ε p.2 = gaussContactCutoff ε (p.2 - γ)) ∨
      (field l ε =ᶠ[𝓝 p] fun _ => 0) ∧
        (gaussPeriodicContactWeight l ε p.1 = 0 ∨ gaussPeriodicContactWeight l ε p.2 = 0) := by
  classical
  rcases gauss_lattice_local_translates hl p.1 with ⟨β, hβ⟩ | h₁
  · rcases gauss_lattice_local_translates hl p.2 with ⟨γ, hγ⟩ | h₂
    · refine Or.inl ⟨β, γ, ?_, ?_, ?_⟩
      · filter_upwards [continuous_fst.continuousAt.eventually hβ,
          continuous_snd.continuousAt.eventually hγ] with q hq₁ hq₂
        refine tsum_eq_single (β, γ) fun δ hδ => gauss_twoContactCutoff_zero ε _ ?_
        by_cases h : δ.1 = β
        · exact Or.inr (hq₂ δ.2 (fun h' => hδ (Prod.ext h h')))
        · exact Or.inl (hq₁ δ.1 h)
      · exact (gauss_periodize_eq_single hβ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds
      · exact (gauss_periodize_eq_single hγ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds
    · refine Or.inr ⟨?_, Or.inr
        (gauss_periodize_eq_zero h₂ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds⟩
      filter_upwards [continuous_snd.continuousAt.eventually h₂] with q hq
      have hz (δ : lattice l × lattice l) :
          gaussTwoContactCutoffField ε (q.1 - δ.1, q.2 - δ.2) = 0 :=
        gauss_twoContactCutoff_zero ε _ (Or.inr (hq δ.2))
      simp only [field, hz, tsum_zero]
  · refine Or.inr ⟨?_, Or.inl
      (gauss_periodize_eq_zero h₁ (fun _ => gauss_contactCutoff_zero ε)).eq_of_nhds⟩
    filter_upwards [continuous_fst.continuousAt.eventually h₁] with q hq
    have hz (δ : lattice l × lattice l) :
        gaussTwoContactCutoffField ε (q.1 - δ.1, q.2 - δ.2) = 0 :=
      gauss_twoContactCutoff_zero ε _ (Or.inl (hq δ.1))
    simp only [field, hz, tsum_zero]

private theorem field_smooth {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (field l ε) := by
  apply contDiff_iff_contDiffAt.2
  intro p
  rcases field_local hl ε p with ⟨β, γ, he, _, _⟩ | ⟨he, _⟩
  · have hd : ContDiff ℝ ∞ (fun q : Plane × Plane => (q.1 - β, q.2 - γ)) :=
      (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
    exact ((gauss_twoContactCutoff_smooth hε).comp hd).contDiffAt.congr_of_eventuallyEq he
  · exact contDiffAt_const.congr_of_eventuallyEq he

private theorem field_norm_le {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) {ε : ℝ} (hε : 0 < ε)
    (p : Plane × Plane) :
    ‖field l ε p‖ ≤ min (gaussPeriodicContactWeight l ε p.1) (gaussPeriodicContactWeight l ε p.2) := by
  rcases field_local hl ε p with ⟨β, γ, he, h₁, h₂⟩ | ⟨he, _⟩
  · rw [he.eq_of_nhds, h₁, h₂]
    exact gauss_twoContactCutoff_norm_le hε _
  · rw [he.eq_of_nhds, norm_zero]
    exact le_min (gauss_periodicContactWeight_nonneg l hε _) (gauss_periodicContactWeight_nonneg l hε _)

private theorem field_divergence {l : ℝ≥0∞} (hl : 2 ≤ l.toReal) {ε : ℝ} (hε : 0 < ε)
    {C : ℝ} (hC : 0 ≤ C)
    (hdiv : ∀ p : Plane × Plane, gaussContactCutoff ε p.1 * gaussContactCutoff ε p.2 / 2 - C ≤
      gaussDivergence (gaussTwoContactCutoffField ε) p) (p : Plane × Plane) :
    gaussPeriodicContactWeight l ε p.1 * gaussPeriodicContactWeight l ε p.2 / 2 - C ≤
      gaussDivergence (field l ε) p := by
  rcases field_local hl ε p with ⟨β, γ, he, h₁, h₂⟩ | ⟨he, hz⟩
  · rw [h₁, h₂, gaussDivergence, he.fderiv_eq]
    have hF := (gauss_twoContactCutoff_smooth hε).differentiable (by simp)
      (p - ((β : Plane), (γ : Plane)))
    have hd := hF.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const ((β : Plane), (γ : Plane)))
    have hEq : (fun q : Plane × Plane => gaussTwoContactCutoffField ε (q.1 - β, q.2 - γ)) =
        gaussTwoContactCutoffField ε ∘ fun q => id q - ((β : Plane), (γ : Plane)) := rfl
    rw [hEq, hd.fderiv, ContinuousLinearMap.comp_id]
    exact hdiv (p - ((β : Plane), (γ : Plane)))
  · rcases hz with h | h <;>
      simp only [h, gaussDivergence, he.fderiv_eq, fderiv_const_apply, zero_mul,
        mul_zero, zero_div, zero_sub] <;>
      change -C ≤ LinearMap.trace ℝ (Plane × Plane) 0 <;>
      rw [map_zero] <;> exact neg_nonpos.mpr hC

/-- Lifting the periodic two-contact field gives pointwise bounds on its norm
and divergence in configuration space. -/
public theorem gauss_lifted_contact_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ≥0∞}, 2 ≤ l.toReal → ∀ {ε : ℝ}, 0 < ε →
      ∀ (D : E →L[ℝ] Plane × Plane) (L : Plane × Plane →L[ℝ] E),
        Function.RightInverse L D → ∀ c : Plane × Plane, ∃ B : E → E,
        ContDiff ℝ ∞ B ∧ ∀ x : E,
          let t := gaussPeriodicContactWeight l ε (D x - c).1
          let s := gaussPeriodicContactWeight l ε (D x - c).2
          ‖B x‖ ≤ ‖L‖ * min t s ∧ t * s / 2 - C ≤ gaussDivergence B x := by
  obtain ⟨C, hC, hc⟩ := gauss_twoContactCutoff_divergence
  refine ⟨C, hC, ?_⟩
  intro l hl ε hε D L hL c
  let B (y : E) := L (field l ε (D y - c))
  have hs := field_smooth hl hε
  refine ⟨B, L.contDiff.comp (hs.comp (D.contDiff.sub contDiff_const)), ?_⟩
  intro x
  dsimp only
  constructor
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (field_norm_le hl hε _) (norm_nonneg _))
  · unfold B
    rw [gauss_divergence_lift D L hL (field l ε) c x (hs.differentiable (by simp) _)]
    exact field_divergence hl hε hC (hc ε hε) (D x - c)

end KPZ
