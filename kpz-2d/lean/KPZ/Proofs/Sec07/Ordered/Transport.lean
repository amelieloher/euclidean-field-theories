module

public import KPZ.Proofs.Sec07.Ordered.Law

/-! Transport of the ordered action through a measure-preserving change of field. -/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {μ ν : Measure Height}

theorem ordered_transport_exists {S R : Height → Height} (hS : MeasurePreserving S μ ν)
    (hR : Measurable R) (hRS : Function.LeftInverse R S) (hSR : Function.RightInverse R S) :
    ∃ T : Lp ℝ 2 ν ≃ₗ[ℝ] Lp ℝ 2 μ,
      ∀ f : Lp ℝ 2 ν, (fun x : Height => T f x) =ᵐ[μ] f ∘ S := by
  have hm : MeasurePreserving R ν μ := ⟨hR, by
    rw [← hS.map_eq, Measure.map_map hR hS.measurable,
      show R ∘ S = id from funext hRS, Measure.map_id]⟩
  let F := Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ S hS
  let G := Lp.compMeasurePreservingₗ (E := ℝ) (p := 2) ℝ R hm
  have hFG : F.comp G = LinearMap.id := by
    ext1 f
    change Lp.compMeasurePreserving S hS (Lp.compMeasurePreserving R hm f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hm.comp hS)] with x hx
    exact hx.trans (congrArg f (hRS x))
  have hGF : G.comp F = LinearMap.id := by
    ext1 f
    change Lp.compMeasurePreserving R hm (Lp.compMeasurePreserving S hS f) = f
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving f (hS.comp hm)] with x hx
    exact hx.trans (congrArg f (hSR x))
  exact ⟨LinearEquiv.ofLinearMap F G hFG hGF, fun f => Lp.coeFn_compMeasurePreserving f hS⟩

private theorem inner_transport {S : Height → Height} (hS : MeasurePreserving S μ ν)
    (T : Lp ℝ 2 ν ≃ₗ[ℝ] Lp ℝ 2 μ) (hT : ∀ f : Lp ℝ 2 ν, ⇑(T f) =ᵐ[μ] f ∘ S)
    (f g : Lp ℝ 2 ν) : ⟪T f, T g⟫_ℝ = ⟪f, g⟫_ℝ := by
  simp only [realLp_inner_eq_integral]
  refine (integral_congr_ae ?_).trans (ordered_integral_preserving hS
    ((Lp.stronglyMeasurable f).measurable.mul (Lp.stronglyMeasurable g).measurable))
  filter_upwards [hT f, hT g] with x hf hg
  exact congrArg₂ (· * ·) hf hg

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'}
variable {X Y : Ω → Height} {I : Ω → ℝ}
variable {X' Y' : Ω' → Height} {I' : Ω' → ℝ}

theorem Entries.transport {S : Height → Height} (hS : MeasurePreserving S μ ν)
    (T : Lp ℝ 2 ν ≃ₗ[ℝ] Lp ℝ 2 μ) (hT : ∀ f : Lp ℝ 2 ν, ⇑(T f) =ᵐ[μ] f ∘ S)
    (e : Entries P μ X Y I) (hX : MeasurePreserving X P μ) (hY : MeasurePreserving Y P μ)
    (hI : Measurable I) (hX' : Measurable X') (hY' : Measurable Y') (hI' : Measurable I')
    (h : incrementLaw P (S ∘ X) (S ∘ Y) I = incrementLaw P' X' Y' I') :
    ∃ e' : Entries P' ν X' Y' I',
      e'.action = (fun z => (z.1, T.symm z.2.1, z.2.2)) ∘ e.action ∘
        (fun z => (z.1, T z.2.1, z.2.2)) := by
  have hint := inner_transport hS T hT
  have hlaw {f : Height × Height × ℝ → ℝ} (hf : Measurable f) :
      (∫ ω, f (S (X ω), S (Y ω), I ω) ∂P) = ∫ ω, f (X' ω, Y' ω, I' ω) ∂P' :=
    incrementLaw_integral (hS.measurable.comp hX.measurable) (hS.measurable.comp hY.measurable)
      hI hX' hY' hI' h hf
  let Q := T.symm.toLinearMap.comp (e.transition.comp T.toLinearMap)
  have hm (g : Lp ℝ 2 ν) := (Lp.stronglyMeasurable g).measurable
  have hminus (g : Lp ℝ 2 ν) : ⟪g, T.symm e.minus⟫_ℝ = ∫ ω, g (X' ω) * I' ω ∂P' := by
    rw [← hint, LinearEquiv.apply_symm_apply, e.minus_pair]
    refine (integral_congr_ae ?_).trans (hlaw (((hm g).comp measurable_fst).mul measurable_snd.snd))
    filter_upwards [hX.quasiMeasurePreserving.ae (hT g)] with ω hw
    exact congrArg (· * I ω) hw
  have hplus (g : Lp ℝ 2 ν) : ⟪T.symm e.plus, g⟫_ℝ = ∫ ω, I' ω * g (Y' ω) ∂P' := by
    rw [← hint, LinearEquiv.apply_symm_apply, e.plus_pair]
    refine (integral_congr_ae ?_).trans (hlaw (measurable_snd.snd.mul ((hm g).comp measurable_snd.fst)))
    filter_upwards [hY.quasiMeasurePreserving.ae (hT g)] with ω hw
    exact congrArg (I ω * ·) hw
  have hQ (f g : Lp ℝ 2 ν) : ⟪f, Q g⟫_ℝ = ∫ ω, f (X' ω) * g (Y' ω) ∂P' := by
    change ⟪f, T.symm (e.transition (T g))⟫_ℝ = _
    rw [← hint, LinearEquiv.apply_symm_apply, e.transition_pair]
    refine (integral_congr_ae ?_).trans (hlaw
      (((hm f).comp measurable_fst).mul ((hm g).comp measurable_snd.fst)))
    filter_upwards [hX.quasiMeasurePreserving.ae (hT f), hY.quasiMeasurePreserving.ae (hT g)]
      with ω hf hg
    exact congrArg₂ (· * ·) hf hg
  let e' : Entries P' ν X' Y' I' := ⟨T.symm e.minus, T.symm e.plus, Q, hminus, hplus, hQ⟩
  have hs : (∫ ω, I ω ^ 2 ∂P) = ∫ ω, I' ω ^ 2 ∂P' := hlaw (measurable_snd.snd.pow_const 2)
  refine ⟨e', funext fun z => ?_⟩
  simp only [Entries.action, e', Function.comp_apply, Q, hs, LinearMap.comp_apply,
    LinearEquiv.coe_coe, map_add, map_smul]
  rw [← hint (T.symm e.plus) z.2.1, LinearEquiv.apply_symm_apply]

end KPZ.OrderedProof
