module

public import KPZ.Proofs.Sec07.Ordered.Translation

/-! Ordered entries depend only on the joint law of their endpoints and increment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace KPZ.OrderedProof

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {P' : Measure Ω'} {μ : Measure Height}

variable {X Y : Ω → Height} {I : Ω → ℝ}
variable {X' Y' : Ω' → Height} {I' : Ω' → ℝ}

/-- The joint law of the two states and the real increment. -/
def incrementLaw (P : Measure Ω) (X Y : Ω → Height) (I : Ω → ℝ) :
    Measure (Height × Height × ℝ) :=
  P.map (fun ω => (X ω, Y ω, I ω))

theorem incrementLaw_integral (hX : Measurable X) (hY : Measurable Y) (hI : Measurable I)
    (hX' : Measurable X') (hY' : Measurable Y') (hI' : Measurable I')
    (h : incrementLaw P X Y I = incrementLaw P' X' Y' I')
    {f : Height × Height × ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (X ω, Y ω, I ω) ∂P) = ∫ ω, f (X' ω, Y' ω, I' ω) ∂P' := by
  calc
    _ = ∫ x, f x ∂incrementLaw P X Y I :=
      ordered_integral_preserving ⟨hX.prodMk (hY.prodMk hI), rfl⟩ hf
    _ = ∫ x, f x ∂incrementLaw P' X' Y' I' := by rw [h]
    _ = _ := (ordered_integral_preserving ⟨hX'.prodMk (hY'.prodMk hI'), rfl⟩ hf).symm

theorem Entries.copy (e : Entries P μ X Y I)
    (hX : Measurable X) (hY : Measurable Y) (hI : Measurable I)
    (hX' : Measurable X') (hY' : Measurable Y') (hI' : Measurable I')
    (h : incrementLaw P X Y I = incrementLaw P' X' Y' I') :
    ∃ e' : Entries P' μ X' Y' I', e'.action = e.action := by
  have hm (g : Lp ℝ 2 μ) := (Lp.stronglyMeasurable g).measurable
  let e' : Entries P' μ X' Y' I' := ⟨e.minus, e.plus, e.transition,
    fun g => (e.minus_pair g).trans (incrementLaw_integral hX hY hI hX' hY' hI' h
      ((hm g |>.comp measurable_fst).mul measurable_snd.snd)),
    fun g => (e.plus_pair g).trans (incrementLaw_integral hX hY hI hX' hY' hI' h
      (measurable_snd.snd.mul ((hm g).comp measurable_snd.fst))),
    fun f g => (e.transition_pair f g).trans (incrementLaw_integral hX hY hI hX' hY' hI' h
      (((hm f).comp measurable_fst).mul ((hm g).comp measurable_snd.fst)))⟩
  have hs : (∫ ω, I ω ^ 2 ∂P) = ∫ ω, I' ω ^ 2 ∂P' :=
    incrementLaw_integral hX hY hI hX' hY' hI' h (measurable_snd.snd.pow_const 2)
  exact ⟨e', funext fun _ => by simp only [Entries.action, e', hs]⟩

theorem memLp_of_map_eq {A : Type} [MeasurableSpace A] {F : Ω → A} {F' : Ω' → A}
    (hF : Measurable F) (hF' : Measurable F') (h : P.map F = P'.map F')
    {f : A → ℝ} (hf : Measurable f) (hL : MemLp (f ∘ F) 2 P) :
    MemLp (f ∘ F') 2 P' := by
  have hL' := (memLp_map_measure_iff hf.aestronglyMeasurable hF.aemeasurable).2 hL
  rw [h] at hL'
  exact (memLp_map_measure_iff hf.aestronglyMeasurable hF'.aemeasurable).1 hL'

end KPZ.OrderedProof
