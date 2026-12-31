module

public import YMFlow.M1.Proofs.Sbar.Lift
import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus08

@[expose] public section

noncomputable section

namespace YMFlow.M1.Sbar

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {L : ℕ+}

theorem pdist_anc_le {X : Finset (Link (Torus L))} (hX : X.Nonempty) {e : Link (Torus L)}
    (he : e ∈ X) : pdist e.1 (anc X).1 ≤ sdiam X :=
  Lib.Torus.ldist_le_sdiam he (anc_mem hX)

theorem sdiam_liftSet_le {X : Finset (Link (Torus L))} (hX : X.Nonempty)
    (h10 : 10 * sdiam X ≤ (L : ℕ)) : sdiam (liftSet X) ≤ sdiam X := by
  unfold sdiam
  refine Finset.sup_le fun ee hee => ?_
  obtain ⟨e1, e2⟩ := ee
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hee
  simp only at h1 h2
  unfold liftSet at h1 h2
  rw [Finset.mem_image] at h1 h2
  obtain ⟨e, he, rfl⟩ := h1
  obtain ⟨e', he', rfl⟩ := h2
  have := Lib.Torus.pdist_liftBase (anc X).1 e.1 e'.1 (sdiam X) h10 (pdist_anc_le hX he) (pdist_anc_le hX he')
  have h3 : ldist e e' ≤ sdiam X := Lib.Torus.ldist_le_sdiam he he'
  show pdist (Lib.Torus.liftBase (anc X).1 e.1) (Lib.Torus.liftBase (anc X).1 e'.1) ≤ _
  rw [this]
  exact h3

theorem dOrigin_liftSet_le {X : Finset (Link (Torus L))} (hX : X.Nonempty)
    (h10 : 10 * sdiam X ≤ (L : ℕ)) : dOrigin (liftSet X) ≤ sdiam X := by
  unfold dOrigin
  refine max_le (sdiam_liftSet_le hX h10) (Finset.sup_le fun f hf => ?_)
  unfold liftSet at hf
  rw [Finset.mem_image] at hf
  obtain ⟨e, he, rfl⟩ := hf
  show pdist (Lib.Torus.liftBase (anc X).1 e.1) 0 ≤ _
  rw [Lib.Torus.pdist_liftBase_zero]
  exact pdist_anc_le hX he

theorem card_liftSet_le (X : Finset (Link (Torus L))) : (liftSet X).card ≤ X.card :=
  Finset.card_image_le

theorem et_gauge {c C : ℝ} {Cj : ℕ → ℝ} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) (X : Finset (Link (Torus L))) (hX : X.Nonempty)
    (h10 : 10 * sdiam X ≤ (L : ℕ)) (hL4 : 4 ≤ (L : ℕ)) : GaugeInv (et d.E X) := by
  intro g V
  unfold et
  set a := anc X with ha
  have key : ∀ e ∈ X, (gaugeAct g V ∘ liftNear a) e =
      gaugeAct (fun y : Pt (Torus L) => g (Lib.Torus.liftBase a.1 y)) (V ∘ liftNear a) e := by
    intro e he
    have hu := Lib.Torus.liftBase_add_unit a.1 e.1 e.2 (sdiam X) h10 hL4 (pdist_anc_le hX he)
    simp only [Function.comp_apply, gaugeAct, Link.tgt, Lib.Torus.liftNear_fst, Lib.Torus.liftNear_snd]
    rw [hu]
  have h1 := d.E_dep X _ _ key
  rw [h1]
  exact d.E_gauge X _ _

end YMFlow.M1.Sbar
