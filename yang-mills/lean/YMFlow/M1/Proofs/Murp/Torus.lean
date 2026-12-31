module

public import YMFlow.M1.Statements.Large
public import YMFlow.M1.Statements.Volume
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Torus facts for Statement 9.4

Translation invariance of Wilson's law on the torus, the periodic extension commutes with
translations, reflection and gauge transformations, and `refl_L ∘ sh_{L,-e_4} = (·)^R`.
-/

public section

namespace YMFlow.M1.Murp

open YMFlow MeasureTheory

variable {N : ℕ}

/-- The bijection of the links induced by a translation. -/
def linkShift (L : ℕ+) (x : Pt (Torus L)) : Link (Torus L) ≃ Link (Torus L) :=
  Equiv.prodCongr (Equiv.addRight x) (Equiv.refl _)

theorem translate_eq_piCongrLeft (L : ℕ+) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    translate x U =
      MeasurableEquiv.piCongrLeft (fun _ : Link (Torus L) => SU N) (linkShift L x).symm U := by
  funext e
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, linkShift, translate, Equiv.piCongrLeft']
  rfl

theorem measurePreserving_translate (L : ℕ+) (x : Pt (Torus L)) :
    MeasurePreserving (fun U : Field (Torus L) (SU N) => translate x U)
      (haarField L) (haarField L) := by
  haveI := isProbabilityMeasure_haarSU N
  have h := measurePreserving_piCongrLeft (α := fun _ : Link (Torus L) => SU N)
    (fun _ : Link (Torus L) => haarSU N) (linkShift L x).symm
  have e : (fun U : Field (Torus L) (SU N) => translate x U) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link (Torus L) => SU N) (linkShift L x).symm) :=
    funext fun U => translate_eq_piCongrLeft L x U
  rw [e]
  exact h

theorem hol_translate (L : ℕ+) (x : Pt (Torus L)) (U : Field (Torus L) (SU N))
    (p : Plaq (Torus L)) : hol (translate x U) p = hol U (p.1 + x, p.2) := by
  simp only [hol, translate]
  rw [add_right_comm p.1 (unit p.2.1.1) x, add_right_comm p.1 (unit p.2.1.2) x]

theorem wilsonAction_translate (L : ℕ+) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) :
    wilsonAction (translate x U) = wilsonAction U := by
  unfold wilsonAction
  simp_rw [hol_translate]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.addRight x) (Equiv.refl _)) _ _ fun p => rfl

/-- Wilson's law is invariant under translations of the torus. -/
theorem integral_wilsonLaw_translate (L : ℕ+) (β : ℝ) (x : Pt (Torus L))
    (G : Field (Torus L) (SU N) → ℝ) :
    ∫ U, G (translate x U) ∂wilsonLaw L β = ∫ U, G U ∂wilsonLaw L β := by
  have hmp := measurePreserving_translate (N := N) L x
  have hme : MeasurableEmbedding fun U : Field (Torus L) (SU N) => translate x U := by
    rw [funext (translate_eq_piCongrLeft L x)]
    exact (MeasurableEquiv.piCongrLeft (fun _ : Link (Torus L) => SU N)
      (linkShift L x).symm).measurableEmbedding
  unfold wilsonLaw
  rw [integral_tilted, integral_tilted]
  simp only [smul_eq_mul]
  have key := hmp.integral_comp hme
    (fun U : Field (Torus L) (SU N) => (Real.exp (-(β * wilsonAction U)) /
      ∫ V : Field (Torus L) (SU N), Real.exp (-(β * wilsonAction V)) ∂haarField L) * G U)
  rw [← key]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp [wilsonAction_translate]

theorem apply_proj (L : ℕ+) (x : Pt ℤ) :
    (reflSym L 3 0).apply (proj L x) = proj L (reflect4.apply x) := by
  funext k
  by_cases hk : k = 3 <;> simp [Sym.apply, Sym.sgn, reflSym, reflect4, proj, hk]

theorem applyLink_proj (L : ℕ+) (e : Link ℤ) :
    (reflSym L 3 0).applyLink (projLink L e) =
      (projLink L (reflect4.applyLink e).1, (reflect4.applyLink e).2) := by
  obtain ⟨x, i⟩ := e
  have h1 : ∀ (y : Pt ℤ) (i : Dir), proj L y - unit i = proj L (y - unit i) := by
    intro y i
    funext k
    by_cases hk : k = i <;> simp [proj, unit, hk]
  have hp : ∀ j, (reflSym L 3 0).perm j = j := fun _ => rfl
  have hp' : ∀ j, reflect4.perm j = j := fun _ => rfl
  have hf : ∀ j, (reflSym L 3 0).flip j = decide (j = 3) := fun _ => rfl
  have hf' : ∀ j, reflect4.flip j = decide (j = 3) := fun _ => rfl
  simp only [Sym.applyLink, hp, hp', hf, hf', apply_proj, projLink]
  by_cases hi : i = 3
  · simp [hi]
    exact h1 _ 3
  · simp [hi]

theorem periodic_refl (L : ℕ+) (U : Field (Torus L) (SU N)) :
    periodic L ((reflSym L 3 0).pull U) = reflect4.pull (periodic L U) := by
  funext e
  simp only [periodic, Sym.pull, applyLink_proj]

theorem apply_reflT (L : ℕ+) (x : Pt (Torus L)) :
    (reflSym L 3 0).apply x - unit 3 = (LinkRP.reflT L).apply x := by
  funext k
  by_cases hk : k = 3
  · subst hk
    simp [Sym.apply, Sym.sgn, reflSym, LinkRP.reflT, unit]
    ring
  · simp [Sym.apply, Sym.sgn, reflSym, LinkRP.reflT, unit, hk]

theorem refl_translate (L : ℕ+) (V : Field (Torus L) (SU N)) :
    (reflSym L 3 0).pull (translate (-unit 3) V) = (LinkRP.reflT L).pull V := by
  funext ⟨x, i⟩
  have hp : ∀ j, (reflSym L 3 0).perm j = j := fun _ => rfl
  have hp' : ∀ j, (LinkRP.reflT L).perm j = j := fun _ => rfl
  have hf : ∀ j, (reflSym L 3 0).flip j = decide (j = 3) := fun _ => rfl
  have hf' : ∀ j, (LinkRP.reflT L).flip j = decide (j = 3) := fun _ => rfl
  have h := apply_reflT L x
  by_cases hi : i = 3
  · subst hi
    simp only [Sym.pull, Sym.applyLink, hp, hp', hf, hf', translate, ← h]
    simp [sub_eq_add_neg, add_assoc]
  · simp only [Sym.pull, Sym.applyLink, hp, hp', hf, hf', translate, ← h]
    simp [hi, sub_eq_add_neg]

end YMFlow.M1.Murp
