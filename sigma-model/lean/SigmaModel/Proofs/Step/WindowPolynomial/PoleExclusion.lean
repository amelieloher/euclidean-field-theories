module

public import SigmaModel.Defs.Step.Terms

/-! # Pole exclusion in the formal exponent (L1926, L1949–L1963)
The scalar product of the pole with itself is represented by the constant one. -/

public section

namespace SigmaModel.WindowPolynomial

open Classical

variable {X X' : Type}

private def poleLetter : Sym2 (Leg X X') := s(.pole, .pole)

private def NoPole (F : Formal X X') : Prop :=
  ∀ j m, m poleLetter ≠ 0 → MvPowerSeries.coeff m (PowerSeries.coeff j F) = 0

private theorem np_zero : NoPole (0 : Formal X X') := by
  intro j m hm
  simp

private theorem np_one : NoPole (1 : Formal X X') := by
  intro j m hm
  have h : m ≠ 0 := fun e => hm (by simp [e])
  rw [PowerSeries.coeff_one]
  split <;> simp [MvPowerSeries.coeff_one, h]

private theorem np_add {F H : Formal X X'} (hf : NoPole F) (hh : NoPole H) :
    NoPole (F + H) := by
  intro j m hm
  simp [hf j m hm, hh j m hm]

private theorem np_neg {F : Formal X X'} (hf : NoPole F) : NoPole (-F) := by
  intro j m hm
  simp [hf j m hm]

private theorem np_sub {F H : Formal X X'} (hf : NoPole F) (hh : NoPole H) :
    NoPole (F - H) := by
  rw [sub_eq_add_neg]
  exact np_add hf (np_neg hh)

private theorem np_smul {F : Formal X X'} (hf : NoPole F) (c : ℝ) :
    NoPole (c • F) := by
  intro j m hm
  simp [hf j m hm]

private theorem np_mul {F H : Formal X X'} (hf : NoPole F) (hh : NoPole H) :
    NoPole (F * H) := by
  intro j m hm
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have he := congrArg (fun f : Sym2 (Leg X X') →₀ ℕ => f poleLetter)
    (Finset.mem_antidiagonal.mp hq)
  by_cases h : q.1 poleLetter = 0
  · have h' : q.2 poleLetter ≠ 0 := by
      intro hz
      apply hm
      simpa [Finsupp.add_apply, h, hz] using he.symm
    rw [hh _ _ h', mul_zero]
  · rw [hf _ _ h, zero_mul]

private theorem np_pow {F : Formal X X'} (hf : NoPole F) (k : ℕ) : NoPole (F ^ k) := by
  induction k with
  | zero => simpa using (np_one : NoPole (1 : Formal X X'))
  | succ k ih => rw [pow_succ]; exact np_mul ih hf

private theorem np_sum {ι : Type*} (S : Finset ι) (F : ι → Formal X X')
    (hf : ∀ i ∈ S, NoPole (F i)) : NoPole (∑ i ∈ S, F i) := by
  intro j m hm
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi j m hm

private theorem np_prod {ι : Type*} (S : Finset ι) (F : ι → Formal X X')
    (hf : ∀ i ∈ S, NoPole (F i)) : NoPole (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (np_one : NoPole (1 : Formal X X'))
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact np_mul (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

private theorem np_tsum {ι : Type*} (F : ι → Formal X X')
    (hf : ∀ i, NoPole (F i)) : NoPole (formalSum F) := by
  intro j m hm
  rw [formalSum, PowerSeries.coeff_mk]
  change (∑' i, MvPowerSeries.coeff m (PowerSeries.coeff j (F i))) = 0
  simp [hf _ j m hm]

private theorem np_g : NoPole (formalG : Formal X X') := by
  intro j m hm
  have h : m ≠ 0 := fun e => hm (by simp [e])
  rw [formalG, PowerSeries.coeff_X]
  split <;> simp [MvPowerSeries.coeff_one, h]

private theorem np_C_letter (a b : Leg X X') : NoPole (PowerSeries.C (letter a b)) := by
  intro j m hm
  rw [PowerSeries.coeff_C]
  split
  · have h : m ≠ 0 := fun e => hm (by simp [e])
    cases a <;> cases b <;>
      simp only [letter, letterPoly, MvPolynomial.coe_one, MvPolynomial.coe_zero,
        MvPolynomial.coe_X, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
    all_goals simp [h]
    all_goals
      intro he
      subst m
      apply hm
      simp [poleLetter]
  · simp

private def NPVec (U : FormalVec X X') : Prop := ∀ a, NoPole (U a)

private theorem nv_leg (a : Leg X X') : NPVec (legVec a) := by
  intro b
  classical
  by_cases h : b = a
  · subst b
    simpa [legVec] using (np_one : NoPole (1 : Formal X X'))
  · simpa [legVec, h] using (np_zero : NoPole (0 : Formal X X'))

private theorem nv_add {U W : FormalVec X X'} (hu : NPVec U) (hw : NPVec W) :
    NPVec (U + W) := fun a => np_add (hu a) (hw a)

private theorem nv_neg {U : FormalVec X X'} (hu : NPVec U) : NPVec (-U) :=
  fun a => np_neg (hu a)

private theorem nv_sub {U W : FormalVec X X'} (hu : NPVec U) (hw : NPVec W) :
    NPVec (U - W) := fun a => np_sub (hu a) (hw a)

private theorem nv_smul {F : Formal X X'} {U : FormalVec X X'}
    (hf : NoPole F) (hu : NPVec U) : NPVec (F • U) :=
  fun a => np_mul hf (hu a)

private theorem np_dot {U W : FormalVec X X'} (hu : NPVec U) (hw : NPVec W) :
    NoPole (formalDot U W) :=
  np_tsum _ fun p => np_mul (np_mul (hu p.1) (hw p.2)) (np_C_letter _ _)

private theorem nv_tang {T U : FormalVec X X'} (ht : NPVec T) (hu : NPVec U) :
    NPVec (formalTang T U) :=
  nv_sub hu (nv_smul (np_dot ht hu) ht)

private theorem nv_ker {ι κ : Type*} (K : ι → κ → ℝ) (U : κ → FormalVec X X')
    (hu : ∀ k, NPVec (U k)) (i : ι) : NPVec (kerVec K U i) :=
  fun a => np_tsum _ fun k => np_smul (hu k a) _

private theorem np_sqrt {F : Formal X X'} (hf : NoPole F) : NoPole (formalSqrt F) := by
  unfold formalSqrt
  exact np_sub (np_sub (np_sub np_one (np_smul hf _)) (np_smul (np_pow hf 2) _))
    (np_smul (np_pow hf 3) _)

private theorem np_invSqrt {F : Formal X X'} (hf : NoPole F) : NoPole (formalInvSqrt F) := by
  unfold formalInvSqrt
  exact np_add (np_add (np_add np_one (np_smul hf _)) (np_smul (np_pow hf 2) _))
    (np_smul (np_pow hf 3) _)

private theorem np_halfLog {F : Formal X X'} (hf : NoPole F) : NoPole (formalHalfLog F) := by
  unfold formalHalfLog
  exact np_add (np_add (np_smul hf _) (np_smul (np_pow hf 2) _)) (np_smul (np_pow hf 3) _)

private theorem nv_outSpin (Y : X') : NPVec (outSpin (X := X) Y) := by
  unfold outSpin
  exact nv_add (nv_smul (np_sqrt (np_mul (np_pow np_g 2) (np_C_letter _ _))) (nv_leg _))
    (nv_smul np_g (nv_leg _))

section Step

variable [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem nv_ref (x : X) : NPVec (I.ref x) := nv_outSpin _

private theorem nv_dual (f : RowOf X') : NPVec (I.dual f) :=
  nv_ker _ _ nv_outSpin f

private theorem nv_carry (h : RowOf X ⊕ X') : NPVec (I.carry h) :=
  nv_ker _ _ (nv_dual I) h

private theorem nv_physicalAt (q : X → FormalVec X X') (d : X' → FormalVec X X')
    (hq : ∀ x, NPVec (q x)) (hd : ∀ Y, NPVec (d Y)) (h : RowOf X ⊕ X') :
    NPVec (I.physicalAt q d h) := by
  unfold FormalInput.physicalAt
  apply nv_sub _ (nv_carry I h)
  cases h with
  | inl r => exact nv_ker _ _ hq r
  | inr Y => exact nv_sub (nv_outSpin Y) (hd Y)

private theorem nv_offset (h : RowOf X ⊕ X') : NPVec (I.offset h) :=
  nv_physicalAt I _ _ (nv_ref I) nv_outSpin h

private theorem nv_mean (x : X) : NPVec (I.mean x) := by
  unfold FormalInput.mean
  apply nv_neg
  apply nv_tang (nv_ref I x)
  apply nv_ker
  intro y
  exact nv_tang (nv_ref I y) (nv_ker _ _ (nv_offset I) y)

private theorem nv_residual (h : RowOf X ⊕ X') : NPVec (I.residual h) :=
  nv_add (nv_ker _ _ (nv_mean I) h) (nv_offset I h)

private theorem nv_chart (x : X) : NPVec (I.chart x) :=
  nv_add (nv_mean I x) (nv_smul np_g (nv_tang (nv_ref I x) (nv_leg _)))

private theorem nv_fineSpin (x : X) : NPVec (I.fineSpin x) :=
  nv_add (nv_smul (np_sqrt (np_dot (nv_chart I x) (nv_chart I x))) (nv_ref I x))
    (nv_chart I x)

private theorem nv_blockMean (Y : X') : NPVec (I.blockMean Y) :=
  nv_ker _ _ (nv_fineSpin I) Y

private theorem nv_blockDir (Y : X') : NPVec (I.blockDir Y) :=
  nv_smul (np_invSqrt (np_sub np_one (np_dot (nv_blockMean I Y) (nv_blockMean I Y))))
    (nv_blockMean I Y)

private theorem nv_physical (h : RowOf X ⊕ X') : NPVec (I.physical h) :=
  nv_physicalAt I _ _ (nv_fineSpin I) (nv_blockDir I) h

private theorem np_crossTerm (f : RowOf X') : NoPole (I.crossTerm f) := by
  unfold FormalInput.crossTerm
  apply np_dot (nv_dual I f)
  apply nv_sub _ (nv_dual I f)
  apply nv_ker
  intro h
  cases h with
  | inl r => exact nv_ker _ _ (nv_fineSpin I) r
  | inr Y => exact nv_sub (nv_outSpin Y) (nv_blockDir I Y)

private theorem np_normalTerm (h : RowOf X' ⊕ X') : NoPole (I.normalTerm h) :=
  np_smul (np_dot (nv_ker _ _ (nv_dual I) h) (nv_ker _ _ (nv_dual I) h)) _

private theorem np_defectTerm (f : RowOf X') : NoPole (I.defectTerm f) := by
  unfold FormalInput.defectTerm
  apply np_smul
  exact np_dot (nv_dual I f) (nv_sub (nv_sub (nv_dual I f)
    (nv_ker _ _ (nv_carry I) f)) (nv_ker _ _ (nv_ker _ _ (nv_dual I)) f))

private theorem nv_relative (o : X) (r : Site 0 0) : NPVec (I.relative o r) :=
  nv_tang (nv_fineSpin I o) (nv_fineSpin I _)

private theorem np_square (o : X) : NoPole (I.square o) := by
  unfold FormalInput.square
  apply np_smul
  apply np_sum
  intro i hi
  exact np_add (np_dot (nv_relative I o _) (nv_relative I o _))
    (np_dot (nv_relative I o _) (nv_relative I o _))

private theorem np_polyAt (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    NoPole (I.polyAt o r) := by
  unfold FormalInput.polyAt
  apply np_sub
  · apply np_smul
    apply np_sum
    intro γ hγ
    apply np_prod
    intro i hi
    exact np_dot (nv_relative I o _) (nv_relative I o _)
  · split
    · exact np_smul (np_square I o) _
    · exact np_zero

private theorem np_radial (x y : X) : NoPole (I.radial x y) :=
  np_smul (np_dot (nv_sub (nv_ref I x) (nv_ref I y)) (nv_sub (nv_ref I x) (nv_ref I y))) _

private theorem np_covRadial (x y : X) : NoPole (I.covRadial x y) :=
  np_tsum _ fun z => np_smul (np_radial I z y) _

private theorem np_mixed (U : X → FormalVec X X') (hu : ∀ x, NPVec (U x)) (w : X) :
    NoPole (I.mixed U w) :=
  np_tsum _ fun x => np_smul (np_dot (nv_ref I w) (hu x)) _

private theorem np_tangentForm (U : X → FormalVec X X') (hu : ∀ x, NPVec (U x)) (x : X) :
    NoPole (I.tangentForm U x) := by
  unfold FormalInput.tangentForm
  apply np_tsum
  intro w
  apply np_mul (np_smul (np_dot (nv_ref I w) (hu x)) _)
  apply np_tsum
  intro z
  apply np_sub (np_smul (np_mixed I U hu z) _)
  exact np_tsum _ fun w' => np_mul (np_covRadial I w w') (np_smul (np_mixed I U hu z) _)

private theorem np_exponentAt (Y : X') : NoPole (I.exponentAt Y) := by
  unfold FormalInput.exponentAt
  apply np_sub
  · apply np_add
    · apply np_sub
      · apply np_sub
        · apply np_sub
          · apply np_sub
            · apply np_mul (np_pow np_g 2)
              exact np_tsum _ fun x => np_smul (np_halfLog (np_dot (nv_chart I x)
                (nv_chart I x))) _
            · exact np_tsum _ fun f => np_smul (np_add (np_crossTerm I f) (np_defectTerm I f)) _
          · exact np_tsum _ fun h => np_smul (np_normalTerm I h) _
        · apply np_sum
          intro p hp
          apply np_mul (np_pow np_g _)
          exact np_tsum _ fun o => np_smul (np_tsum _ fun r => np_smul (np_polyAt I o r) _) _
      · apply np_smul
        apply np_tsum
        intro h
        have hv := nv_add (nv_ker I.full _ (nv_chart I) h) (nv_offset I h)
        exact np_smul (np_add (np_sub (np_dot (nv_physical I h) (nv_physical I h))
          (np_dot hv hv)) (np_dot (nv_residual I h) (nv_residual I h))) _
    · apply np_smul
      apply np_mul (np_pow np_g 2)
      exact np_tsum _ fun x => np_smul (np_sub (np_covRadial I x x)
        (np_smul (np_tsum _ fun z => np_mul (np_covRadial I x z) (np_covRadial I z x)) _)) _
  · apply np_smul
    exact np_tsum _ fun y => np_smul (np_sub (np_tangentForm I _ (nv_chart I) y)
      (np_tangentForm I _ (nv_mean I) y)) _

/-- The distinguished pole-pole letter cannot occur in a monomial of an exponent term. -/
theorem term_pole_excluded (Y : X') (j : ℕ) (m : Sym2 (Leg X X') →₀ ℕ)
    (h : MvPowerSeries.coeff m (I.term j Y) ≠ 0) :
    m s(Leg.pole, Leg.pole) = 0 := by
  by_contra hm
  exact h (np_exponentAt I Y (j + 2) m hm)

end Step

end SigmaModel.WindowPolynomial
