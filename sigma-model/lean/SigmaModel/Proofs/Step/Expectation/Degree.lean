module

public import SigmaModel.Statements.Step.Formal

/-!
# FormalDegree
The weighted coefficient filtration for the formal algebra and Gaussian means
(L1926, L1947-L1960).
-/

public section

namespace SigmaModel
namespace ExpectationDegree

open Classical Finset

variable {X X' : Type}

private def legWeight : Leg X X' → ℕ
  | .pole => 0
  | _ => 1

private def weight (s : Sym2 (Leg X X')) : ℕ :=
  s.lift ⟨fun a b => legWeight a + legWeight b, fun _ _ => add_comm _ _⟩

private theorem degree_add (m l : Sym2 (Leg X X') →₀ ℕ) :
    legDegree (m + l) = legDegree m + legDegree l := by
  change (m + l).sum (fun s k => k * weight s) = _
  exact Finsupp.sum_add_index' (by simp) (by intros; rw [add_mul])

private theorem degree_zero : legDegree (0 : Sym2 (Leg X X') →₀ ℕ) = 0 := by
  simp [legDegree]

private theorem degree_single (s : Sym2 (Leg X X')) :
    legDegree (Finsupp.single s 1) = weight s := by
  change (Finsupp.single s 1).sum (fun t k => k * weight t) = _
  rw [Finsupp.sum_single_index (by simp), one_mul]

private def B (d : ℕ) (F : Gram X X') : Prop :=
  ∀ m, d < legDegree m → MvPowerSeries.coeff m F = 0

private theorem b_mono {d e : ℕ} {F : Gram X X'} (h : B d F) (hle : d ≤ e) :
    B e F := fun m hm => h m (lt_of_le_of_lt hle hm)

private theorem b_zero (d : ℕ) : B d (0 : Gram X X') := by
  intro m hm
  simp

private theorem b_one (d : ℕ) : B d (1 : Gram X X') := by
  intro m hm
  rw [MvPowerSeries.coeff_one, ite_eq_right]
  intro h
  subst m
  simp [degree_zero] at hm

private theorem b_add {d : ℕ} {F H : Gram X X'} (hf : B d F) (hh : B d H) :
    B d (F + H) := by
  intro m hm
  simp [hf m hm, hh m hm]

private theorem b_neg {d : ℕ} {F : Gram X X'} (hf : B d F) : B d (-F) := by
  intro m hm
  simp [hf m hm]

private theorem b_sub {d : ℕ} {F H : Gram X X'} (hf : B d F) (hh : B d H) :
    B d (F - H) := by
  rw [sub_eq_add_neg]
  exact b_add hf (b_neg hh)

private theorem b_smul {d : ℕ} {F : Gram X X'} (hf : B d F) (c : ℝ) :
    B d (c • F) := by
  intro m hm
  simp [hf m hm]

private theorem b_mul {d e : ℕ} {F H : Gram X X'} (hf : B d F) (hh : B e H) :
    B (d + e) (F * H) := by
  intro m hm
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hs := Finset.mem_antidiagonal.mp hp
  have hd := degree_add p.1 p.2
  rw [hs] at hd
  by_cases h : d < legDegree p.1
  · rw [hf _ h, zero_mul]
  · rw [hh _ (by omega), mul_zero]

private theorem b_sum {ι : Type*} {d : ℕ} (S : Finset ι) (F : ι → Gram X X')
    (hf : ∀ i ∈ S, B d (F i)) : B d (∑ i ∈ S, F i) := by
  intro m hm
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi m hm

private theorem b_tsum {ι : Type*} {d : ℕ} (F : ι → Gram X X')
    (hf : ∀ i, B d (F i)) : B d (gramSum F) := by
  intro m hm
  change (∑' i, MvPowerSeries.coeff m (F i)) = 0
  simp [hf _ m hm]

private theorem b_X (s : Sym2 (Leg X X')) : B (weight s) (MvPowerSeries.X s) := by
  intro m hm
  rw [MvPowerSeries.coeff_X, ite_eq_right]
  intro h
  subst m
  rw [degree_single] at hm
  exact (Nat.lt_irrefl _ hm).elim

private theorem b_letter (a b : Leg X X') :
    B (legWeight a + legWeight b) (letter a b) := by
  have h := b_X s(a,b)
  change B (legWeight a + legWeight b) _ at h
  cases a <;> cases b <;> simp only [letter, letterPoly,
    MvPolynomial.coe_one, MvPolynomial.coe_zero, MvPolynomial.coe_X]
  all_goals first | exact h | exact b_one _ | exact b_zero _

private def A (d : ℤ) (F : Formal X X') : Prop :=
  ∀ (j : ℕ) m, (j : ℤ) < (legDegree m : ℤ) + d → MvPowerSeries.coeff m (PowerSeries.coeff j F) = 0

private def V (U : FormalVec X X') (d : ℤ := 0) : Prop :=
  ∀ a, A (d + legWeight a) (U a)

private theorem a_zero (d : ℤ) : A d (0 : Formal X X') := by
  intro j m hm
  simp

private theorem a_one : A 0 (1 : Formal X X') := by
  intro j m hm
  rw [PowerSeries.coeff_one]
  split
  · rename_i h
    subst j
    exact b_one 0 m (by omega)
  · simp

private theorem a_add {d : ℤ} {F H : Formal X X'} (hf : A d F) (hh : A d H) :
    A d (F + H) := by
  intro j m hm
  simp [hf j m hm, hh j m hm]

private theorem a_neg {d : ℤ} {F : Formal X X'} (hf : A d F) : A d (-F) := by
  intro j m hm
  simp [hf j m hm]

private theorem a_sub {d : ℤ} {F H : Formal X X'} (hf : A d F) (hh : A d H) :
    A d (F - H) := by
  rw [sub_eq_add_neg]
  exact a_add hf (a_neg hh)

private theorem a_smul {d : ℤ} {F : Formal X X'} (hf : A d F) (c : ℝ) :
    A d (c • F) := by
  intro j m hm
  simp [hf j m hm]

private theorem a_mul {d e : ℤ} {F H : Formal X X'} (hf : A d F) (hh : A e H) :
    A (d + e) (F * H) := by
  intro j m hm
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_eq_zero
  intro p hp
  have hs := Finset.mem_antidiagonal.mp hp
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hd := degree_add q.1 q.2
  rw [Finset.mem_antidiagonal.mp hq] at hd
  by_cases h : (p.1 : ℤ) < (legDegree q.1 : ℤ) + d
  · rw [hf _ _ h, zero_mul]
  · rw [hh _ _ (by omega), mul_zero]

private theorem a_mul_zero {F H : Formal X X'} (hf : A 0 F) (hh : A 0 H) :
    A 0 (F * H) := by simpa using a_mul hf hh

private theorem a_pow {F : Formal X X'} (hf : A 0 F) (k : ℕ) : A 0 (F ^ k) := by
  induction k with
  | zero => simpa using (a_one : A 0 (1 : Formal X X'))
  | succ k ih => rw [pow_succ]; exact a_mul_zero ih hf

private theorem a_sum {ι : Type*} {d : ℤ} (S : Finset ι) (F : ι → Formal X X')
    (hf : ∀ i ∈ S, A d (F i)) : A d (∑ i ∈ S, F i) := by
  intro j m hm
  rw [map_sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi j m hm

private theorem a_prod {ι : Type*} (S : Finset ι) (F : ι → Formal X X')
    (hf : ∀ i ∈ S, A 0 (F i)) : A 0 (∏ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (a_one : A 0 (1 : Formal X X'))
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact a_mul_zero (hf a (by simp)) (ih fun i hi => hf i (by simp [hi]))

private theorem a_tsum {ι : Type*} {d : ℤ} (F : ι → Formal X X')
    (hf : ∀ i, A d (F i)) : A d (formalSum F) := by
  intro j m hm
  rw [formalSum, PowerSeries.coeff_mk]
  change (∑' i, MvPowerSeries.coeff m (PowerSeries.coeff j (F i))) = 0
  simp [hf _ j m hm]

private theorem a_g (d : ℤ) (hd : d ≤ 1) : A d (formalG : Formal X X') := by
  intro j m hm
  rw [formalG, PowerSeries.coeff_X]
  split
  · rename_i h
    subst j
    exact b_one 0 m (by omega)
  · simp

private theorem a_mul_C {d : ℤ} {e : ℕ} {F : Formal X X'} {P : Gram X X'}
    (hf : A (d + e) F) (hp : B e P) : A d (F * PowerSeries.C P) := by
  intro j m hm
  rw [PowerSeries.coeff_mul, map_sum]
  apply Finset.sum_eq_zero
  intro p he
  have hs := Finset.mem_antidiagonal.mp he
  rw [PowerSeries.coeff_C]
  split
  · rename_i hz
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro q hq
    have hdeg := degree_add q.1 q.2
    rw [Finset.mem_antidiagonal.mp hq] at hdeg
    by_cases h : (p.1 : ℤ) < (legDegree q.1 : ℤ) + (d + e)
    · rw [hf _ _ h, zero_mul]
    · rw [hp _ (by omega), mul_zero]
  · simp

private theorem a_dot {d e : ℤ} {U W : FormalVec X X'} (hu : V U d) (hw : V W e) :
    A (d + e) (formalDot U W) := by
  unfold formalDot
  apply a_tsum
  intro p
  apply a_mul_C (e := legWeight p.1 + legWeight p.2) _ (b_letter p.1 p.2)
  have h := a_mul (hu p.1) (hw p.2)
  rwa [show d + e + (↑(legWeight p.1 + legWeight p.2) : ℤ) =
      d + ↑(legWeight p.1) + (e + ↑(legWeight p.2)) by push_cast; ring]

private theorem v_add {d : ℤ} {U W : FormalVec X X'} (hu : V U d) (hw : V W d) :
    V (U + W) d := fun a => a_add (hu a) (hw a)

private theorem v_neg {d : ℤ} {U : FormalVec X X'} (hu : V U d) : V (-U) d :=
  fun a => a_neg (hu a)

private theorem v_sub {d : ℤ} {U W : FormalVec X X'} (hu : V U d) (hw : V W d) :
    V (U - W) d := fun a => a_sub (hu a) (hw a)

private theorem v_smul {d e : ℤ} {F : Formal X X'} {U : FormalVec X X'}
    (hf : A d F) (hu : V U e) : V (F • U) (d + e) := by
  intro a
  change A (d + e + legWeight a) (F * U a)
  rw [add_assoc]
  exact a_mul hf (hu a)

private theorem v_leg {d : ℤ} {a : Leg X X'} {F : Formal X X'}
    (hf : A (d + legWeight a) F) : V (F • legVec a) d := by
  intro b
  classical
  change A (d + legWeight b) (F * legVec a b)
  by_cases h : b = a
  · subst b
    simpa [legVec] using hf
  · simp [legVec, h, a_zero]

private theorem v_ker {ι κ : Type*} (K : ι → κ → ℝ) (U : κ → FormalVec X X')
    (hu : ∀ k, V (U k)) (i : ι) : V (kerVec K U i) :=
  fun a => a_tsum _ fun k => a_smul (hu k a) (K i k)

private theorem v_tang {d : ℤ} {T U : FormalVec X X'} (ht : V T) (hu : V U d) :
    V (formalTang T U) d := by
  have hd : A d (formalDot T U) := by simpa using a_dot ht hu
  exact v_sub hu (by simpa using v_smul hd ht)

private theorem a_dot_zero {U W : FormalVec X X'} (hu : V U) (hw : V W) :
    A 0 (formalDot U W) := by simpa using a_dot hu hw

private theorem v_smul_zero {F : Formal X X'} {U : FormalVec X X'}
    (hf : A 0 F) (hu : V U) : V (F • U) := by simpa using v_smul hf hu

private theorem a_sqrt {F : Formal X X'} (hf : A 0 F) : A 0 (formalSqrt F) := by
  unfold formalSqrt
  exact a_sub (a_sub (a_sub a_one (a_smul hf _)) (a_smul (a_pow hf 2) _))
    (a_smul (a_pow hf 3) _)

private theorem a_invSqrt {F : Formal X X'} (hf : A 0 F) : A 0 (formalInvSqrt F) := by
  unfold formalInvSqrt
  exact a_add (a_add (a_add a_one (a_smul hf _)) (a_smul (a_pow hf 2) _))
    (a_smul (a_pow hf 3) _)

private theorem a_halfLog {F : Formal X X'} (hf : A 0 F) : A 0 (formalHalfLog F) := by
  unfold formalHalfLog
  exact a_add (a_add (a_smul hf _) (a_smul (a_pow hf 2) _)) (a_smul (a_pow hf 3) _)

private theorem v_outSpin (Y : X') : V (outSpin (X := X) Y) := by
  unfold outSpin
  apply v_add
  · apply v_leg
    apply a_sqrt
    apply a_mul_C (e := 2)
    · rw [pow_two]
      exact a_mul (d := 1) (e := 1) (a_g 1 le_rfl) (a_g 1 le_rfl)
    · exact b_letter (.out Y) (.out Y)
  · exact v_leg (a_g 1 le_rfl)

private theorem v_noise (x : X) : V (legVec (X' := X') (.noise x)) (-1) := by
  have h : A (-1 + legWeight (.noise x : Leg X X')) (1 : Formal X X') := a_one
  simpa using v_leg h

section Step

variable [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')

private theorem v_ref (x : X) : V (I.ref x) := v_outSpin _

private theorem v_dual (f : RowOf X') : V (I.dual f) :=
  v_ker _ _ v_outSpin f

private theorem v_carry (h : RowOf X ⊕ X') : V (I.carry h) :=
  v_ker _ _ (v_dual I) h

private theorem v_physicalAt (q : X → FormalVec X X') (d : X' → FormalVec X X')
    (hq : ∀ x, V (q x)) (hd : ∀ Y, V (d Y)) (h : RowOf X ⊕ X') :
    V (I.physicalAt q d h) := by
  unfold FormalInput.physicalAt
  apply v_sub _ (v_carry I h)
  cases h with
  | inl r => exact v_ker _ _ hq r
  | inr Y => exact v_sub (v_outSpin Y) (hd Y)

private theorem v_offset (h : RowOf X ⊕ X') : V (I.offset h) :=
  v_physicalAt I _ _ (v_ref I) v_outSpin h

private theorem v_mean (x : X) : V (I.mean x) := by
  unfold FormalInput.mean
  apply v_neg
  apply v_tang (v_ref I x)
  apply v_ker
  intro y
  exact v_tang (v_ref I y) (v_ker _ _ (v_offset I) y)

private theorem v_residual (h : RowOf X ⊕ X') : V (I.residual h) :=
  v_add (v_ker _ _ (v_mean I) h) (v_offset I h)

private theorem v_chart (x : X) : V (I.chart x) := by
  unfold FormalInput.chart
  apply v_add (v_mean I x)
  have h := v_smul (a_g (X := X) (X' := X') 1 le_rfl) (v_tang (v_ref I x) (v_noise x))
  exact h

private theorem v_fineSpin (x : X) : V (I.fineSpin x) := by
  unfold FormalInput.fineSpin
  exact v_add (v_smul_zero (a_sqrt (a_dot_zero (v_chart I x) (v_chart I x))) (v_ref I x))
    (v_chart I x)

private theorem v_blockMean (Y : X') : V (I.blockMean Y) :=
  v_ker _ _ (v_fineSpin I) Y

private theorem v_blockDir (Y : X') : V (I.blockDir Y) := by
  unfold FormalInput.blockDir
  exact v_smul_zero (a_invSqrt (a_sub a_one (a_dot_zero (v_blockMean I Y) (v_blockMean I Y))))
    (v_blockMean I Y)

private theorem v_physical (h : RowOf X ⊕ X') : V (I.physical h) :=
  v_physicalAt I _ _ (v_fineSpin I) (v_blockDir I) h

private theorem a_crossTerm (f : RowOf X') : A 0 (I.crossTerm f) := by
  unfold FormalInput.crossTerm
  apply a_dot_zero (v_dual I f)
  apply v_sub _ (v_dual I f)
  apply v_ker
  intro h
  cases h with
  | inl r => exact v_ker _ _ (v_fineSpin I) r
  | inr Y => exact v_sub (v_outSpin Y) (v_blockDir I Y)

private theorem a_normalTerm (h : RowOf X' ⊕ X') : A 0 (I.normalTerm h) :=
  a_smul (a_dot_zero (v_ker _ _ (v_dual I) h) (v_ker _ _ (v_dual I) h)) _

private theorem a_defectTerm (f : RowOf X') : A 0 (I.defectTerm f) := by
  unfold FormalInput.defectTerm
  apply a_smul
  exact a_dot_zero (v_dual I f) (v_sub (v_sub (v_dual I f)
    (v_ker _ _ (v_carry I) f)) (v_ker _ _ (v_ker _ _ (v_dual I)) f))

private theorem v_relative (o : X) (r : Site 0 0) : V (I.relative o r) :=
  v_tang (v_fineSpin I o) (v_fineSpin I _)

private theorem a_square (o : X) : A 0 (I.square o) := by
  unfold FormalInput.square
  apply a_smul
  apply a_sum
  intro i hi
  exact a_add (a_dot_zero (v_relative I o _) (v_relative I o _))
    (a_dot_zero (v_relative I o _) (v_relative I o _))

private theorem a_polyAt (o : X) {h : ℕ} (r : Fin h → Site 0 0 × Site 0 0) :
    A 0 (I.polyAt o r) := by
  unfold FormalInput.polyAt
  apply a_sub
  · apply a_smul
    apply a_sum
    intro γ hγ
    apply a_prod
    intro i hi
    exact a_dot_zero (v_relative I o _) (v_relative I o _)
  · split
    · exact a_smul (a_square I o) _
    · exact a_zero _

private theorem a_radial (x y : X) : A 0 (I.radial x y) :=
  a_smul (a_dot_zero (v_sub (v_ref I x) (v_ref I y)) (v_sub (v_ref I x) (v_ref I y))) _

private theorem a_covRadial (x y : X) : A 0 (I.covRadial x y) :=
  a_tsum _ fun z => a_smul (a_radial I z y) _

private theorem a_mixed (U : X → FormalVec X X') (hu : ∀ x, V (U x)) (w : X) :
    A 0 (I.mixed U w) :=
  a_tsum _ fun x => a_smul (a_dot_zero (v_ref I w) (hu x)) _

private theorem a_tangentForm (U : X → FormalVec X X') (hu : ∀ x, V (U x)) (x : X) :
    A 0 (I.tangentForm U x) := by
  unfold FormalInput.tangentForm
  apply a_tsum
  intro w
  apply a_mul_zero (a_smul (a_dot_zero (v_ref I w) (hu x)) _)
  apply a_tsum
  intro z
  apply a_sub (a_smul (a_mixed I U hu z) _)
  exact a_tsum _ fun w' => a_mul_zero (a_covRadial I w w') (a_smul (a_mixed I U hu z) _)

private theorem a_exponentAt (Y : X') : A 0 (I.exponentAt Y) := by
  unfold FormalInput.exponentAt
  apply a_sub
  · apply a_add
    · apply a_sub
      · apply a_sub
        · apply a_sub
          · apply a_sub
            · apply a_mul_zero (a_pow (a_g 0 (by decide)) 2)
              exact a_tsum _ fun x => a_smul (a_halfLog
                (a_dot_zero (v_chart I x) (v_chart I x))) _
            · exact a_tsum _ fun f => a_smul (a_add (a_crossTerm I f) (a_defectTerm I f)) _
          · exact a_tsum _ fun h => a_smul (a_normalTerm I h) _
        · apply a_sum
          intro p hp
          apply a_mul_zero (a_pow (a_g 0 (by decide)) _)
          exact a_tsum _ fun o => a_smul (a_tsum _ fun r => a_smul (a_polyAt I o r) _) _
      · apply a_smul
        apply a_tsum
        intro h
        have hv := v_add (v_ker I.full _ (v_chart I) h) (v_offset I h)
        exact a_smul (a_add (a_sub (a_dot_zero (v_physical I h) (v_physical I h))
          (a_dot_zero hv hv)) (a_dot_zero (v_residual I h) (v_residual I h))) _
    · apply a_smul
      apply a_mul_zero (a_pow (a_g 0 (by decide)) 2)
      exact a_tsum _ fun x => a_smul (a_sub (a_covRadial I x x)
        (a_smul (a_tsum _ fun z => a_mul_zero (a_covRadial I x z) (a_covRadial I z x)) _)) _
  · apply a_smul
    exact a_tsum _ fun y => a_smul (a_sub (a_tangentForm I _ (v_chart I) y)
      (a_tangentForm I _ (v_mean I) y)) _

private theorem b_term (j : ℕ) (Y : X') : B (j + 2) (I.term j Y) := by
  intro m hm
  exact a_exponentAt I Y (j + 2) m (by omega)

end Step

open MvPolynomial

private abbrev P := MvPolynomial (Sym2 (Leg X X')) ℝ

private theorem b_poly_sum {ι : Type*} {d : ℕ} (S : Finset ι) (f : ι → P (X := X) (X' := X'))
    (hf : ∀ i ∈ S, B d ((f i : P) : Gram X X')) :
    B d ((∑ i ∈ S, f i : P) : Gram X X') := by
  intro m hm
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun i hi => by simpa only [MvPolynomial.coeff_coe] using hf i hi m hm

private theorem b_poly_smul {d : ℕ} {p : P (X := X) (X' := X')}
    (hp : B d (p : Gram X X')) (c : ℝ) : B d ((c • p : P) : Gram X X') := by
  rw [MvPolynomial.coe_smul]
  exact b_smul hp c

private theorem b_pderiv {d : ℕ} {p : P (X := X) (X' := X')}
    (hp : B d (p : Gram X X')) (s : Sym2 (Leg X X')) :
    B d ((pderiv s p : P) : Gram X X') := by
  intro m hm
  rw [MvPolynomial.coeff_coe, coeff_pderiv]
  have hz := hp (m + Finsupp.single s 1) (by rw [degree_add, degree_single]; omega)
  rw [MvPolynomial.coeff_coe] at hz
  rw [hz, zero_mul]

private theorem b_join (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    B (weight s + weight t) (letterJoin C s t : Gram X X') := by
  induction s using Sym2.ind with
  | _ a b =>
    induction t using Sym2.ind with
    | _ c d =>
      simp only [letterJoin, Sym2.lift₂_mk, MvPolynomial.coe_add,
        MvPolynomial.coe_smul]
      change B ((legWeight a + legWeight b) + (legWeight c + legWeight d)) _
      exact b_add (b_add (b_add
        (b_smul (b_mono (b_letter b d) (by omega)) _)
        (b_smul (b_mono (b_letter b c) (by omega)) _))
        (b_smul (b_mono (b_letter a d) (by omega)) _))
        (b_smul (b_mono (b_letter a c) (by omega)) _)

private theorem b_join_deriv {D : ℕ} {p : P (X := X) (X' := X')}
    (hp : B D (p : Gram X X')) (C : X → X → ℝ) (s t : Sym2 (Leg X X')) :
    B D ((letterJoin C s t * pderiv s (pderiv t p) : P) : Gram X X') := by
  intro m hm
  rw [MvPolynomial.coe_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have hd := degree_add q.1 q.2
  rw [Finset.mem_antidiagonal.mp hq] at hd
  by_cases h : weight s + weight t < legDegree q.1
  · rw [b_join C s t _ h, zero_mul]
  · rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_pderiv, coeff_pderiv]
    have hz := hp (q.2 + Finsupp.single s 1 + Finsupp.single t 1)
      (by rw [degree_add, degree_add, degree_single, degree_single]; omega)
    rw [MvPolynomial.coeff_coe] at hz
    simp [hz]

private theorem b_heat {D : ℕ} {p : P (X := X) (X' := X')}
    (hp : B D (p : Gram X X')) (n : ℕ) (C : X → X → ℝ) :
    B D (gramHeat n C p : Gram X X') := by
  unfold gramHeat
  rw [MvPolynomial.coe_add]
  apply b_add
  · exact b_poly_sum _ _ fun s _ => b_poly_smul (b_pderiv hp s) _
  · apply b_poly_smul
    exact b_poly_sum _ _ fun s _ => b_poly_sum _ _ fun t _ => b_join_deriv hp C s t

private theorem b_iterate {D : ℕ} {p : P (X := X) (X' := X')}
    (hp : B D (p : Gram X X')) (n : ℕ) (C : X → X → ℝ) (k : ℕ) :
    B D (((gramHeat n C)^[k] p : P) : Gram X X') := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact b_heat ih n C

private theorem b_monomial (m : Sym2 (Leg X X') →₀ ℕ) (c : ℝ) :
    B (legDegree m) ((monomial m c : P) : Gram X X') := by
  intro l hl
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_monomial, ite_eq_right]
  intro h
  subst l
  exact (Nat.lt_irrefl _ hl).elim

private theorem outer_monomial (m : Sym2 (Leg X X') →₀ ℕ) (c : ℝ) :
    (aeval (fun s => if IsOuter s then MvPolynomial.X s else 0)) (monomial m c : P) =
      if ∀ s ∈ m.support, IsOuter s then monomial m c else 0 := by
  classical
  rw [aeval_monomial]
  split
  · rename_i h
    rw [monomial_eq]
    congr 1
    unfold Finsupp.prod
    exact Finset.prod_congr rfl fun s hs => by simp only [ite_eq_left (h s hs)]
  · rename_i h
    push Not at h
    obtain ⟨s, hs, hn⟩ := h
    have hz : (m.prod fun i k => (if IsOuter i then MvPolynomial.X i else 0 : P) ^ k) = 0 := by
      unfold Finsupp.prod
      apply Finset.prod_eq_zero hs
      simp only [ite_eq_right hn, zero_pow (Finsupp.mem_support_iff.mp hs)]
    rw [hz, mul_zero]

private theorem b_outer {D : ℕ} {p : P (X := X) (X' := X')}
    (hp : B D (p : Gram X X')) :
    B D ((aeval (fun s => if IsOuter s then MvPolynomial.X s else 0) p : P) : Gram X X') := by
  classical
  rw [p.as_sum, map_sum]
  apply b_poly_sum
  intro m hm
  rw [outer_monomial]
  split
  · apply b_mono (b_monomial m _)
    by_contra! h
    have hz := hp m h
    rw [MvPolynomial.coeff_coe] at hz
    exact (MvPolynomial.mem_support_iff.mp hm) hz
  · rw [MvPolynomial.coe_zero]
    exact b_zero _

private theorem b_polyMean {D : ℕ} {p : P (X := X) (X' := X')}
    (hp : B D (p : Gram X X')) (n : ℕ) (C : X → X → ℝ) :
    B D (polyMean n C p : Gram X X') := by
  unfold polyMean
  apply b_outer
  apply b_poly_sum
  intro k hk
  exact b_poly_smul (b_iterate hp n C k) _

private theorem b_mean {D : ℕ} {F : Gram X X'} (hf : B D F) (n : ℕ) (C : X → X → ℝ) :
    B D (gramMean n C F) := by
  unfold gramMean
  apply b_tsum
  intro m
  by_cases h : D < legDegree m
  · rw [hf m h, zero_smul]
    exact b_zero _
  · exact b_smul (b_mono (b_polyMean (b_monomial m 1) n C) (by omega)) _

private theorem b_cov {d e : ℕ} {F H : Gram X X'} (hf : B d F) (hh : B e H)
    (n : ℕ) (C : X → X → ℝ) : B (d + e) (gramCov n C F H) := by
  unfold gramCov
  exact b_sub (b_mean (b_mul hf hh) n C) (b_mul (b_mean hf n C) (b_mean hh n C))

private theorem b_lowCoef [AddCommGroup X] [AddCommGroup X'] (I : FormalInput X X')
    (k : ℕ) (Y : X') : B (k + 4) (I.lowCoef k Y) := by
  unfold FormalInput.lowCoef FormalInput.avgNoise
  apply b_sub
  · exact b_neg (b_mono (b_mean (b_term I k Y) I.n I.ops.cov) (by omega))
  · apply b_smul
    apply b_tsum
    intro Z
    apply b_sum
    intro p hp
    have he := Finset.mem_antidiagonal.mp hp
    exact b_mono (b_cov (b_term I p.1 Y) (b_term I p.2 Z) I.n I.ops.cov) (by omega)

end ExpectationDegree

theorem FormalDegree.proof : FormalDegree.Stmt := by
  intro X X' _ _ I Y m
  constructor
  · intro j hj
    by_contra! h
    exact hj (ExpectationDegree.a_exponentAt I Y j m (by omega))
  · intro k hk
    by_contra! h
    exact hk (ExpectationDegree.b_lowCoef I k Y m h)

end SigmaModel
