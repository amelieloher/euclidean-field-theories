module

public import SigmaModel.Proofs.Step.FormalContraction.Wick
public import SigmaModel.Proofs.Step.FormalContraction.Jets

/-!
# Formal grading for the order cancellations (L1958–L1960)

The non-pole degree modulo two and the reduced alphabet are preserved by the formal algebra.
-/

@[expose] public section

namespace SigmaModel.FormalOrders

open Classical FormalContraction

variable {X X' : Type}

abbrev Monomial (X X' : Type) := Sym2 (Leg X X') →₀ ℕ

/-- The letters that survive the identities for the pole. -/
def Allowed (s : Sym2 (Leg X X')) : Prop :=
  s ≠ s(Leg.pole, Leg.pole) ∧ ∀ Y, s ≠ s(Leg.pole, Leg.out Y)

/-- Supported monomials have reduced letters and the indicated degree parity. -/
def GramGrade (d : ℕ) (F : Gram X X') : Prop :=
  ∀ m, MvPowerSeries.coeff m F ≠ 0 →
    legDegree m % 2 = d % 2 ∧ ∀ s ∈ m.support, Allowed s

theorem gramGrade_congr {d e : ℕ} {F : Gram X X'} (h : GramGrade d F)
    (he : d % 2 = e % 2) : GramGrade e F := by
  intro m hm
  exact ⟨(h m hm).1.trans he, (h m hm).2⟩

theorem gramGrade_zero (d : ℕ) : GramGrade d (0 : Gram X X') := by
  intro m hm
  simp at hm

theorem gramGrade_const (z : ℝ) : GramGrade 0 (MvPowerSeries.C z : Gram X X') := by
  intro m hm
  have h : m = 0 := by
    by_contra hn
    simp [MvPowerSeries.coeff_C, hn] at hm
  subst m
  simp [legDegree]

theorem gramGrade_one : GramGrade 0 (1 : Gram X X') := by
  simpa using (gramGrade_const (X := X) (X' := X') 1)

theorem gramGrade_add {d : ℕ} {F H : Gram X X'} (hF : GramGrade d F)
    (hH : GramGrade d H) : GramGrade d (F + H) := by
  intro m hm
  by_cases hf : MvPowerSeries.coeff m F = 0
  · exact hH m (by simpa [hf] using hm)
  · exact hF m hf

theorem gramGrade_neg {d : ℕ} {F : Gram X X'} (hF : GramGrade d F) :
    GramGrade d (-F) := by
  intro m hm
  exact hF m (by simpa using hm)

theorem gramGrade_smul {d : ℕ} {F : Gram X X'} (hF : GramGrade d F) (z : ℝ) :
    GramGrade d (z • F) := by
  intro m hm
  rw [MvPowerSeries.coeff_smul] at hm
  exact hF m (right_ne_zero_of_mul hm)

theorem gramGrade_mul {d e : ℕ} {F H : Gram X X'} (hF : GramGrade d F)
    (hH : GramGrade e H) : GramGrade (d + e) (F * H) := by
  intro m hm
  rw [MvPowerSeries.coeff_mul] at hm
  obtain ⟨⟨a,b⟩, hab, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  obtain ⟨ha, ha'⟩ := hF a (left_ne_zero_of_mul hn)
  obtain ⟨hb, hb'⟩ := hH b (right_ne_zero_of_mul hn)
  have he : a + b = m := Finset.mem_antidiagonal.mp hab
  rw [← he, legDegree_add, Finsupp.support_add_eq_union]
  refine ⟨by omega, ?_⟩
  intro s hs
  exact (Finset.mem_union.mp hs).elim (ha' s) (hb' s)

theorem gramGrade_sum {ι : Type*} {d : ℕ} {F : ι → Gram X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, GramGrade d (F i)) : GramGrade d (∑ i ∈ S, F i) := by
  intro m hm
  rw [map_sum] at hm
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact hF i hi m h

theorem gramGrade_tsum {ι : Type*} {d : ℕ} {F : ι → Gram X X'}
    (hF : ∀ i, GramGrade d (F i)) : GramGrade d (gramSum F) := by
  intro m hm
  have h : ∃ i, MvPowerSeries.coeff m (F i) ≠ 0 := by
    by_contra! h
    exact hm (by simp [coeff_gramSum, h])
  obtain ⟨i, hi⟩ := h
  exact hF i m hi

theorem legDegree_single (a b : Leg X X') :
    legDegree (Finsupp.single (s(a,b) : Sym2 (Leg X X')) 1) =
      legCount a + legCount b := by
  unfold legDegree
  rw [Finsupp.sum_single_index (by simp)]
  cases a <;> cases b <;> rfl

theorem gramGrade_letter (a b : Leg X X') :
    GramGrade (legCount a + legCount b) (letter a b) := by
  have hx (a b : Leg X X') (h : Allowed s(a,b)) :
      GramGrade (legCount a + legCount b) (MvPowerSeries.X s(a,b)) := by
    intro m hm
    rw [MvPowerSeries.coeff_X] at hm
    split_ifs at hm with hh
    · subst m
      simp [legDegree_single, h]
    · contradiction
  cases a <;> cases b <;>
    simp only [letter, letterPoly, MvPolynomial.coe_zero, MvPolynomial.coe_one,
      MvPolynomial.coe_X] <;>
    first
      | exact gramGrade_zero _
      | exact gramGrade_one
      | apply hx
        simp [Allowed]

/-- The external formal power carries the degree parity of its coefficient,
up to a fixed shift. -/
def SeriesGrade (d : ℕ) (F : Formal X X') : Prop :=
  ∀ j, GramGrade (j + d) (PowerSeries.coeff j F)

theorem seriesGrade_congr {d e : ℕ} {F : Formal X X'} (h : SeriesGrade d F)
    (he : d % 2 = e % 2) : SeriesGrade e F :=
  fun j => gramGrade_congr (h j) (by omega)

theorem seriesGrade_zero (d : ℕ) : SeriesGrade d (0 : Formal X X') := by
  intro j
  simpa only [map_zero] using gramGrade_zero (X := X) (X' := X') (j + d)

theorem seriesGrade_C {d : ℕ} {F : Gram X X'} (h : GramGrade d F) :
    SeriesGrade d (PowerSeries.C F) := by
  intro j
  rw [PowerSeries.coeff_C]
  split_ifs with hj
  · subst j
    simpa using h
  · exact gramGrade_zero _

theorem seriesGrade_one : SeriesGrade 0 (1 : Formal X X') := by
  simpa using seriesGrade_C (gramGrade_one (X := X) (X' := X'))

theorem seriesGrade_g : SeriesGrade 1 (formalG : Formal X X') := by
  intro j
  rw [formalG, PowerSeries.coeff_X]
  split_ifs with hj
  · subst j
    exact gramGrade_congr gramGrade_one (by decide)
  · exact gramGrade_zero _

theorem seriesGrade_add {d : ℕ} {F H : Formal X X'} (hF : SeriesGrade d F)
    (hH : SeriesGrade d H) : SeriesGrade d (F + H) := by
  intro j
  rw [map_add]
  exact gramGrade_add (hF j) (hH j)

theorem seriesGrade_neg {d : ℕ} {F : Formal X X'} (hF : SeriesGrade d F) :
    SeriesGrade d (-F) := by
  intro j
  rw [map_neg]
  exact gramGrade_neg (hF j)

theorem seriesGrade_sub {d : ℕ} {F H : Formal X X'} (hF : SeriesGrade d F)
    (hH : SeriesGrade d H) : SeriesGrade d (F - H) := by
  rw [sub_eq_add_neg]
  exact seriesGrade_add hF (seriesGrade_neg hH)

theorem seriesGrade_smul {d : ℕ} {F : Formal X X'} (hF : SeriesGrade d F) (z : ℝ) :
    SeriesGrade d (z • F) := by
  intro j
  rw [PowerSeries.coeff_smul]
  exact gramGrade_smul (hF j) z

theorem seriesGrade_mul {d e : ℕ} {F H : Formal X X'} (hF : SeriesGrade d F)
    (hH : SeriesGrade e H) : SeriesGrade (d + e) (F * H) := by
  intro j
  rw [PowerSeries.coeff_mul]
  apply gramGrade_sum
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  exact gramGrade_congr (gramGrade_mul (hF p.1) (hH p.2)) (by omega)

theorem seriesGrade_mul_zero {F H : Formal X X'} (hF : SeriesGrade 0 F)
    (hH : SeriesGrade 0 H) : SeriesGrade 0 (F * H) :=
  seriesGrade_mul hF hH

theorem seriesGrade_pow {F : Formal X X'} {d : ℕ} (hF : SeriesGrade d F) (k : ℕ) :
    SeriesGrade (k * d) (F ^ k) := by
  induction k with
  | zero => simpa using (seriesGrade_one (X := X) (X' := X'))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact seriesGrade_mul ih hF

theorem seriesGrade_sum {ι : Type*} {d : ℕ} {F : ι → Formal X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, SeriesGrade d (F i)) : SeriesGrade d (∑ i ∈ S, F i) := by
  intro j
  rw [map_sum]
  exact gramGrade_sum S (fun i hi => hF i hi j)

theorem seriesGrade_tsum {ι : Type*} {d : ℕ} {F : ι → Formal X X'}
    (hF : ∀ i, SeriesGrade d (F i)) : SeriesGrade d (formalSum F) := by
  intro j
  rw [coeff_formalSum]
  exact gramGrade_tsum fun i => hF i j

theorem seriesGrade_prod {ι : Type*} {F : ι → Formal X X'} (S : Finset ι)
    (hF : ∀ i ∈ S, SeriesGrade 0 (F i)) : SeriesGrade 0 (∏ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using (seriesGrade_one (X := X) (X' := X'))
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    exact seriesGrade_mul_zero (hF i (by simp)) (ih fun j hj => hF j (by simp [hj]))

/-- A vector's basis leg contributes to the parity of its scalar coefficient. -/
def VectorGrade (d : ℕ) (U : FormalVec X X') : Prop :=
  ∀ a, SeriesGrade (d + legCount a) (U a)

theorem vectorGrade_add {d : ℕ} {U V : FormalVec X X'} (hU : VectorGrade d U)
    (hV : VectorGrade d V) : VectorGrade d (U + V) :=
  fun a => seriesGrade_add (hU a) (hV a)

theorem vectorGrade_sub {d : ℕ} {U V : FormalVec X X'} (hU : VectorGrade d U)
    (hV : VectorGrade d V) : VectorGrade d (U - V) :=
  fun a => seriesGrade_sub (hU a) (hV a)

theorem vectorGrade_neg {d : ℕ} {U : FormalVec X X'} (hU : VectorGrade d U) :
    VectorGrade d (-U) := fun a => seriesGrade_neg (hU a)

theorem vectorGrade_smul {d e : ℕ} {F : Formal X X'} {U : FormalVec X X'}
    (hF : SeriesGrade d F) (hU : VectorGrade e U) : VectorGrade (d + e) (F • U) := by
  intro a
  exact seriesGrade_congr (seriesGrade_mul hF (hU a)) (by omega)

theorem vectorGrade_leg {a : Leg X X'} :
    VectorGrade (legCount a) (legVec a) := by
  intro b
  by_cases h : b = a
  · subst b
    simp only [legVec, Pi.single_eq_same]
    exact seriesGrade_congr seriesGrade_one (by omega)
  · simp only [legVec, Pi.single_eq_of_ne h]
    exact seriesGrade_zero _

theorem vectorGrade_kernel {ι κ : Type*} {d : ℕ} (K : ι → κ → ℝ)
    {U : κ → FormalVec X X'} (hU : ∀ k, VectorGrade d (U k)) (i : ι) :
    VectorGrade d (kerVec K U i) :=
  fun a => seriesGrade_tsum fun k => seriesGrade_smul (hU k a) (K i k)

theorem seriesGrade_dot {d e : ℕ} {U V : FormalVec X X'} (hU : VectorGrade d U)
    (hV : VectorGrade e V) : SeriesGrade (d + e) (formalDot U V) := by
  unfold formalDot
  apply seriesGrade_tsum
  intro p
  exact seriesGrade_congr (seriesGrade_mul (seriesGrade_mul (hU p.1) (hV p.2))
    (seriesGrade_C (gramGrade_letter p.1 p.2))) (by omega)

theorem vectorGrade_tang {d : ℕ} {T U : FormalVec X X'} (hT : VectorGrade 0 T)
    (hU : VectorGrade d U) : VectorGrade d (formalTang T U) := by
  have h := vectorGrade_smul (seriesGrade_dot hT hU) hT
  exact vectorGrade_sub hU (by simpa using h)

end SigmaModel.FormalOrders
