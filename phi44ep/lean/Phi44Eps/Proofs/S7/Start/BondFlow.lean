module

public import Phi44Eps.Proofs.S7.Start.Norms
public import Phi44Eps.Proofs.S7.Start.FreeSpins
public import Phi44Eps.Defs.S5.Moments
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S7.FiniteFlow.Proof
import Phi44Eps.Proofs.S7.Flow.Signs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# The bonds are switched on

Paper `paper/phi44eps.tex`, lines 1956–1958: "In a finite box `Λ` we now consider the bonds `tJ`, `0 ≤ t ≤ 1` … the derivative in `t` is given by (e.flow.insertion) with `J` in place of `Q`."

`bondLaw g J m t` is the ferromagnet on a finite set `X` with the matrix `tJ - m`, `J ≥ 0` symmetric. The sum over the sets `B` with an odd number of elements is split into the sets with one element and their complements, which
give the operator `edgeOp` with the matrix `GJ`, and the sets with `3 ≤ |B| ≤ 2n-3`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal

namespace Phi44Eps.Proofs.FixedLength

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The matrix `tJ - m`. -/
def bondMatrix (J : X → X → ℝ) (m t : ℝ) : Matrix X X ℝ := fun x y => t * J x y + siteMatrix X (-m) x y

/-- The law with the bonds `tJ`. -/
noncomputable def bondLaw (g : ℝ) (J : X → X → ℝ) (m t : ℝ) : Measure (X → ℝ) := ferroLaw (ENNReal.ofReal g) 0 (bondMatrix J m t) 0

/-- `(GJ)(x,b) = ∑_a E[φ(x)φ(a)] J(a,b)`. -/
noncomputable def leg (μ : Measure (X → ℝ)) (J : X → X → ℝ) (x b : X) : ℝ := ∑ a, pairMoment μ x a * J a b

/-- `½ ∑_{a,b} J(a,b) V₂(x,y,a,b)`. -/
noncomputable def loopKernel (μ : Measure (X → ℝ)) (J : X → X → ℝ) (x y : X) : ℝ :=
  1 / 2 * contactSum J (fun z : Option (Option (Fin 2)) → X => signedCumulant μ z) ![x, y]

/-- The sum over the sets `B` with `3 ≤ |B| ≤ 2n-3`. -/
noncomputable def middleSum {ι : Type} [Fintype ι] [DecidableEq ι] (μ : Measure (X → ℝ)) (J : X → X → ℝ) (x : ι → X) : ℝ :=
  1 / 2 * ∑ B : Finset ι with Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι, joinSum J B Bᶜ (fun z => signedCumulant μ z) (fun z => signedCumulant μ z) x

variable {g : ℝ} {J : X → X → ℝ} {m : ℝ}

omit [Fintype X] in
theorem ferromagnetic_bond (hJ0 : ∀ x y, 0 ≤ J x y) (hJs : ∀ x y, J x y = J y x) {t : ℝ} (ht : 0 ≤ t) : IsFerromagnetic (bondMatrix J m t) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun x y hxy => ?_⟩
  · simp only [bondMatrix, siteMatrix, hJs x y, eq_comm]
  · simp only [bondMatrix, siteMatrix, hxy, ite_false, add_zero]
    exact mul_nonneg ht (hJ0 x y)

theorem ferroParam_ofReal (hg : 0 < g) : IsFerroParam (ENNReal.ofReal g) 0 := ⟨ENNReal.ofReal_pos.2 hg, fun h => absurd h ENNReal.ofReal_ne_top⟩

theorem bond_nonneg (hg : 0 < g) (hJ0 : ∀ x y, 0 ≤ J x y) (hJs : ∀ x y, J x y = J y x) {t : ℝ} (ht : 0 ≤ t) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → X)
    (h2 : Even (Fintype.card ι)) (h0 : 0 < Fintype.card ι) : 0 ≤ signedCumulant (bondLaw g J m t) x :=
  ((cumulantSigns X (ENNReal.ofReal g) ι x h2 h0).1 0 _ (ferroParam_ofReal hg) (ferromagnetic_bond hJ0 hJs ht)).2

theorem bondLaw_zero : bondLaw g J m 0 = ferroLaw (ENNReal.ofReal g) 0 (siteMatrix X (-m)) 0 := by
  have h : bondMatrix J m 0 = siteMatrix X (-m) := by funext x y; simp [bondMatrix]
  rw [bondLaw, h]

theorem cumulant_pair (hg : 0 < g) (t : ℝ) (x y : X) : signedCumulant (bondLaw g J m t) ![x, y] = pairMoment (bondLaw g J m t) x y := by
  have h (z : X) : ∫ φ, φ z ∂bondLaw g J m t = 0 := by
    have h1 := FiniteFlow.integral_prod_eq_zero_of_odd (ENNReal.ofReal_pos.2 hg) 0 (bondMatrix J m t) (fun _ : Unit => z) {()} (by simp)
    simp only [prod_singleton] at h1
    exact h1
  rw [signedCumulant, jointCumulant_fin_two]
  simp [h, pairMoment]

/-- The cumulant of the spins at `x_i` and `a`. -/
theorem cumulant_single (hg : 0 < g) (t : ℝ) {ι : Type} [DecidableEq ι] {B : Finset ι} {i : ι} (hB : B = {i}) (x : ι → X) (a : X) :
    signedCumulant (bondLaw g J m t) (attachSite (fun k : B => x k) a) = pairMoment (bondLaw g J m t) (x i) a := by
  subst hB
  rw [← cumulant_pair hg]
  let f : Fin 2 → Option ({i} : Finset ι) := ![some ⟨i, mem_singleton_self i⟩, none]
  have hf : Function.Bijective f := by
    constructor
    · intro k l h
      fin_cases k <;> fin_cases l <;> simp_all [f]
    · rintro (_ | ⟨k, hk⟩)
      · exact ⟨1, rfl⟩
      · obtain rfl := mem_singleton.1 hk
        exact ⟨0, rfl⟩
  rw [← FlowEquations.signedCumulant_comp_equiv _ (Equiv.ofBijective f hf)]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [Fintype X] [DecidableEq X] in
/-- The cumulant of the other spins and one at `b` is the cumulant with `x_i` moved to `b`. -/
theorem cumulant_update (μ : Measure (X → ℝ)) {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → X) (b : X) :
    signedCumulant μ (attachSite (fun k : (({i} : Finset ι)ᶜ : Finset ι) => x k) b) = signedCumulant μ (Function.update x i b) := by
  let f : Option (({i} : Finset ι)ᶜ : Finset ι) → ι := fun o => o.elim i fun k => k
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | ⟨k, hk⟩) (_ | ⟨l, hl⟩) h
      · rfl
      · have h1 : l ≠ i := by simpa using hl
        exact absurd h.symm h1
      · have h1 : k ≠ i := by simpa using hk
        exact absurd h h1
      · exact congrArg some (Subtype.ext h)
    · intro k
      by_cases hk : k = i
      · exact ⟨none, hk.symm⟩
      · exact ⟨some ⟨k, by simpa using hk⟩, rfl⟩
  rw [← FlowEquations.signedCumulant_comp_equiv μ (Equiv.ofBijective f hf)]
  congr 1
  funext o
  rcases o with _ | ⟨k, hk⟩
  · simp [f, attachSite]
  · have hk' : k ≠ i := by simpa using hk
    simp [f, attachSite, hk']

omit [DecidableEq X] in
theorem joinSum_swap (hJs : ∀ x y, J x y = J y x) {ι : Type} [DecidableEq ι] {B C : Finset ι} (F : (Option B → X) → ℝ) (F' : (Option C → X) → ℝ) (x : ι → X) :
    joinSum J B C F F' x = joinSum J C B F' F x := by
  simp only [joinSum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hJs b a]; ring

omit [DecidableEq X] in
private theorem insertionDeriv_eq (μ : Measure (X → ℝ)) {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    insertionDeriv J μ x = 1 / 2 * ∑ B : Finset ι with Odd #B, joinSum J B Bᶜ (fun z => signedCumulant μ z) (fun z => signedCumulant μ z) x -
      1 / 2 * contactSum J (fun z => signedCumulant μ z) x := by
  simp only [insertionDeriv, insertionPairs, tsum_fintype, joinSum, contactSum, mul_sub, sum_sub_distrib, Fintype.sum_prod_type]
  congr 2
  rw [sum_comm' (t' := univ) (s' := fun _ => univ.filter fun B : Finset ι => Odd #B) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm' (t' := univ) (s' := fun _ => univ.filter fun B : Finset ι => Odd #B) (by simp)]
  exact sum_congr rfl fun b _ => mul_sum _ _ _

private theorem odd_sets {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n) (hι : Fintype.card ι = 2 * n) (f : Finset ι → ℝ) (hf : ∀ B, f Bᶜ = f B) :
    ∑ B : Finset ι with Odd #B, f B = 2 * ∑ i, f {i} + ∑ B : Finset ι with Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι, f B := by
  have hc (B : Finset ι) := card_add_card_compl B
  have e : (univ.filter fun B : Finset ι => Odd #B) = (univ.image fun i : ι => ({i} : Finset ι)) ∪ ((univ.image fun i : ι => ({i} : Finset ι)ᶜ) ∪
      univ.filter fun B : Finset ι => Odd #B ∧ 3 ≤ #B ∧ #B + 3 ≤ Fintype.card ι) := by
    ext B
    have h1 := hc B
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hB
      by_cases h2 : #B = 1
      · obtain ⟨i, hi⟩ := card_eq_one.1 h2
        exact .inl ⟨i, hi.symm⟩
      by_cases h3 : #Bᶜ = 1
      · obtain ⟨i, hi⟩ := card_eq_one.1 h3
        exact .inr (.inl ⟨i, by rw [← hi, compl_compl]⟩)
      · obtain ⟨k, hk⟩ := hB
        exact .inr (.inr ⟨⟨k, hk⟩, by omega, by omega⟩)
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | h)
      · simp
      · have h2 := hc ({i} : Finset ι)
        rw [card_singleton] at h2
        exact ⟨n - 1, by omega⟩
      · exact h.1
  rw [e, sum_union, sum_union, sum_image, sum_image, two_mul, add_assoc]
  · simp only [hf]
  · exact fun i _ j _ h => singleton_injective (compl_injective h)
  · exact fun i _ j _ h => singleton_injective h
  · rw [disjoint_left]
    intro B h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    have h3 := hc ({i} : Finset ι)
    rw [card_singleton] at h3
    have h4 := (mem_filter.1 h2).2
    omega
  · rw [disjoint_left]
    intro B h1 h2
    obtain ⟨i, -, rfl⟩ := mem_image.1 h1
    rcases mem_union.1 h2 with h2 | h2
    · obtain ⟨j, -, hj⟩ := mem_image.1 h2
      have h3 := hc ({j} : Finset ι)
      rw [hj, card_singleton, card_singleton] at h3
      omega
    · have h4 := (mem_filter.1 h2).2
      rw [card_singleton] at h4
      omega

omit [Fintype X] in
private theorem hasDerivAt_bondMatrix (t : ℝ) (x y : X) : HasDerivAt (fun s => bondMatrix J m s x y) (J x y) t := by
  have h := ((hasDerivAt_id t).mul_const (J x y)).add_const (siteMatrix X (-m) x y)
  rw [one_mul] at h
  exact h

/-- The equation for the cumulants of order at least four. -/
theorem hasDerivAt_cumulant (hg : 0 < g) (hJs : ∀ x y, J x y = J y x) {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (hn : 2 ≤ n)
    (hι : Fintype.card ι = 2 * n) (x : ι → X) (t : ℝ) :
    HasDerivAt (fun s => signedCumulant (bondLaw g J m s) x)
      (edgeOp (leg (bondLaw g J m t) J) (fun z => signedCumulant (bondLaw g J m t) z) x + middleSum (bondLaw g J m t) J x -
        1 / 2 * contactSum J (fun z => signedCumulant (bondLaw g J m t) z) x) t := by
  have h := (finiteInsertionFlow X (ENNReal.ofReal g) 0 (ferroParam_ofReal hg) (bondMatrix J m) J t (fun x y => hasDerivAt_bondMatrix t x y) ι x
    (by simp [hι]) (by omega)).2
  refine h.congr_deriv ?_
  change insertionDeriv J (bondLaw g J m t) x = _
  set μ := bondLaw g J m t with hμ
  let f (B C : Finset ι) : ℝ := joinSum J B C (fun z => signedCumulant μ z) (fun z => signedCumulant μ z) x
  have h1 (B : Finset ι) : f Bᶜ Bᶜᶜ = f B Bᶜ := by
    rw [compl_compl]
    exact joinSum_swap hJs _ _ x
  have h2 (i : ι) : f {i} {i}ᶜ = ∑ b, leg μ J (x i) b * signedCumulant μ (Function.update x i b) := by
    simp only [f, joinSum, leg, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [hμ, cumulant_single hg t rfl, cumulant_update]
    ring
  have h3 := odd_sets hn hι (fun B => f B Bᶜ) h1
  rw [insertionDeriv_eq, middleSum, edgeOp]
  simp only [h2] at h3
  rw [h3]
  ring

/-- The equation for the two-point function. -/
theorem hasDerivAt_pair (hg : 0 < g) (hJs : ∀ x y, J x y = J y x) (x y : X) (t : ℝ) :
    HasDerivAt (fun s => pairMoment (bondLaw g J m s) x y)
      (∑ b, leg (bondLaw g J m t) J x b * pairMoment (bondLaw g J m t) b y - loopKernel (bondLaw g J m t) J x y) t := by
  have h := (finiteInsertionFlow X (ENNReal.ofReal g) 0 (ferroParam_ofReal hg) (bondMatrix J m) J t (fun x y => hasDerivAt_bondMatrix t x y) (Fin 2) ![x, y]
    (by simp) (by simp)).2
  have h' : HasDerivAt (fun s => pairMoment (bondLaw g J m s) x y) (insertionDeriv J (bondLaw g J m t) ![x, y]) t := by
    simp only [← cumulant_pair hg]
    exact h
  refine h'.congr_deriv ?_
  rw [insertionDeriv_eq, loopKernel]
  congr 1
  have e : (univ.filter fun B : Finset (Fin 2) => Odd #B) = {{0}, {1}} := by decide
  rw [e, sum_pair (by decide)]
  have h0 (C : Finset (Fin 2)) (hC : C = {1}) : joinSum J {0} C (fun z => signedCumulant (bondLaw g J m t) z) (fun z => signedCumulant (bondLaw g J m t) z) ![x, y] =
      ∑ b, leg (bondLaw g J m t) J x b * pairMoment (bondLaw g J m t) b y := by
    simp only [joinSum, leg, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    rw [cumulant_single hg t rfl, cumulant_single hg t hC, pairMoment_comm _ b y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h1 (C : Finset (Fin 2)) (hC : C = {0}) : joinSum J {1} C (fun z => signedCumulant (bondLaw g J m t) z) (fun z => signedCumulant (bondLaw g J m t) z) ![x, y] =
      ∑ b, leg (bondLaw g J m t) J x b * pairMoment (bondLaw g J m t) b y := by
    subst hC
    rw [joinSum_swap hJs]
    exact h0 _ rfl
  rw [h0 _ (by decide), h1 _ (by decide)]
  ring

end Phi44Eps.Proofs.FixedLength
