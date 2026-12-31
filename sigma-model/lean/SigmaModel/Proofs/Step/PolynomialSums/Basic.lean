module

public import SigmaModel.Statements.Step.FormalSums

/-!
# Bounded coefficients for `FormalPolynomialSums` (L1917, L1943, L1962)
-/

public section

namespace SigmaModel.PolynomialSums

variable {X X' : Type}

abbrev Monomial (X X' : Type) := Sym2 (Leg X X') →₀ ℕ

@[expose] def Bounded {ι : Type*} (f : ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i| ≤ C

/-- Coefficients are bounded uniformly over the family index, one monomial at a time. -/
@[expose] def Uniform {ι : Type*} (F : ι → Formal X X') : Prop :=
  ∀ j (m : Monomial X X'), Bounded fun i => MvPowerSeries.coeff m (PowerSeries.coeff j (F i))

theorem bounded_const {ι : Type*} (c : ℝ) :
    Bounded (fun _ : ι => c) := ⟨|c|, abs_nonneg _, fun _ => le_rfl⟩

theorem bounded_reindex {ι κ : Type*} {f : ι → ℝ}
    (hf : Bounded f) (g : κ → ι) : Bounded (fun k => f (g k)) := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, fun k => hf (g k)⟩

theorem bounded_add {ι : Type*} {f g : ι → ℝ}
    (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i + g i) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨C + D, add_nonneg hC hD, fun i =>
    (abs_add_le _ _).trans (add_le_add (hf i) (hg i))⟩

theorem bounded_mul {ι : Type*} {f g : ι → ℝ}
    (hf : Bounded f) (hg : Bounded g) : Bounded (fun i => f i * g i) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  exact ⟨C * D, mul_nonneg hC hD, fun i => by
    rw [abs_mul]
    exact mul_le_mul (hf i) (hg i) (abs_nonneg _) hC⟩

theorem bounded_sum {ι κ : Type*} (S : Finset κ) (f : κ → ι → ℝ)
    (hf : ∀ k ∈ S, Bounded (f k)) : Bounded (fun i => ∑ k ∈ S, f k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using bounded_const (ι := ι) 0
  | @insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact bounded_add (hf k (Finset.mem_insert_self _ _))
      (ih fun t ht => hf t (Finset.mem_insert_of_mem ht))

theorem uniform_const {ι : Type*} (F : Formal X X') :
    Uniform (fun _ : ι => F) := fun _j _m => bounded_const _

theorem uniform_reindex {ι κ : Type*} {F : ι → Formal X X'}
    (h : Uniform F) (f : κ → ι) : Uniform (fun k => F (f k)) :=
  fun j m => bounded_reindex (h j m) f

theorem uniform_add {ι : Type*} {F H : ι → Formal X X'}
    (hF : Uniform F) (hH : Uniform H) : Uniform (fun i => F i + H i) := by
  intro j m
  simpa only [map_add] using bounded_add (hF j m) (hH j m)

theorem uniform_smul {ι : Type*} {F : ι → Formal X X'} {t : ι → ℝ}
    (hF : Uniform F) (ht : Bounded t) : Uniform (fun i => t i • F i) := by
  intro j m
  simpa only [PowerSeries.coeff_smul, MvPowerSeries.coeff_smul, smul_eq_mul] using
    bounded_mul ht (hF j m)

theorem uniform_neg {ι : Type*} {F : ι → Formal X X'}
    (hF : Uniform F) : Uniform (fun i => -F i) := by
  simpa only [neg_one_smul] using uniform_smul hF (bounded_const (-1))

theorem uniform_sub {ι : Type*} {F H : ι → Formal X X'}
    (hF : Uniform F) (hH : Uniform H) : Uniform (fun i => F i - H i) := by
  simpa only [sub_eq_add_neg] using uniform_add hF (uniform_neg hH)

theorem uniform_mul {ι : Type*} {F H : ι → Formal X X'}
    (hF : Uniform F) (hH : Uniform H) : Uniform (fun i => F i * H i) := by
  classical
  intro j m
  simp only [PowerSeries.coeff_mul, map_sum, MvPowerSeries.coeff_mul]
  apply bounded_sum
  intro p _
  apply bounded_sum
  intro q _
  exact bounded_mul (hF p.1 q.1) (hH p.2 q.2)

theorem uniform_sum {ι κ : Type*} (S : Finset κ) (F : κ → ι → Formal X X')
    (hF : ∀ k ∈ S, Uniform (F k)) : Uniform (fun i => ∑ k ∈ S, F k i) := by
  intro j m
  simp only [map_sum]
  exact bounded_sum S _ (fun k hk => hF k hk j m)

theorem uniform_prod {ι κ : Type*} (S : Finset κ) (F : κ → ι → Formal X X')
    (hF : ∀ k ∈ S, Uniform (F k)) : Uniform (fun i => ∏ k ∈ S, F k i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using uniform_const (ι := ι) (1 : Formal X X')
  | @insert k S hk ih =>
    simp only [Finset.prod_insert hk]
    exact uniform_mul (hF k (Finset.mem_insert_self _ _))
      (ih fun t ht => hF t (Finset.mem_insert_of_mem ht))


end SigmaModel.PolynomialSums
