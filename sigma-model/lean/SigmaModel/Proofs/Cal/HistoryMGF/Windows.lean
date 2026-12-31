module

public import SigmaModel.Proofs.Hist.Restriction.Weighted

/-! # Window incidences for CalHistoryMGF (P2:L4756, P2:L4762–4766) -/

public section

open MeasureTheory

namespace SigmaModel.CalHistoryMGF

open Hist Compact

variable {X Y J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] {R n m : ℕ} [NeZero R]
  {d : StepData X Y (Site R R) J n} {E : Set d.Word} {v : State X Y n}

section
open Classical

/-- Number of windows that meet a given history footprint. -/
noncomputable def windowCount {ι S : Type*} [Fintype ι] [DecidableEq S]
    (A : ι → Finset S) (D : Finset S) : ℕ :=
  (Finset.univ.filter fun a => (D ∩ A a).Nonempty).card

private theorem count_le_incidence {ι S : Type*} [Fintype ι] [DecidableEq S]
    (A : ι → Finset S) (D : Finset S) :
    windowCount A D ≤ ∑ a, ∑ x ∈ D, if x ∈ A a then 1 else 0 := by
  rw [show windowCount A D = ∑ a, if (D ∩ A a).Nonempty then 1 else 0 by
    simp [windowCount]]
  refine Finset.sum_le_sum fun a _ => ?_
  split_ifs with ha
  · obtain ⟨x, hx'⟩ := ha
    obtain ⟨hx, hAx⟩ := Finset.mem_inter.mp hx'
    simpa [hAx] using
      (Finset.single_le_sum (f := fun y => if y ∈ A a then 1 else (0 : ℕ))
        (fun _ _ => Nat.zero_le _) hx)
  · exact Nat.zero_le _

theorem windowCount_le_mul {ι S : Type*} [Fintype ι] [DecidableEq S]
    {A : ι → Finset S} {D : Finset S} {mult : ℕ}
    (hmult : ∀ x, (Finset.univ.filter fun a => x ∈ A a).card ≤ mult) :
    windowCount A D ≤ mult * D.card := by
  refine (count_le_incidence A D).trans ?_
  rw [Finset.sum_comm, Nat.mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ => by simpa using hmult x

theorem windowCount_le_sum {ι S : Type*} [Fintype ι] [DecidableEq S]
    (A : ι → Finset S) (D : Finset S) :
    (windowCount A D : ℝ) ≤ ∑ a, ∑ x ∈ A a, if x ∈ D then 1 else 0 := by
  have h (a : ι) : (∑ x ∈ D, if x ∈ A a then 1 else (0 : ℕ)) =
      ∑ x ∈ A a, if x ∈ D then 1 else 0 := by
    simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter]
    rw [Finset.inter_comm D (A a)]
  exact_mod_cast ((count_le_incidence A D).trans_eq (Finset.sum_congr rfl fun a _ => h a))

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem windowSum_abs_le (f : Fin m → d.Collection → ℝ)
    (hf : ∀ a γ, |f a γ| ≤ 1) (γ : d.Collection) :
    |∑ a, f a γ| ≤ m := by
  calc |∑ a, f a γ| ≤ ∑ a, |f a γ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin m, (1 : ℝ) := Finset.sum_le_sum fun a _ => hf a γ
    _ = m := by simp

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype J] [LinearOrder J] [NeZero R] in
theorem measurable_windowSum {A : Fin m → Finset (Site R R)}
    {f : Fin m → d.Collection → ℝ}
    (hf : ∀ a, localTest d (A a) (fun γ => (f a γ : ℂ))) :
    Measurable (fun γ => ∑ a, f a γ) :=
  Finset.measurable_sum _ fun a _ => Complex.measurable_re.comp (hf a).1

omit [DecidableEq X] [DecidableEq Y] [NeZero R] in
theorem windowSum_insert_le {A : Fin m → Finset (Site R R)} {f : Fin m → d.Collection → ℝ}
    (hf : ∀ a, localTest d (A a) (fun γ => (f a γ : ℂ)))
    (hbound : ∀ a γ, |f a γ| ≤ 1) {γ : d.Collection} {g : d.Word}
    (hg : d.admits E v γ g) :
    |(∑ a, f a (Collection.insert γ g)) - ∑ a, f a γ| ≤ 2 * windowCount A g.sites := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ha (a : Fin m) : |f a (Collection.insert γ g) - f a γ| ≤
      if (g.sites ∩ A a).Nonempty then 2 else 0 := by
    simpa [StepData.delta, hg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
      HistoryRestriction.norm_delta_localTest_le (hf a)
        (fun η => by simpa [Real.norm_eq_abs] using hbound a η) E v γ g
  refine (Finset.sum_le_sum fun a _ => ha a).trans_eq ?_
  simp [windowCount, Finset.sum_ite, mul_comm]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Fintype J] [LinearOrder J] in
theorem coverWeight_zero (g : d.Word) :
    coverWeight d Finset.univ 0 g = g.sites.card := by
  simp [coverWeight]

end
end SigmaModel.CalHistoryMGF
