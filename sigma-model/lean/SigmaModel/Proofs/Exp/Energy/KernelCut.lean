module

public import SigmaModel.Defs.Exp.Place
public import SigmaModel.Proofs.Obs.TorusStep.Ingredients

/-!
# Truncation estimates for EnergyLowerAt (L1262–L1266)

The weighted sums of the discarded entries are small when their place distance
exceeds the cutoff. Folding retains the absolute bounds.
-/

public section

namespace SigmaModel.EnergyLowerAt

open ObsTorus

variable {I J : Type}

open Classical in
/-- A restriction by a predicate on the two indices. -/
@[expose] noncomputable def restrictKernel (P : I → J → Prop) (K : I → J → ℝ) :
    I → J → ℝ := fun i j => if P i j then K i j else 0

theorem kernel_bound_of_domination {d : I → J → ℝ} {a r c : ℝ}
    {K J₀ : I → J → ℝ} (h : KernelLe d a K r c)
    (hle : ∀ i j, ‖J₀ i j‖ ≤ ‖K i j‖) : KernelLe d a J₀ r c := by
  constructor
  · intro i
    have ht := h.1 i
    have hl (j : J) := mul_le_mul_of_nonneg_left (hle i j) (Real.exp_pos (a * d i j)).le
    have hs := ht.1.of_nonneg_of_le (fun _ => by positivity) hl
    exact ⟨hs, (hs.tsum_le_tsum hl ht.1).trans ht.2⟩
  · intro j
    have ht := h.2 j
    have hl (i : I) := mul_le_mul_of_nonneg_left (hle i j) (Real.exp_pos (a * d i j)).le
    have hs := ht.1.of_nonneg_of_le (fun _ => by positivity) hl
    exact ⟨hs, (hs.tsum_le_tsum hl ht.1).trans ht.2⟩

theorem restrict_bound {P : I → J → Prop} {d : I → J → ℝ} {a r c : ℝ}
    {K : I → J → ℝ} (h : KernelLe d a K r c) :
    KernelLe d a (restrictKernel P K) r c := by
  apply kernel_bound_of_domination h
  intro i j
  unfold restrictKernel
  split <;> simp

theorem discard_bound {P : I → J → Prop} {d : I → J → ℝ} {a r c R : ℝ}
    {K : I → J → ℝ} (h : KernelLe d a K r c) (ha : 0 ≤ a)
    (hP : ∀ i j, ¬ P i j → R ≤ d i j) :
    KernelLe (fun _ _ => 0) 0 (fun i j => K i j - restrictKernel P K i j)
      (Real.exp (-a * R) * r) (Real.exp (-a * R) * c) := by
  have hl (i : I) (j : J) : ‖K i j - restrictKernel P K i j‖ ≤
      Real.exp (-a * R) * (Real.exp (a * d i j) * ‖K i j‖) := by
    unfold restrictKernel
    split
    · simp
      positivity
    · rename_i hp
      rw [sub_zero, ← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (norm_nonneg _)
      exact Real.one_le_exp (by nlinarith only [mul_le_mul_of_nonneg_left (hP i j hp) ha])
  constructor
  · intro i
    simp only [zero_mul, Real.exp_zero, one_mul]
    have hb := (h.1 i).1.mul_left (Real.exp (-a * R))
    have hs := hb.of_nonneg_of_le (fun _ => norm_nonneg _) (hl i)
    refine ⟨hs, (hs.tsum_le_tsum (hl i) hb).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.1 i).2 (Real.exp_pos _).le
  · intro j
    simp only [zero_mul, Real.exp_zero, one_mul]
    have hb := (h.2 j).1.mul_left (Real.exp (-a * R))
    have hs := hb.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hl i j)
    refine ⟨hs, (hs.tsum_le_tsum (fun i => hl i j) hb).trans ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (h.2 j).2 (Real.exp_pos _).le

variable {Γ I' J' : Type} [AddGroup Γ]

theorem restrict_invariant (U : PeriodQuotient Γ I I') (V : PeriodQuotient Γ J J')
    {P : I → J → Prop} {K : I → J → ℝ} (hK : U.Invariant V K)
    (hP : ∀ γ i j, P (U.shift γ i) (V.shift γ j) ↔ P i j) :
    U.Invariant V (restrictKernel P K) := by
  intro γ i j
  unfold restrictKernel
  rw [hK γ i j]
  by_cases hp : P i j
  · rw [ite_eq_left hp, ite_eq_left ((hP γ i j).mpr hp)]
  · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hP γ i j).mp h))]

theorem folded_cut_bounds (U : PeriodQuotient Γ I I') (V : PeriodQuotient Γ J J')
    {P : I → J → Prop} {K : I → J → ℝ} {d : I → J → ℝ} {d' : I' → J' → ℝ}
    {a r c R : ℝ} (ha : 0 ≤ a) (hd : ∀ i j, 0 ≤ d i j)
    (hd' : ∀ i j, d' (U.proj i) (V.proj j) ≤ d i j)
    (hK : U.Invariant V K) (hP : ∀ γ i j, P (U.shift γ i) (V.shift γ j) ↔ P i j)
    (h : KernelLe d a K r c) (hR : ∀ i j, ¬ P i j → R ≤ d i j) :
    KernelLe d' a (U.fold V (restrictKernel P K)) r c ∧
    KernelLe (fun _ _ => 0) 0
      (fun i j => U.fold V K i j - U.fold V (restrictKernel P K) i j)
      (Real.exp (-a * R) * r) (Real.exp (-a * R) * c) := by
  have hb : KernelLe d a (restrictKernel P K) r c := restrict_bound h
  have hi := restrict_invariant U V hK hP
  refine ⟨U.fold_bound V ha hi hd' hb, ?_⟩
  rw [← U.fold_sub V (ObsFold.AbsBound.of_weighted ha hd h)
    (ObsFold.AbsBound.of_weighted ha hd hb)]
  apply U.fold_bound V (a := 0) (d := fun _ _ => 0) le_rfl
  · intro γ i j
    exact congrArg₂ (· - ·) (hK γ i j) (hi γ i j)
  · exact fun _ _ => le_rfl
  · exact discard_bound h ha hR

end SigmaModel.EnergyLowerAt
