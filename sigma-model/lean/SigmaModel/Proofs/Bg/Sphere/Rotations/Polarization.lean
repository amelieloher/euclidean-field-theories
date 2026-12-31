module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Polarization for RotWordSymmetric

The signed diagonal expansion used to convert the mixed norm at L1074–L1078
into the ordered estimates at L3002 and L3269.
-/

public section

namespace SigmaModel.Bg.RotationWords

open scoped BigOperators

def wordSign (b : Bool) : ℝ := if b then 1 else -1

theorem abs_wordSign (b : Bool) : |wordSign b| = 1 := by cases b <;> simp [wordSign]

private theorem wordSign_not (b : Bool) : wordSign (!b) = -wordSign b := by
  cases b <;> simp [wordSign]

private theorem wordSign_sq (b : Bool) : wordSign b * wordSign b = 1 := by
  cases b <;> simp [wordSign]

private def flipEntry {r : ℕ} (j : Fin r) : Equiv.Perm (Fin r → Bool) :=
  Function.Involutive.toPerm (f := fun b => Function.update b j (!b j)) (by
    intro b
    simp)

private theorem prod_flipEntry {r : ℕ} (j : Fin r) (b : Fin r → Bool) :
    (∏ i, wordSign (flipEntry j b i)) = -(∏ i, wordSign (b i)) := by
  have h : (fun i => wordSign (flipEntry j b i)) =
      Function.update (fun i => wordSign (b i)) j (-wordSign (b j)) := by
    funext i
    by_cases hi : i = j
    · subst i
      change wordSign (Function.update b j (!b j) j) = _
      simp only [Function.update_self, wordSign_not]
    · change wordSign (Function.update b j (!b j) i) = _
      simp only [Function.update_of_ne hi]
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun i => wordSign (b i)) (Finset.mem_univ j),
    Finset.sdiff_singleton_eq_erase, neg_mul]

private theorem sum_signs {r : ℕ} (f : Fin r → Fin r) :
    (∑ b : Fin r → Bool, (∏ i, wordSign (b i)) * (∏ i, wordSign (b (f i)))) =
      if Function.Bijective f then (Fintype.card (Fin r → Bool) : ℝ) else 0 := by
  classical
  split_ifs with h
  · have he (b : Fin r → Bool) :
        (∏ i, wordSign (b (f i))) = ∏ i, wordSign (b i) :=
      Fintype.prod_equiv (Equiv.ofBijective f h) _ _ (fun _ => rfl)
    simp only [he, ← Finset.prod_mul_distrib, wordSign_sq, Finset.prod_const_one,
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
  · have hn : ¬ Function.Surjective f :=
      fun hf => h ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, rfl⟩)
    obtain ⟨j, hj⟩ : ∃ j, ∀ i, f i ≠ j := by
      simpa only [Function.Surjective, not_forall, not_exists] using hn
    let g (b : Fin r → Bool) := (∏ i, wordSign (b i)) * (∏ i, wordSign (b (f i)))
    have hg (b : Fin r → Bool) : g (flipEntry j b) = -g b := by
      have he (i : Fin r) : flipEntry j b (f i) = b (f i) :=
        Function.update_of_ne (hj i) _ _
      simp only [g, prod_flipEntry, he, neg_mul]
    have hs : (∑ b, g b) = -(∑ b, g b) := by
      rw [← Finset.sum_neg_distrib]
      exact Fintype.sum_equiv (flipEntry j).symm _ _ fun b => by
        rw [← hg _, Equiv.apply_symm_apply]
    change (∑ b, g b) = 0
    linarith

theorem signed_diagonal_sum {M E : Type*} [AddCommMonoid M] [Module ℝ M]
    [AddCommMonoid E] [Module ℝ E] {r : ℕ}
    (T : MultilinearMap ℝ (fun _ : Fin r => M) E) (u : Fin r → M) :
    (∑ b : Fin r → Bool, (∏ i, wordSign (b i)) • T (fun _ => ∑ i, wordSign (b i) • u i)) =
      (Fintype.card (Fin r → Bool) : ℝ) • ∑ σ : Equiv.Perm (Fin r), T (u ∘ σ) := by
  classical
  calc
    _ = ∑ f : Fin r → Fin r, (∑ b : Fin r → Bool,
        (∏ i, wordSign (b i)) * (∏ i, wordSign (b (f i)))) • T (u ∘ f) := by
      simp_rw [MultilinearMap.map_sum, MultilinearMap.map_smul_univ, Function.comp_def,
        Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    _ = _ := by
      simp only [sum_signs]
      rw [Finset.smul_sum]
      simp only [ite_smul, zero_smul, ← Finset.sum_filter]
      apply Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      · simp
      · intro f hf g hg he
        exact DFunLike.ext'_iff.mp he
      · intro σ _
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩,
          Equiv.ext fun _ => rfl⟩
      · intro f hf
        rfl

end SigmaModel.Bg.RotationWords
