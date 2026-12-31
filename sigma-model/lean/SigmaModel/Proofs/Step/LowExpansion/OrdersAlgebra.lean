module

public import SigmaModel.Proofs.Step.LowExpansion.HighOrder

/-! Arithmetic of orders of vanishing through the sixth numerator coefficient (L2061). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- Smoothness and vanishing of the initial Taylor coefficients. -/
structure Vanishing (a : ℕ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffAt ℝ 7 f 0
  zero : ∀ k ≤ 7, k < a → iteratedDeriv k f 0 = 0

namespace Vanishing

theorem mono {f : ℝ → ℝ} {a b : ℕ} (h : Vanishing a f) (hab : b ≤ a) :
    Vanishing b f := ⟨h.smooth, fun k hk h' => h.zero k hk (h'.trans_le hab)⟩

theorem mul {f g : ℝ → ℝ} {a b : ℕ} (hf : Vanishing a f) (hg : Vanishing b g) :
    Vanishing (a+b) (fun t => f t * g t) :=
  ⟨hf.smooth.mul hg.smooth, deriv_mul_zero hf.smooth hg.smooth hf.zero hg.zero⟩

theorem sub {f g : ℝ → ℝ} {a : ℕ} (hf : Vanishing a f) (hg : Vanishing a g) :
    Vanishing a (fun t => f t - g t) := by
  refine ⟨hf.smooth.sub hg.smooth, fun k hk hz => ?_⟩
  rw [iteratedDeriv_fun_sub (hf.smooth.of_le (by exact_mod_cast hk))
    (hg.smooth.of_le (by exact_mod_cast hk)), hf.zero k hk hz, hg.zero k hk hz, sub_self]

theorem add {f g : ℝ → ℝ} {a : ℕ} (hf : Vanishing a f) (hg : Vanishing a g) :
    Vanishing a (fun t => f t + g t) := by
  refine ⟨hf.smooth.add hg.smooth, fun k hk hz => ?_⟩
  rw [iteratedDeriv_fun_add (hf.smooth.of_le (by exact_mod_cast hk))
    (hg.smooth.of_le (by exact_mod_cast hk)), hf.zero k hk hz, hg.zero k hk hz, add_zero]

theorem const_mul {f : ℝ → ℝ} {a : ℕ} (hf : Vanishing a f) (c : ℝ) :
    Vanishing a (fun t => c * f t) := by
  refine ⟨contDiffAt_const.mul hf.smooth, fun k hk hz => ?_⟩
  rw [iteratedDeriv_const_mul_field, hf.zero k hk hz, mul_zero]

theorem zero_fun (a : ℕ) : Vanishing a (fun _ => 0) :=
  ⟨contDiffAt_const, fun k _ _ => by cases k <;> simp⟩

theorem sum {ι : Type} {a : ℕ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Vanishing a (f i)) : Vanishing a (fun t => ∑ i ∈ S, f i t) :=
  ⟨ContDiffAt.sum fun i hi => (h i hi).smooth,
    deriv_sum_zero S f a (fun i hi => (h i hi).smooth) (fun i hi => (h i hi).zero)⟩

theorem tsum {ι : Type} {a : ℕ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Vanishing a (f i)) (h0 : ∀ i ∉ S, f i = 0) :
    Vanishing a (fun t => ∑' i, f i t) := by
  have he : (fun t => ∑' i, f i t) = fun t => ∑ i ∈ S, f i t := by
    funext t
    exact tsum_eq_sum fun i hi => by rw [h0 i hi]; rfl
  rw [he]
  exact sum S f h

theorem kernel {ι : Type} {a : ℕ} (c : ι → ℝ) (hc : {i | c i ≠ 0}.Finite)
    (f : ι → ℝ → ℝ) (h : ∀ i, Vanishing a (f i)) :
    Vanishing a (fun t => ∑' i, c i • f i t) := by
  apply tsum hc.toFinset (fun i t => c i * f i t) (fun i _ => (h i).const_mul (c i))
  intro i hi
  have hz : c i = 0 := by
    by_contra hn
    exact hi (Set.Finite.mem_toFinset hc |>.mpr hn)
  funext t
  simp [hz]

theorem prod {ι : Type} {a : ℕ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, Vanishing a (f i)) : Vanishing (S.card*a) (fun t => ∏ i ∈ S, f i t) := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
             exact ⟨contDiffAt_const, fun _ _ hz => (Nat.not_lt_zero _ hz).elim⟩
  | insert i S hi ih =>
    have H := (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_mul, one_mul, Nat.add_comm] using H

theorem parameter : Vanishing 1 id := by
  refine ⟨contDiffAt_id, fun k _ hk => ?_⟩
  have he : k = 0 := by omega
  subst k
  rfl

theorem power (a : ℕ) : Vanishing a (fun t => t ^ a) := by
  induction a with
  | zero => exact ⟨by simpa using (contDiffAt_const (c := (1:ℝ))),
      fun _ _ hz => (Nat.not_lt_zero _ hz).elim⟩
  | succ a ih =>
    simpa only [pow_succ, id_eq] using ih.mul parameter

end Vanishing

end SigmaModel.LowExpansionAux
