module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

/-!
# x.filters: positivity and bounds of the finite sections of a kernel

`SecPSD k`: `Σ_{i,i' ∈ s} v_i k(i,i') v_{i'} ≥ 0` for every finite `s`; `SecBd k L`:
`Σ_{i∈s} (Σ_{i'∈s} k(i,i') v_{i'})² ≤ L² Σ_{i∈s} v_i²`. Both pass to `K ⊗ 1` (`kJ`), to the composition with a
bijection of the index, and to sums (with `2L`); so from `K_m` to `𝒦 = K_m ⊗ 1 + 1 ⊗ K_m` (13:174).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.Filters

variable {I : Type}

/-- The finite sections of `k` are `≥ 0`. -/
def SecPSD (k : I → I → ℝ) : Prop :=
  ∀ (s : Finset I) (v : I → ℝ), 0 ≤ ∑ i ∈ s, ∑ i' ∈ s, v i * k i i' * v i'

/-- The finite sections of `k` are bounded by `L` on `ℓ²`. -/
def SecBd (k : I → I → ℝ) (L : ℝ) : Prop :=
  ∀ (s : Finset I) (v : I → ℝ), ∑ i ∈ s, (∑ i' ∈ s, k i i' * v i') ^ 2 ≤ L ^ 2 * ∑ i ∈ s, v i ^ 2

theorem SecPSD.add {k k' : I → I → ℝ} (h : SecPSD k) (h' : SecPSD k') : SecPSD (k + k') := fun s v => by
  have := add_nonneg (h s v) (h' s v)
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  exact this

theorem SecBd.add {k k' : I → I → ℝ} {L : ℝ} (h : SecBd k L) (h' : SecBd k' L) : SecBd (k + k') (2 * L) :=
  fun s v => by
    have h1 := h s v
    have h2 := h' s v
    have : ∀ i ∈ s, (∑ i' ∈ s, (k + k') i i' * v i') ^ 2 ≤
        2 * (∑ i' ∈ s, k i i' * v i') ^ 2 + 2 * (∑ i' ∈ s, k' i i' * v i') ^ 2 := fun i _ => by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      nlinarith [sq_nonneg ((∑ i' ∈ s, k i i' * v i') - ∑ i' ∈ s, k' i i' * v i')]
    calc _ ≤ ∑ i ∈ s, (2 * (∑ i' ∈ s, k i i' * v i') ^ 2 + 2 * (∑ i' ∈ s, k' i i' * v i') ^ 2) :=
          Finset.sum_le_sum this
      _ = 2 * ∑ i ∈ s, (∑ i' ∈ s, k i i' * v i') ^ 2 + 2 * ∑ i ∈ s, (∑ i' ∈ s, k' i i' * v i') ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by nlinarith

variable {I' : Type}

/-- Composition with a bijection of the index. -/
theorem SecPSD.comp {k : I' → I' → ℝ} (h : SecPSD k) (e : I ≃ I') :
    SecPSD (fun i i' => k (e i) (e i')) := fun s v => by
  have := h (s.map e.toEmbedding) (fun a => v (e.symm a))
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
  exact this

theorem SecBd.comp {k : I' → I' → ℝ} {L : ℝ} (h : SecBd k L) (e : I ≃ I') :
    SecBd (fun i i' => k (e i) (e i')) L := fun s v => by
  have := h (s.map e.toEmbedding) (fun a => v (e.symm a))
  simp only [Finset.sum_map, Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at this
  exact this

/-! ## `K ⊗ 1` -/

variable {E J : Type} [DecidableEq J]

/-- `(K ⊗ 1)((e,a),(f,b)) = δ_{ab} K(e,f)`. -/
def kJ (k : E → E → ℝ) : E × J → E × J → ℝ := fun x x' => if x.2 = x'.2 then k x.1 x'.1 else 0

/-- Extension by zero outside `s`, and the product finset containing `s`. -/
private theorem sum_prod_ext [DecidableEq E] (s : Finset (E × J)) (F : E × J → ℝ) (hF : ∀ x, x ∉ s → F x = 0) :
    ∑ x ∈ s, F x = ∑ a ∈ s.image Prod.snd, ∑ e ∈ s.image Prod.fst, F (e, a) := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => hF x hx
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩

theorem SecPSD.tensor {k : E → E → ℝ} (h : SecPSD k) : SecPSD (kJ (J := J) k) := fun s v => by
  classical
  let w : E × J → ℝ := fun x => if x ∈ s then v x else 0
  have hw : ∀ x ∈ s, w x = v x := fun x hx => if_pos hx
  have e1 : ∑ i ∈ s, ∑ i' ∈ s, v i * kJ k i i' * v i' = ∑ i ∈ s, ∑ i' ∈ s, w i * kJ k i i' * w i' :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => by rw [hw i hi, hw i' hi']
  rw [e1]
  set A := s.image Prod.snd
  set B := s.image Prod.fst
  have hz : ∀ x, x ∉ s → w x = 0 := fun x hx => if_neg hx
  rw [sum_prod_ext s _ fun x hx => by rw [hz x hx]; simp]
  have : ∀ a ∈ A, ∀ e ∈ B, ∑ i' ∈ s, w (e, a) * kJ k (e, a) i' * w i' =
      ∑ f ∈ B, w (e, a) * k e f * w (f, a) := fun a _ e _ => by
    rw [sum_prod_ext s _ fun x hx => by rw [hz x hx]; ring]
    rw [Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl fun f _ => by simp [kJ]
    · intro b _ hb
      exact Finset.sum_eq_zero fun f _ => by simp [kJ, Ne.symm hb]
    · intro ha; exact absurd ‹a ∈ A› ha
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun e he => this a ha e he]
  exact Finset.sum_nonneg fun a _ => h B (fun e => w (e, a))

theorem SecBd.tensor {k : E → E → ℝ} {L : ℝ} (h : SecBd k L) : SecBd (kJ (J := J) k) L := fun s v => by
  classical
  let w : E × J → ℝ := fun x => if x ∈ s then v x else 0
  have hw : ∀ x ∈ s, w x = v x := fun x hx => if_pos hx
  have hz : ∀ x, x ∉ s → w x = 0 := fun x hx => if_neg hx
  set A := s.image Prod.snd
  set B := s.image Prod.fst
  have hinner : ∀ x, ∑ i' ∈ s, kJ k x i' * v i' = ∑ f ∈ B, k x.1 f * w (f, x.2) := fun x => by
    rw [Finset.sum_congr rfl fun i' hi' => by rw [← hw i' hi'],
      sum_prod_ext s _ fun y hy => by rw [hz y hy]; ring, Finset.sum_eq_single x.2]
    · exact Finset.sum_congr rfl fun f _ => by simp [kJ]
    · intro b _ hb
      exact Finset.sum_eq_zero fun f _ => by simp [kJ, Ne.symm hb]
    · intro ha
      refine Finset.sum_eq_zero fun f _ => ?_
      have : (f, x.2) ∉ s := fun hm => ha (Finset.mem_image.mpr ⟨(f, x.2), hm, rfl⟩)
      rw [hz _ this, mul_zero]
  have hsq : ∑ i ∈ s, v i ^ 2 = ∑ a ∈ A, ∑ e ∈ B, w (e, a) ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi => by rw [← hw i hi]]
    exact sum_prod_ext s _ fun x hx => by rw [hz x hx]; ring
  calc ∑ i ∈ s, (∑ i' ∈ s, kJ k i i' * v i') ^ 2
      = ∑ i ∈ s, (∑ f ∈ B, k i.1 f * w (f, i.2)) ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hinner]
    _ ≤ ∑ i ∈ B ×ˢ A, (∑ f ∈ B, k i.1 f * w (f, i.2)) ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => sq_nonneg _
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩
    _ = ∑ a ∈ A, ∑ e ∈ B, (∑ f ∈ B, k e f * w (f, a)) ^ 2 := by
        rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ a ∈ A, L ^ 2 * ∑ e ∈ B, w (e, a) ^ 2 := Finset.sum_le_sum fun a _ => h B (fun e => w (e, a))
    _ = L ^ 2 * ∑ i ∈ s, v i ^ 2 := by rw [hsq, Finset.mul_sum]

end YMFlow.M456.Proofs.Filters
