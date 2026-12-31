module

public import YMFlow.M3.Proofs.Reduction.Core

/-!
# l.reduction, helper: the pairing of colour indices under the magnetic translations

`tw_pair`: the twist `E_u(y)` of a colour index drops out of the contraction of two factors at the same site
(`E_u(y)` is orthogonal). `line_C2`: a kernel which commutes with the magnetic translations is covariant label by
label. `inv_of_col`: a sum over the labels of a family whose colour-summed density at the sites is invariant
under the translations is invariant.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ}

section Pair

variable (X : Lie N) (u : Pt ℤ)

theorem tw_def (y : Dir → ℝ) (F : LieIdx N → Lib.Ward.T3) (r : LieIdx N) : Lib.Ward.tw X u y F r = ∑ a, Lib.Ward.eM X u y a r * F a := rfl

/-- **The pairing of one colour index.** -/
theorem tw_pair (y : Dir → ℝ) (F G : LieIdx N → Lib.Ward.T3) : ∑ r, Lib.Ward.tw X u y F r * Lib.Ward.tw X u y G r = ∑ a, F a * G a := by
  calc ∑ r, Lib.Ward.tw X u y F r * Lib.Ward.tw X u y G r = ∑ r, ∑ a, F a * (Lib.Ward.eM X u y a r * Lib.Ward.tw X u y G r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [tw_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, F a * ∑ r, Lib.Ward.eM X u y a r * Lib.Ward.tw X u y G r := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    _ = _ := Finset.sum_congr rfl fun a _ => by rw [Lib.Ward.tw_orth]

theorem tw_sum {ι : Type} (s : Finset ι) (y : Dir → ℝ) (F : ι → LieIdx N → Lib.Ward.T3) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => ∑ i ∈ s, F i a) r = ∑ i ∈ s, Lib.Ward.tw X u y (F i) r := by
  simp only [tw_def, Finset.mul_sum]; exact Finset.sum_comm

theorem tw_mul (y : Dir → ℝ) (F : LieIdx N → Lib.Ward.T3) (c : Lib.Ward.T3) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => F a * c) r = Lib.Ward.tw X u y F r * c := by
  simp only [tw_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring

theorem tw_mul' (y : Dir → ℝ) (F : LieIdx N → Lib.Ward.T3) (c : Lib.Ward.T3) (r : LieIdx N) :
    Lib.Ward.tw X u y (fun a => c * F a) r = c * Lib.Ward.tw X u y F r := by
  simp only [tw_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

/-- The pairing of two colour indices. -/
theorem tw_pair2 (y z : Dir → ℝ) (F G : LieIdx N → LieIdx N → Lib.Ward.T3) :
    ∑ r, ∑ r', Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => F a b) r') r * Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => G a b) r') r =
      ∑ a, ∑ b, F a b * G a b := by
  rw [Finset.sum_comm]
  simp only [tw_pair]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => tw_pair X u z _ _

/-- The pairing of three colour indices. -/
theorem tw_pair3 (y z w : Dir → ℝ) (F G : LieIdx N → LieIdx N → LieIdx N → Lib.Ward.T3) :
    ∑ r, ∑ r', ∑ r'', Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => Lib.Ward.tw X u w (fun c => F a b c) r'') r') r *
      Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => Lib.Ward.tw X u w (fun c => G a b c) r'') r') r =
      ∑ a, ∑ b, ∑ c, F a b c * G a b c := by
  calc _ = ∑ r'', ∑ r, ∑ r', Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => Lib.Ward.tw X u w (fun c => F a b c) r'') r') r *
      Lib.Ward.tw X u y (fun a => Lib.Ward.tw X u z (fun b => Lib.Ward.tw X u w (fun c => G a b c) r'') r') r := by
        exact (Finset.sum_congr rfl fun r _ => Finset.sum_comm).trans Finset.sum_comm
    _ = ∑ r'', ∑ a, ∑ b, Lib.Ward.tw X u w (fun c => F a b c) r'' * Lib.Ward.tw X u w (fun c => G a b c) r'' :=
        Finset.sum_congr rfl fun r'' _ => tw_pair2 X u y z (fun a b => Lib.Ward.tw X u w (fun c => F a b c) r'')
          (fun a b => Lib.Ward.tw X u w (fun c => G a b c) r'')
    _ = ∑ a, ∑ b, ∑ r'', Lib.Ward.tw X u w (fun c => F a b c) r'' * Lib.Ward.tw X u w (fun c => G a b c) r'' := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => tw_pair X u w _ _

end Pair

section Lines

variable {S S' : Type}

end Lines

section Inv

variable {A Fs Gs Rest Sites Col : Type} [Fintype Col] {I : Type} [Fintype I]

/-- The sum over the labels as the sum over the sites of the sums over the colours. -/
theorem tsum_regroup (e : Rest ≃ Sites × Col) {g : Rest → Lib.Ward.T3} (hg : Lib.Ward.Sm g) :
    (Lib.Ward.Sm fun σ => ∑ c, g (e.symm (σ, c))) ∧ ∑' r, g r = ∑' σ, ∑ c, g (e.symm (σ, c)) := by
  have h : Lib.Ward.Sm fun q : Sites × Col => g (e.symm q) := hg.comp_inj e.symm.injective
  have h1 := h.iter
  simp only [tsum_fintype] at h1
  refine ⟨h1, ?_⟩
  rw [← e.symm.tsum_eq, h.tsum_prod]
  simp only [tsum_fintype]

/-- **Invariance of the sums over the labels from the invariance of the colour-summed densities.** -/
theorem inv_of_col (e : Rest ≃ Sites × Col) (shS : Sites → Sites) (hb : Function.Bijective shS)
    (Θ : I → I → Rest → Lib.Ward.T3) (Θ' : I → I → Rest → Lib.Ward.T3) (h1 : ∀ a b, Lib.Ward.Sm (Θ a b)) (h2 : ∀ a b, Lib.Ward.Sm (Θ' a b))
    (hinv : ∀ σ, ∑ x : I × I × Col, Θ' x.1 x.2.1 (e.symm (shS σ, x.2.2)) =
      ∑ x : I × I × Col, Θ x.1 x.2.1 (e.symm (σ, x.2.2))) :
    ∑ a, ∑ b, ∑' r, Θ' a b r = ∑ a, ∑ b, ∑' r, Θ a b r := by
  have k1 : ∀ a b, ∑' r, Θ a b r = ∑' σ, ∑ c, Θ a b (e.symm (σ, c)) := fun a b => (tsum_regroup e (h1 a b)).2
  have k2 : ∀ a b, ∑' r, Θ' a b r = ∑' σ, ∑ c, Θ' a b (e.symm (shS σ, c)) := fun a b => by
    rw [(tsum_regroup e (h2 a b)).2]
    exact ((Equiv.ofBijective _ hb).tsum_eq fun σ => ∑ c, Θ' a b (e.symm (σ, c))).symm
  have s1 : ∀ a b, Lib.Ward.Sm fun σ => ∑ c, Θ a b (e.symm (σ, c)) := fun a b => (tsum_regroup e (h1 a b)).1
  have s2 : ∀ a b, Lib.Ward.Sm fun σ => ∑ c, Θ' a b (e.symm (shS σ, c)) := fun a b =>
    (tsum_regroup e (h2 a b)).1.comp_inj hb.1
  have sw : ∀ f : I → I → Sites → Lib.Ward.T3, (∀ a b, Lib.Ward.Sm (f a b)) →
      ∑ a, ∑ b, ∑' σ, f a b σ = ∑' σ, ∑ a, ∑ b, f a b σ := fun f h => by
    calc ∑ a, ∑ b, ∑' σ, f a b σ = ∑ a, ∑' σ, ∑ b, f a b σ :=
          Finset.sum_congr rfl fun a _ => (Lib.Ward.Sm.tsum_fin fun b => h a b).symm
      _ = _ := (Lib.Ward.Sm.tsum_fin fun a => Lib.Ward.Sm.finset_sum _ fun b _ => h a b).symm
  simp only [k1, k2]
  rw [sw _ s1, sw _ s2]
  refine tsum_congr fun σ => ?_
  have := hinv σ
  simp only [Fintype.sum_prod_type] at this
  exact this

end Inv

end YMFlow.M3.Proofs.Reduction
