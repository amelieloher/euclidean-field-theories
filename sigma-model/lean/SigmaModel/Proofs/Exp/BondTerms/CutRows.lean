module

public import SigmaModel.Proofs.Exp.BondTerms.Kernel

/-!
# Row bounds and errors for compositions of truncated kernels (L1407)
For BondTermsSmall and TermsSmall.
-/

public section

namespace SigmaModel.BondTerms

variable {I J K : Type}

theorem RowLe.mono {A : I → J → ℝ} {a b : ℝ} (h : RowLe A a) (hab : a ≤ b) :
    RowLe A b := fun i => ⟨(h i).1, (h i).2.trans hab⟩

theorem rowLe_sum_left {A : I ⊕ J → K → ℝ} {a : ℝ}
    (h₁ : RowLe (fun i k => A (Sum.inl i) k) a)
    (h₂ : RowLe (fun j k => A (Sum.inr j) k) a) : RowLe A a := by
  intro x
  cases x with
  | inl i => exact h₁ i
  | inr j => exact h₂ j

theorem rowLe_sum_right {A : K → I ⊕ J → ℝ} {a b : ℝ}
    (h₁ : RowLe (fun k i => A k (Sum.inl i)) a)
    (h₂ : RowLe (fun k j => A k (Sum.inr j)) b) : RowLe A (a + b) := by
  intro x
  let f (z : I ⊕ J) : ℝ := ‖A x z‖
  change Summable f ∧ (∑' z, f z) ≤ a + b
  have h₁' : Summable (f ∘ Sum.inl) := (h₁ x).1
  have h₂' : Summable (f ∘ Sum.inr) := (h₂ x).1
  exact ⟨h₁'.sum f h₂', (h₁'.tsum_sum h₂').le.trans (add_le_add (h₁ x).2 (h₂ x).2)⟩

/-- The original and cut kernels have common row budget, with a relative tail bound. -/
structure CutBound (A A' : I → J → ℝ) (R t : ℝ) : Prop where
  full : RowLe A R
  cut : RowLe A' R
  error : RowLe (fun i j => A' i j - A i j) (R * t)

theorem CutBound.mono {A A' : I → J → ℝ} {R R' t t' : ℝ}
    (h : CutBound A A' R t) (hR : R ≤ R') (ht : t ≤ t') (ht₀ : 0 ≤ t) (hR₀ : 0 ≤ R') :
    CutBound A A' R' t' :=
  ⟨h.full.mono hR, h.cut.mono hR, h.error.mono
    (mul_le_mul hR ht ht₀ hR₀)⟩

theorem CutBound.of_weighted {A : I → J → ℝ} {d D : I → J → ℝ}
    {c r b s l : ℝ} (hc : 0 ≤ c) (hl : 0 < l) (hd : ∀ i j, 0 ≤ d i j)
    (h : KernelLe d c A r b) (hD : ∀ i j, D i j ≤ l * (d i j + 3)) :
    CutBound A (fun i j => if D i j ≤ s then A i j else 0) r
      (Real.exp (-c * (s / l - 3))) := by
  have hr := rowLe_of_weighted hc hd h
  refine ⟨hr, hr.cut D, cut_error_row hc h ?_⟩
  intro i j hj
  have hlt := hj.trans_le (hD i j)
  have hs : s / l < d i j + 3 := (div_lt_iff₀ hl).mpr (by rwa [mul_comm])
  linarith

theorem CutBound.sum_left {A A' : I ⊕ J → K → ℝ} {R t : ℝ}
    (h₁ : CutBound (fun i k => A (Sum.inl i) k) (fun i k => A' (Sum.inl i) k) R t)
    (h₂ : CutBound (fun j k => A (Sum.inr j) k) (fun j k => A' (Sum.inr j) k) R t) :
    CutBound A A' R t :=
  ⟨rowLe_sum_left h₁.full h₂.full, rowLe_sum_left h₁.cut h₂.cut,
    rowLe_sum_left h₁.error h₂.error⟩

theorem CutBound.sum_right {A A' : K → I ⊕ J → ℝ} {R₁ R₂ t : ℝ}
    (h₁ : CutBound (fun k i => A k (Sum.inl i)) (fun k i => A' k (Sum.inl i)) R₁ t)
    (h₂ : CutBound (fun k j => A k (Sum.inr j)) (fun k j => A' k (Sum.inr j)) R₂ t) :
    CutBound A A' (R₁ + R₂) t := by
  refine ⟨rowLe_sum_right h₁.full h₂.full, rowLe_sum_right h₁.cut h₂.cut, ?_⟩
  rw [add_mul]
  exact rowLe_sum_right h₁.error h₂.error

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem action_sum {A : K → I ⊕ J → ℝ} {a b D : ℝ} (f : I ⊕ J → E)
    (h₁ : RowLe (fun k i => A k (Sum.inl i)) a)
    (h₂ : RowLe (fun k j => A k (Sum.inr j)) b)
    (hD : 0 ≤ D) (hf : ∀ x, ‖f x‖ ≤ D) (k : K) :
    action A f k =
      action (fun k i => A k (Sum.inl i)) (f ∘ Sum.inl) k +
        action (fun k j => A k (Sum.inr j)) (f ∘ Sum.inr) k :=
  (action_summable h₁ hD (fun i => hf (Sum.inl i)) k).of_norm.tsum_sum
    (action_summable h₂ hD (fun j => hf (Sum.inr j)) k).of_norm

theorem action_add_kernel {A B : I → J → ℝ} {a b D : ℝ} (f : J → E)
    (hA : RowLe A a) (hB : RowLe B b) (hD : 0 ≤ D) (hf : ∀ j, ‖f j‖ ≤ D) (i : I) :
    action (fun i j => A i j + B i j) f i = action A f i + action B f i := by
  simp only [action, add_smul]
  exact (action_summable hA hD hf i).of_norm.tsum_add (action_summable hB hD hf i).of_norm

end SigmaModel.BondTerms
