module

public import YMFlow.M3.Proofs.FieldEnergyS.GVal
public import YMFlow.Lib.Graphs.RAG1

/-!
# l.fieldenergy, Part B: contractions under an orthogonal change of the labels

If the vertices and the lines of a contraction are transformed by one orthogonal matrix on the labels, the contraction does not
change (`contraction_sym`). It is used for the gauge transformations (rotations of the Lie algebra at every link) and for the
translations (permutations of the labels).
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

section Tensor

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The product of the matrix entries over the slots. -/
def oT (O : I → I → ℝ) (ℓ j : S → I) : ℝ := ∏ s, O (ℓ s) (j s)

theorem oT_orth {O : I → I → ℝ} (hO : ∀ j k, ∑ i, O i j * O i k = if j = k then 1 else 0) (j k : S → I) :
    ∑ ℓ : S → I, oT O ℓ j * oT O ℓ k = if j = k then 1 else 0 := by
  have h1 : ∀ ℓ : S → I, oT O ℓ j * oT O ℓ k = ∏ s, O (ℓ s) (j s) * O (ℓ s) (k s) := fun ℓ =>
    Finset.prod_mul_distrib.symm
  have h2 := Finset.prod_univ_sum (fun _ : S => (Finset.univ : Finset I)) fun s i => O i (j s) * O i (k s)
  rw [Fintype.piFinset_univ] at h2
  rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, ← h2, Finset.prod_congr rfl fun s _ => hO (j s) (k s)]
  by_cases h : j = k
  · rw [if_pos h]; exact Finset.prod_eq_one fun s _ => if_pos (congrFun h s)
  · rw [if_neg h]
    obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

/-- The transformed product of functions of disjoint groups of slots is the product of the transformed functions. -/
theorem oT_prod {B : Type} [Fintype B] (O : I → I → ℝ) (d : B → ℕ) (e : (Σ b, Fin (d b)) ≃ S)
    (T : ∀ b, (Fin (d b) → I) → ℝ) (ℓ : S → I) :
    ∏ b, ∑ k : Fin (d b) → I, oT O (fun r => ℓ (e ⟨b, r⟩)) k * T b k =
      ∑ j : S → I, oT O ℓ j * ∏ b, T b fun r => j (e ⟨b, r⟩) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Fintype.sum_equiv ((Equiv.piCurry fun (_ : B) _ => I).symm.trans (Equiv.arrowCongr e (Equiv.refl I))) _ _
    fun k => ?_
  have hk : ∀ b r, ((Equiv.piCurry fun (_ : B) _ => I).symm.trans (Equiv.arrowCongr e (Equiv.refl I))) k (e ⟨b, r⟩) =
      k b r := fun b r => by
    show k (e.symm (e ⟨b, r⟩)).1 (e.symm (e ⟨b, r⟩)).2 = _
    rw [Equiv.symm_apply_apply]
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun b _ => congrArg _ (funext fun r => (hk b r).symm))
  unfold oT
  rw [← e.prod_comp, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun r _ => by rw [hk]

theorem oT_contr {O : I → I → ℝ} (hO : ∀ j k, ∑ i, O i j * O i k = if j = k then 1 else 0) {χ χ' : I → Prop}
    (hχ : ∀ i j, O i j ≠ 0 → (χ' i ↔ χ j)) (s₀ : S) (A A' B B' : (S → I) → ℝ)
    (hA : ∀ ℓ, A' ℓ = ∑ j, oT O ℓ j * A j) (hB : ∀ ℓ, B' ℓ = ∑ j, oT O ℓ j * B j) :
    (∑ ℓ : S → I, if χ' (ℓ s₀) then A' ℓ * B' ℓ else 0) = ∑ j : S → I, if χ (j s₀) then A j * B j else 0 := by
  have h1 : ∀ ℓ : S → I, (if χ' (ℓ s₀) then A' ℓ * B' ℓ else 0) =
      ∑ j, ∑ k, oT O ℓ j * oT O ℓ k * ((if χ (j s₀) then A j else 0) * B k) := fun ℓ => by
    have h2 : (if χ' (ℓ s₀) then A' ℓ else 0) = ∑ j, oT O ℓ j * if χ (j s₀) then A j else 0 := by
      rw [hA]
      have h3 : ∀ j : S → I, oT O ℓ j * (if χ (j s₀) then A j else 0) = if χ' (ℓ s₀) then oT O ℓ j * A j else 0 := by
        intro j
        by_cases h0 : O (ℓ s₀) (j s₀) = 0
        · have : oT O ℓ j = 0 := Finset.prod_eq_zero (Finset.mem_univ s₀) h0
          simp [this]
        · by_cases h4 : χ (j s₀)
          · rw [if_pos h4, if_pos ((hχ _ _ h0).2 h4)]
          · rw [if_neg h4, if_neg fun h => h4 ((hχ _ _ h0).1 h), mul_zero]
      rw [Finset.sum_congr rfl fun j _ => h3 j]
      split_ifs <;> simp
    have h6 : (if χ' (ℓ s₀) then A' ℓ * B' ℓ else 0) = (if χ' (ℓ s₀) then A' ℓ else 0) * B' ℓ := by
      split_ifs <;> simp
    rw [h6, h2, hB, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun ℓ _ => h1 ℓ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h5 : ∀ k : S → I, ∑ ℓ : S → I, oT O ℓ j * oT O ℓ k * ((if χ (j s₀) then A j else 0) * B k) =
      if j = k then (if χ (j s₀) then A j else 0) * B k else 0 := fun k => by
    rw [← Finset.sum_mul, oT_orth hO, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl fun k _ => h5 k, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ite_mul, zero_mul]

end Tensor

section Graph

variable {n q : ℕ} (Γ : VacGraph n q)

/-- The slots, line by line. -/
def lineE (h : Γ.IsValid) : (Σ _ : {s // s < Γ.pair s}, Fin 2) ≃ Fin q :=
  Equiv.ofBijective (fun p => ![p.1.1, Γ.pair p.1.1] p.2) <| by
    constructor
    · rintro ⟨⟨s, hs⟩, r⟩ ⟨⟨s', hs'⟩, r'⟩ e
      have hp := h.1
      fin_cases r <;> fin_cases r' <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at e
      · subst e; rfl
      · subst e; rw [hp] at hs; exact absurd hs (lt_asymm hs')
      · subst e; rw [hp] at hs'; exact absurd hs' (lt_asymm hs)
      · have e' : s = s' := by rw [← hp s, e, hp]
        subst e'; rfl
    · intro s
      rcases lt_trichotomy s (Γ.pair s) with h1 | h1 | h1
      · exact ⟨⟨⟨s, h1⟩, 0⟩, rfl⟩
      · exact absurd h1.symm (h.2.1 s)
      · exact ⟨⟨⟨Γ.pair s, by rw [h.1]; exact h1⟩, 1⟩, h.1 s⟩

variable {Γ} {I : Type} [Fintype I]

/-- **The contraction does not change under an orthogonal change of the labels.** -/
theorem contraction_sym (hΓ : Γ.IsValid) {O : I → I → ℝ} (hO : ∀ j k, ∑ i, O i j * O i k = if j = k then 1 else 0)
    {χ χ' : I → Prop} (hχ : ∀ i j, O i j ≠ 0 → (χ' i ↔ χ j)) (s₀ : Fin q)
    (v v' : ∀ x, (Fin (Γ.deg x) → I) → ℝ) (l l' : I → I → ℝ)
    (hv : ∀ x is, v' x is = ∑ js, oT O is js * v x js)
    (hl : ∀ i j, l' i j = ∑ k, ∑ m, O i k * O j m * l k m) :
    (∑ ℓ : Fin q → I, if χ' (ℓ s₀) then (∏ x, v' x fun r => ℓ (Γ.slots x r)) *
        ∏ s, (if s < Γ.pair s then l' (ℓ s) (ℓ (Γ.pair s)) else 1) else 0) =
      ∑ ℓ : Fin q → I, if χ (ℓ s₀) then (∏ x, v x fun r => ℓ (Γ.slots x r)) *
        ∏ s, (if s < Γ.pair s then l (ℓ s) (ℓ (Γ.pair s)) else 1) else 0 := by
  refine oT_contr hO hχ s₀ _ _ _ _ (fun ℓ => ?_) fun ℓ => ?_
  · have h1 := oT_prod O Γ.deg (Lib.Graphs.slotE Γ) v ℓ
    refine Eq.trans (Finset.prod_congr rfl fun x _ => ?_) h1
    exact hv x _
  · have h2 : ∀ (m : I → I → ℝ) (j : Fin q → I), (∏ s, if s < Γ.pair s then m (j s) (j (Γ.pair s)) else 1) =
        ∏ p : {s // s < Γ.pair s}, m (j p.1) (j (Γ.pair p.1)) := fun m j => by
      rw [← Finset.prod_filter]
      exact Finset.prod_subtype _ (by simp) _
    have h1 := oT_prod O (fun _ => 2) (lineE Γ hΓ) (fun _ k => l (k 0) (k 1)) ℓ
    simp only [h2]
    refine Eq.trans (Finset.prod_congr rfl fun p _ => ?_) h1
    rw [hl, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (finTwoArrowEquiv I) _ _ fun k => ?_).symm
    unfold oT
    rw [Fin.prod_univ_two]
    rfl

end Graph

end YMFlow.M3.Proofs.FieldEnergyS
