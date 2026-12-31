module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.NNReal.Defs

/-!
# The derivative and coefficient sequences along active descendants, P2:L4940–4966

For `CalCancelAnalytic`: from the one-step contraction on a tree of levels, build the two
sequences of the deterministic recurrence. The root is at the level `i₁`, the active sites of a
level are the children of the active sites of the next one. Index `j` belongs to the level
`i₁ - j`.
-/

public section

namespace SigmaModel.CalCancelAnalytic

variable {J : ℕ} {X : Fin (J+1) → Type*}
  (kids : ∀ i : Fin J, X i.succ → Finset (X i.castSucc))

/-- The sites reached from the root `y` through the designated children. -/
private inductive Active (i₁ : Fin (J+1)) (y : X i₁) : ∀ i, X i → Prop
  | root : Active i₁ y i₁ y
  | step (i : Fin J) (z : X i.succ) (x : X i.castSucc) :
      Active i₁ y i.succ z → x ∈ kids i z → Active i₁ y i.castSucc x

private theorem active_parent {i₁ : Fin (J+1)} {y : X i₁} (j : Fin J)
    (hj : j.castSucc ≠ i₁) (x : X j.castSucc) (h : Active kids i₁ y j.castSucc x) :
    ∃ z, Active kids i₁ y j.succ z ∧ x ∈ kids j z := by
  have key : ∀ i (x' : X i), Active kids i₁ y i x' → i ≠ i₁ →
      ∃ (j : Fin J) (z : X j.succ), Active kids i₁ y j.succ z ∧
        ∃ x'' ∈ kids j z, (⟨i, x'⟩ : Σ i, X i) = ⟨j.castSucc, x''⟩ := by
    intro i x' h
    cases h with
    | root => intro h; exact absurd rfl h
    | step i z x hz hx => intro _; exact ⟨i, z, hz, _, hx, rfl⟩
  obtain ⟨j', z, hz, x'', hx'', he⟩ := key _ x h hj
  obtain ⟨h1, h2⟩ := Sigma.mk.inj he
  obtain rfl : j = j' := Fin.castSucc_injective _ h1
  obtain rfl := eq_of_heq h2
  exact ⟨z, hz, hx''⟩

/-- The two sequences of P2:L4963–4971, from the first derivative bound, the contraction of one
step and the bound of the coefficients at the top level. -/
theorem sequences [∀ i, Fintype (X i)]
    (coeff : ∀ i, X i → ℝ) (P : ∀ i, X i → ℝ → Prop)
    (i₀ i₁ : Fin (J+1)) (hi : i₀ < i₁) (y : X i₁) (K δ Cd Ct : ℝ)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (hCd : 0 ≤ Cd) (hCt : 0 ≤ Ct)
    (first : ∀ i : Fin J, i.castSucc = i₀ → ∀ x, P i.succ x Cd)
    (step : ∀ i : Fin J, i₀ < i.castSucc → i.succ ≤ i₁ → ∀ y : X i.succ, ∀ a c : ℝ,
      0 ≤ a → 0 ≤ c → (∀ x ∈ kids i y, P i.castSucc x a ∧ |coeff i.castSucc x| ≤ c) →
      P i.succ y (a/2+K*c) ∧
        ∀ x ∈ kids i y, |coeff i.succ y - coeff i.castSucc x| ≤ δ*(a+c))
    (top : ∀ x, |coeff i₁ x| ≤ Ct) :
    ∃ a c : ℕ → ℝ, (∀ j < i₁.val-i₀.val, 0 ≤ a j ∧ 0 ≤ c j) ∧
      c 0 ≤ Ct ∧ a (i₁.val-i₀.val-1) = Cd ∧
      (∀ j, j+1 < i₁.val-i₀.val → a j ≤ a (j+1)/2 + K*c (j+1)) ∧
      (∀ j, j+1 < i₁.val-i₀.val → c (j+1) ≤ c j + δ*(a (j+1)+c (j+1))) ∧
      |coeff i₁ y| ≤ c 0 ∧ P i₁ y (a 0) := by
  classical
  have hi' : i₀.val < i₁.val := hi
  have hJ : i₁.val < J+1 := i₁.isLt
  -- the supremum of the coefficients over the active sites of a level
  let s : ∀ i, NNReal := fun i =>
    (Finset.univ.filter (Active kids i₁ y i)).sup fun x => Real.toNNReal |coeff i x|
  have s_ge : ∀ i x, Active kids i₁ y i x → |coeff i x| ≤ (s i : ℝ) := by
    intro i x hx
    refine (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr ?_)
    exact Finset.le_sup (f := fun x => Real.toNNReal |coeff i x|)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)
  have s_le : ∀ i (B : ℝ), 0 ≤ B → (∀ x, Active kids i₁ y i x → |coeff i x| ≤ B) →
      (s i : ℝ) ≤ B := by
    intro i B hB h
    have : s i ≤ Real.toNNReal B :=
      Finset.sup_le fun x hx => Real.toNNReal_le_toNNReal (h x (Finset.mem_filter.mp hx).2)
    exact (NNReal.coe_le_coe.mpr this).trans_eq (Real.coe_toNNReal B hB)
  let cs : ℕ → ℝ := fun n => if h : n < J+1 then (s ⟨n, h⟩ : ℝ) else 0
  have cs_eq : ∀ i : Fin (J+1), cs i.val = s i := fun i => dite_eq_left i.isLt
  have cs_nonneg : ∀ n, 0 ≤ cs n := by
    intro n
    simp only [cs]
    split
    · exact NNReal.coe_nonneg _
    · exact le_rfl
  -- the derivative bounds, from the finest level upwards
  let e : ℕ → ℝ := fun k => Nat.rec Cd (fun k ek => ek/2 + K*cs (i₀.val+1+k)) k
  have e_succ : ∀ k, e (k+1) = e k/2 + K*cs (i₀.val+1+k) := fun k => rfl
  have e_nonneg : ∀ k, 0 ≤ e k := by
    intro k
    induction k with
    | zero => exact hCd
    | succ k ih =>
      rw [e_succ]
      exact add_nonneg (div_nonneg ih zero_le_two) (mul_nonneg hK (cs_nonneg _))
  have der : ∀ k < i₁.val-i₀.val, ∀ i : Fin (J+1), i.val = i₀.val+1+k →
      ∀ x : X i, Active kids i₁ y i x → P i x (e k) := by
    intro k
    induction k with
    | zero =>
      intro _ i hik
      obtain ⟨j, rfl, hj⟩ : ∃ j : Fin J, i = j.succ ∧ j.val = i₀.val :=
        ⟨⟨i₀.val, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega), rfl⟩
      intro x _
      exact first j (Fin.ext hj) x
    | succ k ih =>
      intro hk i hik
      obtain ⟨j, rfl, hj⟩ : ∃ j : Fin J, i = j.succ ∧ j.val = i₀.val+1+k :=
        ⟨⟨i₀.val+1+k, by omega⟩, Fin.ext (by simp only [Fin.val_succ]; omega), rfl⟩
      intro x hact
      have hj0 : i₀ < j.castSucc := by
        rw [Fin.lt_def, Fin.val_castSucc]; omega
      have hj1 : j.succ ≤ i₁ := by
        rw [Fin.le_def, Fin.val_succ]; omega
      have hcs : cs (i₀.val+1+k) = s j.castSucc := by
        rw [← hj]; exact cs_eq j.castSucc
      rw [e_succ, hcs]
      refine (step j hj0 hj1 x (e k) (s j.castSucc) (e_nonneg k) (NNReal.coe_nonneg _) ?_).1
      intro z hz
      have hz' := Active.step j x z hact hz
      exact ⟨ih (by omega) j.castSucc hj z hz', s_ge _ z hz'⟩
  -- the contraction of the coefficients
  have coef : ∀ j, j+1 < i₁.val-i₀.val →
      cs (i₁.val-(j+1)) ≤ cs (i₁.val-j) + δ*(e (i₁.val-i₀.val-1-(j+1)) + cs (i₁.val-(j+1))) := by
    intro j hj
    let m : Fin J := ⟨i₁.val-(j+1), by omega⟩
    have hm0 : i₀ < m.castSucc := by
      rw [Fin.lt_def]; simp only [m, Fin.val_castSucc]; omega
    have hm1 : m.succ ≤ i₁ := by
      rw [Fin.le_def]; simp only [m, Fin.val_succ]; omega
    have hne : m.castSucc ≠ i₁ := by
      intro h
      have := congrArg Fin.val h
      simp only [m, Fin.val_castSucc] at this
      omega
    have h1 : cs (i₁.val-(j+1)) = s m.castSucc := cs_eq m.castSucc
    have h2 : cs (i₁.val-j) = s m.succ := by
      rw [show i₁.val-j = m.succ.val by simp only [m, Fin.val_succ]; omega]
      exact cs_eq _
    rw [h1, h2]
    have hev : m.castSucc.val = i₀.val+1+(i₁.val-i₀.val-1-(j+1)) := by
      simp only [m, Fin.val_castSucc]; omega
    have hbound : 0 ≤ δ*(e (i₁.val-i₀.val-1-(j+1)) + (s m.castSucc : ℝ)) :=
      mul_nonneg hδ (add_nonneg (e_nonneg _) (NNReal.coe_nonneg _))
    refine s_le _ _ (add_nonneg (NNReal.coe_nonneg _) hbound) fun x hx => ?_
    obtain ⟨z, hz, hxz⟩ := active_parent kids m hne x hx
    have hstep := (step m hm0 hm1 z (e (i₁.val-i₀.val-1-(j+1))) (s m.castSucc) (e_nonneg _)
      (NNReal.coe_nonneg _) fun w hw => by
        have hw' := Active.step m z w hz hw
        exact ⟨der _ (by omega) _ hev w hw', s_ge _ w hw'⟩).2 x hxz
    have htri := abs_sub_abs_le_abs_sub (coeff m.castSucc x) (coeff m.succ z)
    rw [abs_sub_comm (coeff m.castSucc x)] at htri
    linarith [s_ge _ z hz]
  refine ⟨fun j => e (i₁.val-i₀.val-1-j), fun j => cs (i₁.val-j),
    fun j _ => ⟨e_nonneg _, cs_nonneg _⟩, ?_, ?_, ?_, coef, ?_, ?_⟩
  · change cs (i₁.val-0) ≤ Ct
    rw [Nat.sub_zero, cs_eq]
    exact s_le _ _ hCt fun x _ => top x
  · change e (i₁.val-i₀.val-1-(i₁.val-i₀.val-1)) = Cd
    rw [Nat.sub_self]
    rfl
  · intro j hj
    change e (i₁.val-i₀.val-1-j) ≤ e (i₁.val-i₀.val-1-(j+1))/2 + K*cs (i₁.val-(j+1))
    rw [show i₁.val-i₀.val-1-j = (i₁.val-i₀.val-1-(j+1))+1 by omega, e_succ,
      show i₀.val+1+(i₁.val-i₀.val-1-(j+1)) = i₁.val-(j+1) by omega]
  · change |coeff i₁ y| ≤ cs (i₁.val-0)
    rw [Nat.sub_zero, cs_eq]
    exact s_ge _ y Active.root
  · change P i₁ y (e (i₁.val-i₀.val-1-0))
    rw [Nat.sub_zero]
    exact der _ (by omega) i₁ (by omega) y Active.root

end SigmaModel.CalCancelAnalytic
