module

public import YMFlow.M2.Proofs.OnEvent.PerCmp
public import YMFlow.M2.Proofs.OnEvent.Clauses

/-!
# OnEvent: `S̄_{m+1}` on the torus and its cover terms (09:322-334)

The derivatives of `A ↦ S̄_m(exp(sA))` on the torus against the sums of the derivatives of the terms
`Flow.sbarTerm` at a field of `ℤ⁴` which agrees near the first link (x.remainder `Periodisation` for the zero action).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-- The zero action. -/
def zeroAct (N : ℕ) : LocalAction N 1 (fun _ => 0) where
  c_pos := one_pos
  a := fun _ _ => 0
  dep := fun _ _ _ _ => rfl
  smooth := fun _ _ => contDiffAt_const
  gauge := fun _ _ _ => rfl
  summable := fun j => by
    have h : ∀ X : Finset (Link ℤ), cNorm (fun _ : Field ℤ (SU N) => (0 : ℝ)) X j = 0 := fun X => by
      have h1 : ∀ (i : ℕ) (U : Field ℤ (SU N)),
          iteratedFDeriv ℝ i (YMFlow.chart (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U) 0 = 0 := fun i U => by
        rw [show YMFlow.chart (fun _ : Field ℤ (SU N) => (0 : ℝ)) X U = fun _ => 0 from rfl,
          iteratedFDeriv_fun_zero]
        rfl
      simp only [cNorm, supDeriv, derivX, h1]
      simp only [ENNReal.iSup_eq_zero, ENNReal.coe_eq_zero]
      intro i _ U
      rw [← NNReal.coe_eq_zero, coe_nnnorm]
      exact ContinuousMultilinearMap.opNorm_zero
    simp [h]
  flat := fun _ => rfl
  symm := fun _ _ _ _ => by simp [LocalTerms.diff]

variable {K : Construction N ε}

/-- The index of a term of `S̄` among those of the remainder. -/
def emb (F : Flow K) (m : ℕ) : F.SbarIdx m → F.RemIdx m 0
  | Sum.inl t => Sum.inl t
  | Sum.inr t => Sum.inr (Sum.inl t)

theorem emb_inj (F : Flow K) (m : ℕ) : Function.Injective (emb F m) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b <;> simp_all [emb]

theorem beta_pos (F : Flow K) {m : ℕ} (hm : F.Def m) : 0 < F.βs m := by linarith [(F.adm m hm).three_le]

theorem expField_resc {R : Type} {β s : ℝ} (hβ : 0 < β) (A : Field R (Lie N)) :
    expField (β ^ (-(1 : ℝ) / 2) • ((s / β ^ (-(1 : ℝ) / 2)) • A)) = expField (s • A) := by
  rw [smul_smul, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ _).ne']

/-- The terms of `S̄` at the scale `s` are rescaled terms of the remainder of the zero action. -/
theorem sbarTerm_eq (F : Flow K) {m : ℕ} (hm : F.Def m) (s : ℝ) (t : F.SbarIdx m) (A : Field ℤ (Lie N)) :
    F.sbarTerm m hm s t A = F.remTerm m hm 0 (fun _ => zeroAct N) (emb F m t)
      ((s / F.βs m ^ (-(1 : ℝ) / 2)) • A) := by
  rcases t with t | ⟨⟨σ, X⟩, e₀, y⟩ <;>
    simp only [emb, Flow.sbarTerm, Flow.remTerm, expField_resc (beta_pos F hm)]

theorem sbar_eq (F : Flow K) {m : ℕ} (hm : F.Def m) (s : ℝ) (A : Field (Torus (F.side m)) (Lie N)) :
    F.Sbar m hm (expField (s • A)) =
      remainderR F m hm (fun _ : Fin 1 => zeroAct N) ((s / F.βs m ^ (-(1 : ℝ) / 2)) • A) := by
  have h0 : ∀ U : Field (Torus (F.side m)) (SU N), (zeroAct N).onTorus U = 0 := fun U => by
    simp [LocalTerms.onTorus, zeroAct]
  simp only [remainderR, expField_resc (beta_pos F hm), h0, mul_zero, Finset.sum_const_zero, sub_zero]

theorem sbar_dep (hR : Remainder.Stmt N ε K) (F : Flow K) {m : ℕ} (hm : F.Def m) (s : ℝ) (t : F.SbarIdx m) :
    ∃ X : Finset (Link ℤ), DependsOn (F.sbarTerm m hm s t) (X : Set (Link ℤ)) := by
  obtain ⟨g, hg, -, hX, -⟩ := hR.1 0 1 (fun _ => 0) F m hm (fun _ => zeroAct N)
  obtain ⟨X, hd, -⟩ := hX (emb F m t)
  refine ⟨X, fun A B h => ?_⟩
  rw [sbarTerm_eq, sbarTerm_eq, hg, hg]
  exact @hd _ _ fun e he => by simp only [expField, Pi.smul_apply, h e he]

/-- The derivatives of the terms which come from the action vanish. -/
theorem rem_zero (F : Flow K) {m : ℕ} (hm : F.Def m) (i : F.RemIdx m 0) (hi : i ∉ Set.range (emb F m))
    (A : Field ℤ (Lie N)) {j : ℕ} (es : Fin j → Link ℤ) (Xs : Fin j → Lie N) (hj : j ≠ 0) :
    dirDeriv (F.remTerm m hm 0 (fun _ => zeroAct N) i) A es Xs = 0 := by
  rcases i with t | t | t
  · exact absurd ⟨Sum.inl t, rfl⟩ hi
  · exact absurd ⟨Sum.inr t, rfl⟩ hi
  · have h : F.remTerm m hm 0 (fun _ => zeroAct N) (Sum.inr (Sum.inr t)) = fun _ => 0 := by
      funext B
      simp [Flow.remTerm, zeroAct]
    rw [h, dirDeriv, iteratedFDeriv_const_of_ne hj]
    rfl

/-- **`S̄_m(exp(sA))` against its cover terms**: the fields agree at distance less than `R` from the first link and
the given links are within `ρ` of it, `R + ρ` at most the side. -/
theorem sbar_cover (hR : Remainder.Stmt N ε K) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m)
    (s : ℝ), 0 ≤ s → s ≤ 2 * F.βs m ^ (-(1 : ℝ) / 2) → ∀ (A : Field (Torus (F.side m)) (Lie N))
    (A' : Field ℤ (Lie N)) (e : Link ℤ) (R ρ : ℝ), 0 ≤ R →
    (∀ f, (ldist e f : ℝ) < R → A (projLink (F.side m) f) = A' f) → R + ρ ≤ ((F.side m : ℕ) : ℝ) →
    ∀ (j : ℕ), j < 6 → ∀ (es : Fin j → Link ℤ), (∀ i, (ldist e (es i) : ℝ) ≤ ρ) →
    ∀ (Xs : Fin (j + 1) → Lie N), (∀ i, ‖Xs i‖ ≤ 1) →
    |dirDeriv (fun B => F.Sbar m hm (expField (s • B))) A
        (Fin.cons (projLink (F.side m) e) fun i => projLink (F.side m) (es i)) Xs -
      ∑' t, dirDeriv (F.sbarTerm m hm s t) A' (Fin.cons e es) Xs| ≤ 3 * efb c C (F.βs m) R := by
  obtain ⟨c, C, hc, hC, hE⟩ := hR.2.2.2.2.1
  refine ⟨c, C, hc, hC, fun F m hm s hs hs2 A A' e R ρ hR0 hA hL j hj es hes Xs hX => ?_⟩
  have hβ := beta_pos F hm
  have hfam := hE F m hm s hs hs2
  set κ := s / F.βs m ^ (-(1 : ℝ) / 2) with hκ
  set W : Fin 1 → LocalAction N 1 (fun _ => 0) := fun _ => zeroAct N
  obtain ⟨hS, hP⟩ := hR.2.2.2.2.2.2.2 0 1 (fun _ => 0) F m hm W (κ • A)
  obtain ⟨-, -, h3⟩ := hP j hj e (fun i => projLink (F.side m) (es i)) Xs
  obtain ⟨cr, Cr, -, -, hEr⟩ := hR.2.2.2.2.2.2.1 0 1 (fun _ => 0)
  have hsm := (hEr F m hm W).1
  have e1 : dirDeriv (fun B => F.Sbar m hm (expField (s • B))) A
      (Fin.cons (projLink (F.side m) e) fun i => projLink (F.side m) (es i)) Xs =
      ∑' fs : Lifts (F.side m) es, ∑' t, dirDeriv (F.sbarTerm m hm s t) (periodic (F.side m) A)
        (Fin.cons e fun i => (fs i).1) Xs := by
    rw [show (fun B => F.Sbar m hm (expField (s • B))) = fun B => remainderR F m hm W (κ • B) from
        funext fun B => sbar_eq F hm s B,
      dirDeriv_rescale (fun k A es Xs => (hS k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6))), h3,
      ← tsum_mul_left]
    refine tsum_congr fun fs => ?_
    rw [← (emb_inj F m).tsum_eq (Function.support_subset_iff'.2 fun i hi =>
      rem_zero F hm i hi _ _ Xs (Nat.succ_ne_zero j)), ← tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [show F.sbarTerm m hm s t = fun B => F.remTerm m hm 0 W (emb F m t) (κ • B) from
        funext fun B => sbarTerm_eq F hm s t B,
      dirDeriv_rescale (fun k A es Xs => (hsm _ k A es Xs).of_le (by exact_mod_cast (by omega : j + 1 ≤ 6)))]
    rfl
  rw [e1]
  exact (abs_lifts_sub_le hfam (mul_nonneg hC.le (Real.rpow_nonneg hβ.le _)) (sbar_dep hR F hm s) e hR0 hA hL hj es
    hes Xs hX).2

end YMFlow.M2.Proofs.OnEvent
