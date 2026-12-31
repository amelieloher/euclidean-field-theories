module

public import YMFlow.M3.Proofs.TwoVertices.PartII2

/-!
# l.twovertices, helper: uniform constants of the representations and of the leads
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.TwoVertices

open YMFlow YMFlow.M3

variable {N : ℕ} {b : ℕ}

theorem annB_up {F : (Dir → ℝ) → ℝ} {R M M' S C C' Y : ℝ} (hR : 2 ≤ R)
    (h : AnnB F R (M * S * (1 + Real.log R) ^ C * Y)) (hM : M ≤ M') (hC : C ≤ C') (hS : 0 ≤ S) (hY : 0 ≤ Y)
    (hM0 : 0 ≤ M) : AnnB F R (M' * S * (1 + Real.log R) ^ C' * Y) := by
  refine h.mono (by linarith) ?_
  have hl := logpow_mono (R := R) hR hC
  have hl0 := logpow_nonneg R C hR
  have hMS : 0 ≤ M' * S := mul_nonneg (hM0.trans hM) hS
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hM hS) hl hl0 hMS) hY

/-- The representations of `L_a - G_a` of the sizes `S_a R^{-k}`. -/
theorem repK (hb : 1 ≤ b) (X : Lie N) {F : Fin 3 → ℝ → TKer N JSite JSite} {Sz : Fin 3 → ℝ → ℝ} (k : ℕ)
    (hF : ∀ a, TKer.HasSize X (jointSiteSites b) (jointSiteSites b) (sType b) (sType b) (F a)
      (fun R => Sz a R * R⁻¹ ^ k)) :
    ∃ (Fn : Fin 3 → TwoVertices.STyp → TwoVertices.STyp → LieIdx N → LieIdx N → ℝ → Fin 3 → (Dir → ℝ) → ℝ)
      (M C : ℝ), 0 ≤ M ∧ 0 ≤ C ∧
      (∀ a, ∀ R : ℝ, 2 ≤ R → ∀ (j : Fin 3) s s' α β,
        R / 4 ≤ enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') →
        enorm4 ((jointSiteSites b).pos s - (jointSiteSites b).pos s') ≤ 4 * R →
        taylorCoeff j (fun t => (F a R).frame X (jointSiteSites b) (jointSiteSites b) t s s' α β) =
          Fn a (sType b s) (sType b s') α β R j ((jointSiteSites b).pos s - (jointSiteSites b).pos s')) ∧
      ∀ a, ∀ R : ℝ, 2 ≤ R → ∀ (s s' : JSite) (α β : LieIdx N) (j : ℕ), j ≤ 2 →
        AnnB (Fn a (sType b s) (sType b s') α β R (f3 j)) R
          (M * Sz a R * (1 + Real.log R) ^ C * (R⁻¹ ^ k * (R ^ 2) ^ j)) := by
  obtain ⟨Fn, M, C, hM, hC, hrep, hann⟩ := rep_unif3 hb X hF
  exact ⟨Fn, M, C, hM, hC, hrep, fun a R hR s s' α β j hj =>
    (hann a R hR s s' α β j hj).mono (by linarith) (le_of_eq (by ring))⟩

/-- The leads of (ii) with common constants. -/
theorem leadII_unif (hb : 1 ≤ b) {Sz : Fin 3 → ℝ → ℝ} (hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R)
    {f : Fin 3 → Option Dir → ℝ → Fin 3 → TwoVertices.STyp → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hf : ∀ a o τ α β, HasSizeFun (fun R j => f a o R j τ α β) (Sz a)) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ a o (s : JSite) (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f a o R (f3 j) (sType b s) γ β) R (M * Sz a R * (1 + Real.log R) ^ C * (R ^ 2) ^ j) := by
  obtain ⟨M, C, hM, hC, h⟩ := lead_unif_gen
    (s := fun _ => (Set.univ : Set (Option Dir)) ×ˢ (Set.range (sType b) ×ˢ
      (Set.univ : Set (LieIdx N × LieIdx N))))
    (F := fun a (i : Option Dir × TwoVertices.STyp × LieIdx N × LieIdx N) R j =>
      f a i.1 R j i.2.1 i.2.2.1 i.2.2.2)
    (fun _ => Set.finite_univ.prod ((sType_finite hb).prod Set.finite_univ)) hSz
    (fun a i _ => hf a _ _ _ _)
  exact ⟨M, C, hM, hC, fun R hR a o s γ β j hj =>
    h R hR a (o, sType b s, γ, β) ⟨Set.mem_univ _, ⟨s, rfl⟩, Set.mem_univ _⟩ j hj⟩

/-- The leads of (iii) with common constants. -/
theorem leadIII_unif {Sz : Fin 3 → ℝ → ℝ} (hSz : ∀ a R, 2 ≤ R → 0 ≤ Sz a R)
    {f : Fin 3 → Option Dir → Option Dir → ℝ → Fin 3 → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ}
    (hf : ∀ a o o' α β, HasSizeFun (fun R j => f a o o' R j α β) (Sz a)) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → ∀ a o o' (γ β : LieIdx N) (j : ℕ), j ≤ 2 →
      AnnB (f a o o' R (f3 j) γ β) R (M * Sz a R * (1 + Real.log R) ^ C * (R ^ 2) ^ j) := by
  obtain ⟨M, C, hM, hC, h⟩ := lead_unif_gen
    (s := fun _ => (Set.univ : Set (Option Dir × Option Dir × LieIdx N × LieIdx N)))
    (F := fun a (i : Option Dir × Option Dir × LieIdx N × LieIdx N) R j => f a i.1 i.2.1 R j i.2.2.1 i.2.2.2)
    (fun _ => Set.finite_univ) hSz (fun a i _ => hf a _ _ _ _)
  exact ⟨M, C, hM, hC, fun R hR a o o' γ β j hj => h R hR a (o, o', γ, β) (Set.mem_univ _) j hj⟩

end YMFlow.M3.Proofs.TwoVertices
