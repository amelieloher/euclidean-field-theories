module

public import YMFlow.M3.Proofs.Annulus.OnePiece

/-!
# l.annulus, helper: the pieces of a cubic graph and the whole graph (B:970-986)

Summing `OnePiece.piece_delta` over the shapes: each piece (`Reindex.piece`) is summable and equal to the sum over
the shapes of the leading integrals (`leadP`) up to `C R⁻¹(log R)³` (`piece_bound`); with `Reindex.xGraph_pieces`,
the cubic graph at `t²` is `Σ_{q,r,k} leadP` up to `C R⁻¹(log R)³` (`xGraph_bound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ} {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {X : Lie N} {χ : ℝ → ℝ}
  {ψ : ℝ → (Dir → ℝ) → ℝ} {G : ℝ → (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)} {F : LineDataD N}
  {Kψ Kg κ : ℝ} {m a : ℕ}

/-- The leading term of a piece: the sum over the shapes of the leading integrals. -/
def leadP (χ : ℝ → ℝ) (ψ : ℝ → (Dir → ℝ) → ℝ) (W : LocalTerms N c₀ Cj) (X : Lie N) (F : LineDataD N)
    (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) (R : ℝ) : ℝ :=
  if (k.1 : ℕ) + k.2.1 + k.2.2 = 2 then
    ∑ δ : D3 × D3, ∫ x, lead (gF χ ψ X (Fd F δ) q r k.2.2 R) x (Mo W X δ.1 q k.1) (Mo W X δ.2 r k.2.1)
  else 0

lemma piece_zero (W : LocalTerms N c₀ Cj) (X : Lie N) (ψ : (Dir → ℝ) → ℝ)
    (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3)
    (hk : ¬ (k.1 : ℕ) + k.2.1 + k.2.2 = 2) : piece W X ψ G q r k = 0 := by
  funext L; unfold piece; rw [if_neg hk]; rfl

/-- **A piece**: summable, and the sum over the shapes of the leading integrals up to `C R⁻¹(log R)³`. -/
theorem piece_bound (hχ : IsCutoff χ) {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W X c A)
    (hH : LineHyp χ X ψ G F Kψ Kg m a κ) (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      Summable (piece W X (ψ R) (G R) q r k) ∧
      |∑' L, piece W X (ψ R) (G R) q r k L - leadP χ ψ W X F q r k R| ≤ C * R⁻¹ * Real.log R ^ 3 := by
  by_cases hk : (k.1 : ℕ) + k.2.1 + k.2.2 = 2
  swap
  · refine ⟨0, le_rfl, fun R _ => ⟨?_, ?_⟩⟩
    · rw [piece_zero W X (ψ R) (G R) q r k hk]
      exact (summable_zero : Summable (0 : LCfg → ℝ))
    · rw [piece_zero W X (ψ R) (G R) q r k hk]
      simp only [leadP, if_neg hk, Pi.zero_apply, tsum_zero, sub_zero, abs_zero, zero_mul, le_refl]
  have hd := fun δ : D3 × D3 => piece_delta hχ hc hW hH q r δ k.1 k.2.1 k.2.2
  choose Cf hCf0 hCf using hd
  refine ⟨∑ δ, Cf δ, Finset.sum_nonneg fun δ _ => hCf0 δ, fun R hR => ?_⟩
  have hcomp : Summable (fun w : WCfg => piece W X (ψ R) (G R) q r k (cfgEquiv w)) := by
    have e : (fun w : WCfg => piece W X (ψ R) (G R) q r k (cfgEquiv w)) = fun w =>
        wgt W X w.1.1 q k.1 w.2.1.1 * wgt W X w.1.2 r k.2.1 w.2.1.2 * lineP X (ψ R) (G R) q r k.2.2 w :=
      funext fun w => piece_cfgOf W X (ψ R) (G R) q r k hk w
    rw [e]
    refine Summable.of_abs ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨fun δ => ?_, Summable.of_finite⟩)
    exact (hCf δ R hR).1
  have hp : Summable (piece W X (ψ R) (G R) q r k) := cfgEquiv.summable_iff.1 hcomp
  refine ⟨hp, ?_⟩
  rw [piece_tsum W X (ψ R) (G R) q r k hk hp]
  simp only [leadP, if_pos hk]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun δ _ => (hCf δ R hR).2)

/-- **The cubic graph** at the order `t²`: `Σ_p xSummand = Σ_{q,r,k} leadP + O(R⁻¹(log R)³)`, for summable
terms. -/
theorem xGraph_bound (hLF : M3.LineFrame.Stmt N) (hχ : IsCutoff χ) {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W X c A)
    (hH : LineHyp χ X ψ G F Kψ Kg m a κ) (hG : ∀ R, 32 ≤ R → ∀ x b, (G R x b).CommColourX X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R → Summable (xSummand W X (ψ R) (G R) 2) →
      |∑' p, xSummand W X (ψ R) (G R) 2 p -
        ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3, leadP χ ψ W X F q r k R| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  have hd := fun (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) => piece_bound hχ hc hW hH q r k
  choose Cf hCf0 hCf using hd
  refine ⟨∑ q, ∑ r, ∑ k, Cf q r k, Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ =>
    Finset.sum_nonneg fun k _ => hCf0 q r k, fun R hR hs => ?_⟩
  rw [xGraph_pieces hLF W X (ψ R) (G R) (hG R hR) hs fun q r k => (hCf q r k R hR).1]
  simp only [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hCf q r k R hR).2)

end YMFlow.M3.Proofs.Annulus
