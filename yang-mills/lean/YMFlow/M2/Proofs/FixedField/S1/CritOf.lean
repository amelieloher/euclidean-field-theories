module

public import YMFlow.M2.Proofs.FixedField.S1.Sigma

/-!
# l.fixedfield: the torus clauses `CritT` from `CritField.Body`, for a chosen critical point
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.SUChart (absSU_one)

namespace YMFlow.M2.Proofs.FixedField.S1

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

open Classical in
/-- The critical point chosen on a torus (`1` outside the coarse ball). -/
def ustarT (K : Construction N ε) (W0 : LocalAction N c Cj) (r r' : ℝ) (Lc : ℕ+)
    (hT : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U)
    (V : Field (Torus Lc) (SU N)) : Field (Torus (K.fineSide Lc)) (SU N) :=
  if h : ∀ f, absSU (V f) ≤ r' then (hT V h).choose else 1

theorem critT_of_body {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hB : CritField.Body K W0 r r') :
    ∃ cH : ℝ, 0 < cH ∧ ∀ Lc : ℕ+, ∃ Ustar, CritT K W0 Lc r r' cH Ustar := by
  obtain ⟨cH, hcH, -, -, hT, -⟩ := hB
  refine ⟨cH, hcH, fun Lc => ?_⟩
  obtain ⟨h1, h2⟩ := hT Lc (K.fineSide Lc) rfl
  have hex : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      ∃ U : Field (Torus (K.fineSide Lc)) (SU N), IsCriticalT K W0 r V U := fun V hV => (h1 V hV).1.exists
  have hcrit : ∀ V : Field (Torus Lc) (SU N), (∀ f, absSU (V f) ≤ r') →
      IsCriticalT K W0 r V (ustarT K W0 r r' Lc hex V) := fun V hV => by
    rw [ustarT, dif_pos hV]; exact (hex V hV).choose_spec
  have hN : N ≠ 0 := by have := K.two_le_N; omega
  refine ⟨ustarT K W0 r r' Lc hex, hcrit, fun V hV e => (h1 V hV).2.1 _ (hcrit V hV) e,
    fun V hV U hU => (h1 V hV).2.2.1 U hU, fun V hV A₀ h0 h2r => (h1 V hV).2.2.2 A₀ h0 h2r, fun e α j => ?_⟩
  exact h2 _ hcrit 1 (fun f => by rw [Pi.one_apply, absSU_one hN]; exact hr') e α j

end YMFlow.M2.Proofs.FixedField.S1
