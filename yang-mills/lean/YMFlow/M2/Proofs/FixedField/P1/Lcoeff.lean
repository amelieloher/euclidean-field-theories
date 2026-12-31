module

public import YMFlow.M2.Proofs.FixedField.P1.Dd
public import YMFlow.M2.Proofs.FixedField.S2.InsC1
public import YMFlow.Lib.Misc.PD1
public import YMFlow.Lib.Taylor.Taylor23
public import YMFlow.Lib.Taylor.Taylor28

/-!
# l.fixedfield (i), helper: `[t²] ℓ(U^{(t)}) = ½ [t²] Tr log 𝒞⁻¹`

`ℓ(V) = -½ Σ_a L(V)(p_a, p_a)`, the trace of `log 𝒞(V)` over the free coordinates `p_a = FI(0, a)` of the coarse cell
`0` (`ellF`). For a critical family on `ℤ⁴`, `B ↦ ℓ(e^B)` is smooth along the slices, its derivatives are the sums of
those of the entries (`dirDeriv_ellB`), and its insertion of `A^{(1)}` at order two is `½ (CinvOp).trLog 2`
(`taylorInsert_ell`): x.taylorrules (a) for the summability, l.criticalfield (iii) for each entry.
-/

@[expose] public section

noncomputable section

open scoped Topology
open Filter

namespace YMFlow.M2.Proofs.FixedField.P1

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- `ℓ(V) = -½ Σ_a L(V)(p_a, p_a)` on the coarse cell `0`. -/
def ellF {K : Construction N ε} (FI : S2.FreeIx K.b N)
    (Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ) (V : Field ℤ (SU N)) : ℝ :=
  -(1 / 2) * ∑ a : FreeIdx K.b N, Lst V (FI.e (0, a)) (FI.e (0, a))

variable {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ}
  {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}

/-- The entries of `log 𝒞` have decaying coefficients at `V = 1`, anchored at their cell. -/
theorem hasDecay_Lst (hr' : 0 < r') (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (p : FreeLinkZ K.b N) :
    HasDecayCoeffs (coarseChart (fun V => Lst V p p) 1) (cellZ K.b p.1.1.1) := by
  intro n
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hBZ n
  have h := ((hB Ustar Cst Lst hfam 1 (YMFlow.Lib.Taylor.abs_one_lt K hr')).2 p p).2.2
  exact ⟨c₁ / 2, _, half_pos hc₁, YMFlow.Lib.Misc.coeff_two_one hc₁.le h⟩

theorem smooth_Lst (hr' : 0 < r') (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (p : FreeLinkZ K.b N) (j : ℕ) :
    SmoothSlicesAt j (coarseChart (fun V => Lst V p p) 1) 0 := by
  obtain ⟨_, _, _, h⟩ := hasDecay_Lst hr' hBZ hfam p j
  exact h.1

theorem ellB_eq (FI : S2.FreeIx K.b N) :
    coarseChart (ellF FI Lst) 1 =
      fun B => -(1 / 2) * ∑ a : FreeIdx K.b N, coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1 B :=
  rfl

theorem smooth_ellB (hr' : 0 < r') (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N) (j : ℕ) :
    SmoothSlicesAt j (coarseChart (ellF FI Lst) 1) 0 := by
  rw [ellB_eq]
  exact smoothSlicesAt_const_mul _ (smoothSlicesAt_sum _ fun a _ => smooth_Lst hr' hBZ hfam _ j)

theorem dirDeriv_ellB (hr' : 0 < r') (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N) {k : ℕ} (fs : Fin k → Link ℤ)
    (Ys : Fin k → Lie N) :
    dirDeriv (coarseChart (ellF FI Lst) 1) 0 fs Ys =
      -(1 / 2) * ∑ a : FreeIdx K.b N, dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 fs Ys := by
  rw [ellB_eq, dirDeriv_const_mul (smoothSlicesAt_sum _ fun a _ => smooth_Lst hr' hBZ hfam _ k),
    dirDeriv_sum _ (fun a _ => smooth_Lst hr' hBZ hfam _ k)]

/-- **`[t²]ℓ(U^{(t)}) = ½ (CinvOp).trLog 2`**. -/
theorem taylorInsert_ell (hTA : TaylorRules.PartA N) (hr' : 0 < r')
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (FI : S2.FreeIx K.b N) (X : Lie N) (hX : ‖X‖ = 1)
    (hIII : ∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
        taylorInsert (coarseChart (fun V => Lst V p p') 1) (magA1 X) n = -((CinvOp K W0 X).logT n y y' a a')) :
    taylorInsert (coarseChart (ellF FI Lst) 1) (magA1 X) 2 = 1 / 2 * (CinvOp K W0 X).trLog 2 := by
  have hgrow : GrowsPoly (magA1 X) := ⟨1, 1, YMFlow.Lib.Taylor.norm_magA1_le_CriticalField X hX⟩
  have hs : ∀ a : FreeIdx K.b N, Summable fun fs : Fin 2 → Link ℤ =>
      dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 fs fun i => magA1 X (fs i) :=
    fun a => (hTA _ _ (hasDecay_Lst hr' hBZ hfam _) _ hgrow 2).of_abs
  unfold taylorInsert
  simp_rw [dirDeriv_ellB hr' hBZ hfam FI]
  rw [tsum_mul_left, Summable.tsum_finsetSum fun a _ => hs a, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ a : FreeIdx K.b N,
      ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * ∑' fs : Fin 2 → Link ℤ,
        dirDeriv (coarseChart (fun V => Lst V (FI.e (0, a)) (FI.e (0, a))) 1) 0 fs (fun i => magA1 X (fs i)) =
        -((CinvOp K W0 X).logT 2 0 0 a a) := fun a =>
    hIII (FI.e (0, a)) (FI.e (0, a)) 0 0 a a (FI.link 0 a) (FI.link 0 a) 2
  simp_rw [mul_left_comm _ (-(1 / 2) : ℝ), h1]
  simp only [TKernel.trLog, TKernel.Tr, Matrix.trace, Matrix.diag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end YMFlow.M2.Proofs.FixedField.P1
