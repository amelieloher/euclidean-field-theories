module

public import YMFlow.M2.Proofs.FixedField.S2.InsC2

/-!
# l.fixedfield, helper: `ins(𝒞) = Cop` (step (a) of PartII)

`insC` is a kernel (`insC_isKernel`: two anchors give `e^{-c|y-y'|/2}`, the insertion bound `abs_insert_le` the
polynomial factor). `CinvOp` is covariant with a symbol `≥ c₀ > 0` at `t = 0` (x.covops), so l.covariant (iii)
gives `CinvOp · Cop = 1`, and l.covariant `Part0` the associativity:
`insC = insC · (CinvOp · Cop) = (insC · CinvOp) · Cop = Cop` (`insC_eq_cop`).
-/

@[expose] public section

noncomputable section

open scoped Topology ComplexOrder
open Filter Set

open YMFlow.Lib.Taylor (abs_insert_le abs_one_lt norm_magA1_le_CriticalField)

namespace YMFlow.M2.Proofs.FixedField.S2

open YMFlow

variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

theorem one_mul_tk {ι ι' : Type} [Fintype ι] [DecidableEq ι] (O : TKernel ι ι') : TKernel.one.mul O = O := by
  funext n y y''
  unfold TKernel.mul KernelM.comp
  have h : ∀ a b : Fin 3, (∑' y', TKernel.one a y y' * O b y' y'') = if a = 0 then O b y y'' else 0 := by
    intro a b
    rw [tsum_eq_single y fun y' h => by simp [TKernel.one, Ne.symm h]]
    by_cases ha : a = 0 <;> simp [TKernel.one, ha]
  simp only [h]
  fin_cases n <;> simp [Fin.sum_univ_three]

theorem mul_one_tk {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] (O : TKernel ι ι') : O.mul TKernel.one = O := by
  funext n y y''
  unfold TKernel.mul KernelM.comp
  have h : ∀ a b : Fin 3, (∑' y', O a y y' * TKernel.one b y' y'') = if b = 0 then O a y y'' else 0 := by
    intro a b
    rw [tsum_eq_single y'' fun y' h => by simp [TKernel.one, h]]
    by_cases hb : b = 0 <;> simp [TKernel.one, hb]
  simp only [h]
  fin_cases n <;> simp [Fin.sum_univ_three]

/-- **`insC` is a kernel.** -/
theorem insC_isKernel {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (FI : FreeIx K.b N)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1)
    (hTwo : ∀ {G : Field ℤ (Lie N) → ℝ} {B₀ : Field ℤ (Lie N)} {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}, 0 ≤ c →
      CoeffBound G B₀ ![x, x'] n c C → CoeffBound G B₀ ![x] n (c / 2) (C * Real.exp (-(c / 2 * pdist x x'))))
    (n : Fin 3) : (insC FI Cst X n).IsKernel := by
  obtain ⟨c₁, C₁, hc₁, hB⟩ := hBZ n
  obtain ⟨M, hM0, hM⟩ := abs_insert_le (N := N) (half_pos hc₁) n 1
  refine ⟨c₁ / 2, |C₁| * M + n + 1, half_pos hc₁, fun y y' i j => ?_⟩
  have h2 := ((hB Ustar Cst Lst hfam 1 (abs_one_lt K hr')).2 (FI.e (y, i)) (FI.e (y', j))).2.1
  rw [FI.cell, FI.cell] at h2
  have h1 := hM (hTwo hc₁.le h2) zero_le_one (norm_magA1_le_CriticalField X hX)
  simp only [insC]
  refine h1.trans ?_
  set D : ℝ := 1 + (pdist y 0 : ℝ) + pdist y' 0
  have hD1 : 1 ≤ D := by simp only [D]; linarith [(Nat.cast_nonneg (pdist y 0) : (0 : ℝ) ≤ _),
    (Nat.cast_nonneg (pdist y' 0) : (0 : ℝ) ≤ _)]
  have hy : (1 + (pdist y 0 : ℝ)) ^ (1 * (n : ℕ)) ≤ D ^ (|C₁| * M + n + 1) := by
    rw [one_mul]
    calc (1 + (pdist y 0 : ℝ)) ^ (n : ℕ) ≤ D ^ (n : ℕ) :=
          pow_le_pow_left₀ (by positivity) (by simp only [D]; linarith [(Nat.cast_nonneg (pdist y' 0) : (0 : ℝ) ≤ _)]) _
      _ = D ^ ((n : ℕ) : ℝ) := (Real.rpow_natCast D n).symm
      _ ≤ D ^ (|C₁| * M + n + 1) := Real.rpow_le_rpow_of_exponent_le hD1 (by
          have : 0 ≤ |C₁| * M := mul_nonneg (abs_nonneg _) hM0
          linarith)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), one_pow, mul_one]
  have hE : 0 < Real.exp (-(c₁ / 2 * (pdist y y' : ℝ))) := Real.exp_pos _
  have hCM : |C₁| * M ≤ |C₁| * M + n + 1 := by linarith [(Nat.cast_nonneg (n : ℕ) : (0 : ℝ) ≤ _)]
  have hP : 0 ≤ (1 + (pdist y 0 : ℝ)) ^ (1 * (n : ℕ)) := by positivity
  calc |C₁| * Real.exp (-(c₁ / 2 * (pdist y y' : ℝ))) * M * (1 + (pdist y 0 : ℝ)) ^ (1 * (n : ℕ))
      = (|C₁| * M) * (1 + (pdist y 0 : ℝ)) ^ (1 * (n : ℕ)) * Real.exp (-(c₁ / 2 * (pdist y y' : ℝ))) := by ring
    _ ≤ (|C₁| * M + n + 1) * D ^ (|C₁| * M + n + 1) * Real.exp (-(c₁ / 2 * (pdist y y' : ℝ))) := by
        gcongr

/-- **`ins(𝒞) = Cop`** (step (a)). -/
theorem insC_eq_cop {K : Construction N ε} {W0 : LocalAction N c Cj} {r r' : ℝ} (hr' : 0 < r')
    (hTC : TaylorRules.PartC N) (FI : FreeIx K.b N)
    (hBZ : ∀ n : ℕ, ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ CritCoeff.BoundZ K W0 r r' n c₁ C₁)
    {Ustar : Field ℤ (SU N) → Field ℤ (SU N)} {Cst Lst : Field ℤ (SU N) → FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ}
    (hfam : IsCritFamZ K W0 r r' Ustar Cst Lst) (X : Lie N) (hX : ‖X‖ = 1)
    (hIII : ∀ (p p' : FreeLinkZ K.b N) (y y' : Pt ℤ) (a a' : FreeIdx K.b N),
      p.1 = (a.1.link y, a.1.2.2) → p'.1 = (a'.1.link y', a'.1.2.2) → ∀ n : Fin 3,
        taylorInsert (coarseChart (fun V => critHessZ K W0 V (Ustar V) p p') 1) (magA1 X) n =
          CinvOp K W0 X n y y' a a')
    (hTwo : ∀ {G : Field ℤ (Lie N) → ℝ} {B₀ : Field ℤ (Lie N)} {x x' : Pt ℤ} {n : ℕ} {c C : ℝ}, 0 ≤ c →
      CoeffBound G B₀ ![x, x'] n c C → CoeffBound G B₀ ![x] n (c / 2) (C * Real.exp (-(c / 2 * pdist x x'))))
    (hP0 : Covariant.Part0) (hP3 : Covariant.Part3)
    (hadF : (adFree X K.b).transpose = -adFree X K.b)
    (hcov : IsCov (adFree X K.b) (adFree X K.b) (CinvOp K W0 X))
    (hsym : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ Pz, (CinvOp K W0 X).IsCovariantWith (adFree X K.b) (adFree X K.b) Pz →
      ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosSemidef) :
    insC FI Cst X = Cop K W0 X := by
  obtain ⟨Oz, hOz⟩ := hcov
  obtain ⟨c₀, hc₀, hpsd⟩ := hsym
  have hunit : ∀ k, IsUnit (tSymbol Oz 0 k) := fun k => by
    have h2 : ((c₀ : ℂ) • (1 : Matrix (FreeIdx K.b N) (FreeIdx K.b N) ℂ)).PosDef :=
      Matrix.PosDef.one.smul (Complex.zero_lt_real.2 hc₀)
    have h3 := Matrix.PosDef.posSemidef_add (hpsd Oz hOz k) h2
    rw [sub_add_cancel] at h3
    exact h3.isUnit
  obtain ⟨⟨Iz, hIz⟩, hMI, -⟩ := hP3.2.1 _ (adFree X K.b) hadF _ Oz hOz hunit
  have hkM := (hP0.2 _ _ _ _ _ Oz hOz).1
  have hkI := (hP0.2 _ _ _ _ _ Iz hIz).1
  have hkE := insC_isKernel hr' FI hBZ hfam X hX hTwo
  have hassoc := (hP0.1 _ _ _ _ (insC FI Cst X) (CinvOp K W0 X) (CinvOp K W0 X).inv hkE hkM hkI).1
  rw [insC_mul_cinv hr' hTC FI hBZ hfam X hX hIII, one_mul_tk, hMI, mul_one_tk] at hassoc
  exact hassoc.symm

end YMFlow.M2.Proofs.FixedField.S2
