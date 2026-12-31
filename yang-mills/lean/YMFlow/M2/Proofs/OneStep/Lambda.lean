module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.Laplace.Laplace07
public import YMFlow.M2.Proofs.OneStep.Maxwell

/-!
# p.onestep, Step 2: the Maxwell coefficient of `D²G(0)` is `λ_m`

Step 2 of the proof of p.onestep (09:473-487). With `s = β_m^{-1/2}` and
`β' = β_m + Σ_{h=1}^q a_{m,h} β_m^{1-h}`, the function
`G(B) = S̄_{m+1}(exp(sB)) - Σ_h (β')^{1-h} W_{m+1,h}(exp(sB))` has at the flat field the second derivative
`s² (D²S̄_{m+1}(0) - Σ_h (β')^{1-h} D²W_{m+1,h}(1))`. Its scalar kernel `kG` (below) has the Maxwell coefficient
`s² (β_{m+1} - β') = λ_m`: the Maxwell coefficient of `S̄_{m+1}` is `β_{m+1}` (l.torusmoment), that of `W_{m+1,0}`
is one and that of `W_{m+1,h}`, `h ≥ 1`, is zero (p.perturbative (ii)). Here we read the Maxwell coefficient of
the kernel directly, as in 09:484, instead of the Maxwell coefficient of the remainder `𝓡_{m+1}` (the two
agree by (e.gsplit)). With `Maxwell.lean`, `|λ_m|` is at most half the second moment of `kG`.
-/

public section

namespace YMFlow.M2.Proofs.OneStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ}

/-- `β' = β_m + Σ_{h=1}^q a_{m,h} β_m^{1-h}` (09:467). -/
@[expose] noncomputable def betaP (F : Flow K) (a : ℕ → ℕ → ℝ) (m : ℕ) : ℝ :=
  F.βs m + ∑ h ∈ Finset.Icc 1 q, a m h * F.βs m ^ ((1 : ℝ) - h)

/-- The scalar kernel of the second derivative of `G` at the flat field (09:475, 09:484):
`β_m⁻¹ (K_{S̄_{m+1}} - Σ_h (β')^{1-h} K_{W_{m+1,h}})`. -/
@[expose] noncomputable def kG (Fd : PertFlow K q) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) : Kern :=
  (F.βs m)⁻¹ • (TorusMoment.sbarKernel F (m + 1) hm1 -
    ∑ h : Fin (q + 1), (betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h)) • (Fd.W (m + 1) h).kernel)

/-- `λ_m = (β_{m+1} - β')/β_m` ((e.lambdam)). -/
theorem lambdaSeq_eq (F : Flow K) (a : ℕ → ℕ → ℝ) (m : ℕ) :
    F.lambdaSeq q a m = (F.βs m)⁻¹ * (F.βs (m + 1) - betaP (q := q) F a m) := by
  unfold Flow.lambdaSeq betaP
  rw [div_eq_inv_mul]
  ring

/-- **The Maxwell coefficient of `D²G(0)` is `λ_m`** (09:484). -/
theorem kG_hasMaxwell (hTM : TorusMoment.Stmt N ε K) (Fd : PertFlow K q) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) : (kG Fd F m hm1).HasMaxwell (F.lambdaSeq q Fd.a m) := by
  obtain ⟨_, _, _, _, _, _, _, hS⟩ := hTM
  have hSb := (hS F (m + 1) hm1).2.2.2.2.2
  have hii := Fd.isFlow.2.2.2.1 (m + 1)
  have hW : ∀ h : Fin (q + 1), (Fd.W (m + 1) h).kernel.HasMaxwell (if (h : ℕ) = 0 then 1 else 0) := by
    intro h
    by_cases h0 : (h : ℕ) = 0
    · rw [if_pos h0]
      have : h = 0 := Fin.ext h0
      subst this
      exact hii.2.1
    · rw [if_neg h0]
      exact hii.2.2 h h0
  have hsum := YMFlow.Lib.Laplace.hasMaxwell_sum Finset.univ
    (fun h : Fin (q + 1) => betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h))
    (fun h => (Fd.W (m + 1) h).kernel) (fun h : Fin (q + 1) => if (h : ℕ) = 0 then (1 : ℝ) else 0)
    (fun h _ => hW h)
  have h2 := YMFlow.Lib.Laplace.hasMaxwell_smul (F.βs m)⁻¹ (YMFlow.Lib.Laplace.hasMaxwell_sub hSb hsum)
  have hval : ∑ h : Fin (q + 1), betaP (q := q) F Fd.a m ^ ((1 : ℝ) - h) *
      (if (h : ℕ) = 0 then (1 : ℝ) else 0) = betaP (q := q) F Fd.a m := by
    rw [Finset.sum_eq_single (0 : Fin (q + 1))]
    · simp
    · intro h _ hh
      have : (h : ℕ) ≠ 0 := fun e => hh (Fin.ext e)
      simp [this]
    · simp
  rw [hval, ← lambdaSeq_eq] at h2
  exact h2

/-- **The bound for `λ_m` by the second moment of `D²G(0)`** (09:486, first inequality): for `i ≠ j`,
`|λ_m| ≤ ½ Σ_z |kG((0,i),(z,i))| z_j²`, when the moment converges. -/
theorem abs_lambda_le (hTM : TorusMoment.Stmt N ε K) (Fd : PertFlow K q) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) {i j : Dir} (hij : i ≠ j)
    (hs : Summable fun z : Pt ℤ => |kG Fd F m hm1 (0, i) (z, i)| * (z j : ℝ) ^ 2) :
    |F.lambdaSeq q Fd.a m| ≤ (∑' z : Pt ℤ, |kG Fd F m hm1 (0, i) (z, i)| * (z j : ℝ) ^ 2) / 2 :=
  abs_le_of_hasMaxwell (kG_hasMaxwell hTM Fd F m hm1) hij hs

end YMFlow.M2.Proofs.OneStep
