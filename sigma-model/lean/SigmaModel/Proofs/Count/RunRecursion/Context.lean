module

public import SigmaModel.Proofs.Count.RunRecursion.Step
public import SigmaModel.Proofs.Count.FoldedInput.Proof

/-! # Common bulk invariant for CountRunRecursion (L6944, L7060, L7094–L7099). -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace SigmaModel.CountRunRecursionAux

structure RunContext (n : ℕ) where
  s : StepScales n
  φ : ℝ → ℝ
  g : CountGridKind
  kind : g = .plus ∨ g = .minus
  Cl : StepClass
  T : CountTower
  regular : T.IsRegular g φ n s.L Cl
  hn : 3 ≤ n
  hL : 2 ≤ s.L
  hH : 1 < s.H
  hCl : Cl.IsValid
  σ : ℕ → ℕ → ℝ
  C : ℝ
  C₀ : ℝ
  coeff : ∀ i, CoefBound (T.formal.poly i) σ C
  β : ℝ
  b : ℕ → ℝ
  Y : ℕ → BulkPart ℝ n
  range : ∀ i ≤ s.N, s.InRange i (b i)
  prefixes : ∀ i ≤ s.N, (T.rules Cl).HasPrefix s C β b Y i
  all : CountUpdateAll n
  W : ℝ
  Kc : ℝ
  e : Amb n
  v : Amb n
  frame : IsFrame e v
  uses : all.UsesRestoration frame
  restores : ∀ (i : ℕ), 0 < i → i < s.N →
    ∀ (G G' : Type) [AddCommGroup G] [AddCommGroup G'] [Fintype G] [Fintype G']
      (U : Periods G) (U' : Periods G') (w w' : ℝ),
      U.IsCoarse (ordinaryGrid φ s.L) U' → U.Long w → U'.Long w' →
      (s.L : ℝ) * w' ≤ w → C₀ * s.M i ≤ w → C₀ * s.M (i + 1) ≤ w' →
      (all G G').IsRestored (T.stepData Cl s i (b i) W Kc) U U'
        (T.formal.poly (i + 1)) s 2 w w'

namespace RunContext

variable {n : ℕ} (F : RunContext n)

noncomputable abbrev K := F.T.rules F.Cl

noncomputable abbrev stepData (i : ℕ) := F.T.stepData F.Cl F.s i (F.b i) F.W F.Kc

theorem sym : F.T.formal.sym = turnCodes := by
  rw [F.regular.2.2.1]
  rcases F.kind with h | h <;> rw [h] <;> rfl

theorem grid (i : ℕ) (hi : 0 < i) : F.K.grid i = ordinaryGrid F.φ F.s.L := by
  change F.T.formal.grid i = _
  rw [F.regular.2.1]
  cases i with
  | zero => omega
  | succ i => rcases F.kind with h | h <;> rw [h] <;> rfl

theorem lawful (i : ℕ) (hi : 0 < i) : (ordinaryGrid F.φ F.s.L).IsLawful := by
  have h := (F.regular.2.2.2.adapted i).regular.grid.lawful
  change (F.K.grid i).IsLawful at h
  rw [F.grid i hi] at h
  exact h

theorem height (i : ℕ) : 1 < F.s.h i := by
  have hγ : 0 ≤ stiffGamma n F.s.L := by
    unfold stiffGamma
    have hn : (3 : ℝ) ≤ n := by exact_mod_cast F.hn
    have hL : (1 : ℝ) ≤ F.s.L := by exact_mod_cast (show 1 ≤ F.s.L by have := F.hL; omega)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_nonneg hL)) (by positivity)
  unfold StepScales.h stepH
  linarith [mul_nonneg hγ (Nat.cast_nonneg (α := ℝ) (F.s.N - i)), F.hH]

theorem u_pos (i : ℕ) : 0 < F.s.u i := by
  change 0 < Real.log (F.s.h i) ^ F.s.P / Real.sqrt (F.s.h i)
  have h := Real.log_pos (F.height i)
  have hp : 0 < F.s.h i := by linarith [F.height i]
  positivity

theorem δ_pos (i : ℕ) : 0 < F.s.δ i := by
  change 0 < Real.log (F.s.h i) ^ F.s.D / (F.s.h i) ^ 3
  have h := Real.log_pos (F.height i)
  have hp : 0 < F.s.h i := by linarith [F.height i]
  positivity

theorem ω_pos (i : ℕ) : 0 < F.s.ω i := Real.exp_pos _

theorem b_pos (i : ℕ) (hi : i ≤ F.s.N) : 0 < F.b i :=
  lt_of_lt_of_le (by linarith [F.height i]) (F.range i hi).1

structure ChainPrefix (X : TorusChain) (w : ℕ → ℝ) (i : ℕ) : Prop where
  valid : X.IsAdmitted F.K.grid F.s F.C i
  long : ∀ k, 0 < k → k ≤ i → (X.per k).Long (w k)
  min : ∀ k, 0 < k → k ≤ i → 3 ≤ w k
  margin : ∀ k, 0 < k → k ≤ i → F.C₀ * F.s.M k ≤ w k
  ratio : ∀ k, 0 < k → k < i → (F.s.L : ℝ) * w (k + 1) ≤ w k

theorem ChainPrefix.mono {X : TorusChain} {w : ℕ → ℝ} {i j : ℕ}
    (h : F.ChainPrefix X w j) (hi : i ≤ j) : F.ChainPrefix X w i :=
  ⟨h.valid.mono hi, fun k hk hk' => h.long k hk (hk'.trans hi),
    fun k hk hk' => h.min k hk (hk'.trans hi), fun k hk hk' => h.margin k hk (hk'.trans hi),
    fun k hk hk' => h.ratio k hk (hk'.trans_le hi)⟩

noncomputable def update (X : TorusChain) (i : ℕ) (a : CountRemainder n (X.Grp i)) :
    CountStepResult n (X.Grp (i + 1)) :=
  F.all _ _ (F.stepData i) (X.per i) (X.per (i + 1)) a

def Observed (X : TorusChain) (i : ℕ) (a : CountRemainder n (X.Grp i)) : Prop :=
  ∀ q, ((X.observed F.K.grid F.b (X.gibbs F.β) i q : ℝ) : ℂ) =
    (Real.exp ((F.Y i).vol * Fintype.card (X.Grp i)) : ℂ) *
      a.density (X.per i) F.K i (F.b i) (F.s.u i) q

structure State (X : TorusChain) (w : ℕ → ℝ) (i : ℕ)
    (a : (k : ℕ) → CountRemainder n (X.Grp k)) (D : BulkPart ℂ n) : Prop where
  bulk : (a i).bulk = D
  real : ∀ k, 0 < k → k ≤ i → (a k).IsReal
  valid : ∀ k, 0 < k → k ≤ i → (a k).Admitted (X.per k) F.T.formal.sym F.s k 8 64 2 (w k)
  observed : ∀ k, 0 < k → k ≤ i → F.Observed X k (a k)
  step : ∀ k, 0 < k → k < i →
    a (k + 1) = (F.update X k (a k)).remainder ∧
      (F.update X k (a k)).strength = (F.b (k + 1) : ℂ)

theorem first_state {X : TorusChain} {w : ℕ → ℝ} (hX : F.ChainPrefix X w 1) :
    ∃ a e, F.State X w 1 a e ∧
      e = ⟨0, fun o P E q => ((F.Y 1).smooth o P E q : ℂ),
        fun P E q => ((F.Y 1).cover P E q : ℂ)⟩ := by
  classical
  have h1 := F.prefixes 1 hX.valid.le
  obtain ⟨a, hr, ha, hs, hc, ho⟩ := CountFoldedInput.proof (X.per 1) F.K F.s 1
    (F.b 1) (w 1) (F.δ_pos 1) (F.ω_pos 1) (hX.min 1 (by decide) le_rfl)
    (hX.long 1 (by decide) le_rfl) (F.Y 1) _ (h1.1 1 le_rfl)
    (h1.2 X hX.valid 1 le_rfl (w 1) (hX.long 1 (by decide) le_rfl))
  let f (k : ℕ) : CountRemainder n (X.Grp k) :=
    if h : k = 1 then h.symm ▸ a else ⟨0,0,0,0,0,0⟩
  have hf : f 1 = a := by simp [f]
  refine ⟨f, a.bulk, ⟨by rw [hf], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro k hk hk'
    have : k = 1 := by omega
    subst k
    simpa only [hf] using hr
  · intro k hk hk'
    have : k = 1 := by omega
    subst k
    rw [hf]
    exact ha
  · intro k hk hk'
    have : k = 1 := by omega
    subst k
    simpa only [Observed, hf] using ho
  · intro k hk hk'
    omega
  · unfold CountRemainder.bulk
    congr 1
    · funext o P E q
      exact hs o P E q
    · funext P E q
      exact hc P E q

end RunContext
end SigmaModel.CountRunRecursionAux


