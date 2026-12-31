module

public import YMFlow.M3.Proofs.FieldEnergyS.InsPi
public import YMFlow.M3.Proofs.FieldEnergyS.TreeInv

/-!
# l.fieldenergy, stage A5: the second clause of `F2AbsConvS` (the double sum of a line)

`|[tᵃ]Π_𝔨(i,k)| ≤ Q (1+|i|)^a e^{-r|i-k|}` (`InsPi.ins_Pi_le`), `|[t^{a'}]𝒢^𝒯(k,l)| ≤ D (1+|k|)^M`
(`treeInvExt_le`, from `TreeInv.treeInvCoef_PD`) and `(1+|k|) ≤ (1+|i|)(1+|i-k|)`: the summand is at most
`f(k) g(l)` with `f`, `g` summable.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {ε cW : ℝ} {CjW : ℕ → ℝ}

/-- `[tⁿ]𝒢^𝒯` extended by zero has polynomial growth. -/
theorem treeInvExt_le {K : Construction N ε} {W0 : LocalAction N cW CjW} {X : Lie N} (hX : ‖X‖ = 1)
    {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) (n : ℕ) :
    ∃ D : ℝ, ∃ M : ℕ, 0 ≤ D ∧ ∀ i j : FLab N,
      |treeInvExt K W0 X G0 n i j| ≤ D * (1 + (pdist i.1.1 0 : ℝ)) ^ M := by
  obtain ⟨D, M, a, hD, ha, h⟩ := treeInvCoef_PD hX hG0 n
  refine ⟨D, M, hD, fun i j => ?_⟩
  unfold treeInvExt
  split_ifs with h'
  · refine (h ⟨i, h'.1⟩ ⟨j, h'.2⟩).trans (mul_le_of_le_one_right ?_ ?_)
    · have : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
      positivity
    · rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg ha.le (Nat.cast_nonneg _)
  · rw [abs_zero]
    have : (0 : ℝ) ≤ pdist i.1.1 0 := Nat.cast_nonneg _
    positivity

variable {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

variable (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b)) (hG : IsGaugeCondOn coarse tg δ c C G)
  (hN : 1 ≤ N) (hc : 0 < c) (H : HaarChart N) (hδ0 : 0 < δ)
include hb htg hG hN hc H hδ0

/-- **Clause 2 of `F2AbsConvS`.** -/
theorem clause2_gen {K : Construction N ε} {W0 : LocalAction N cW CjW} {X : Lie N} (hX : ‖X‖ = 1)
    {G0 : FreeLinkZ K.b N → FreeLinkZ K.b N → ℝ} (hG0 : IsTreeInv0 K W0 X G0) (a a' a'' : ℕ) (i j : FLab N) :
    Summable fun p : FLab N × FLab N =>
      |insertCoef (fun U => gaugeProjZ tg G b U i p.1) a (magTildeA1 b X) * treeInvExt K W0 X G0 a' p.1 p.2 *
        insertCoef (fun U => gaugeProjZ tg G b U j p.2) a'' (magTildeA1 b X)| := by
  obtain ⟨Q1, hQ1, h1⟩ := ins_Pi_le hb htg hG hN hc H hδ0 X hX a
  obtain ⟨Q2, hQ2, h2⟩ := ins_Pi_le hb htg hG hN hc H hδ0 X hX a''
  obtain ⟨D, M, hD, hT⟩ := treeInvExt_le hX hG0 a'
  set ra := rt c a / 2
  set rb := rt c a'' / 2
  have hra : 0 < ra := half_pos (rt_pos hc a)
  have hrb : 0 < rb := half_pos (rt_pos hc a'')
  set di : ℝ := (pdist i.1.1 0 : ℝ)
  set dj : ℝ := (pdist j.1.1 0 : ℝ)
  have hdi : 0 ≤ di := Nat.cast_nonneg _
  have hdj : 0 ≤ dj := Nat.cast_nonneg _
  set f : FLab N → ℝ := fun k => (Q1 * (1 + di) ^ a * D * (1 + di) ^ M) *
    ((1 + (pdist i.1.1 k.1.1 : ℝ)) ^ M * Real.exp (-(ra * pdist i.1.1 k.1.1))) with hf
  set g : FLab N → ℝ := fun l => (Q2 * (1 + dj) ^ a'') *
    ((1 + (pdist j.1.1 l.1.1 : ℝ)) ^ 0 * Real.exp (-(rb * pdist j.1.1 l.1.1))) with hg
  have hf0 : ∀ k, 0 ≤ f k := fun k => by
    have : (0 : ℝ) ≤ pdist i.1.1 k.1.1 := Nat.cast_nonneg _
    simp only [hf]; positivity
  have hg0 : ∀ l, 0 ≤ g l := fun l => by simp only [hg]; positivity
  have hfs : Summable f :=
    ((YMFlow.Lib.Critical.hasSum_lab (N := N) (fun x => by positivity) (YMFlow.Lib.Series.summable_row hra M i.1.1)).summable).mul_left _
  have hgs : Summable g :=
    ((YMFlow.Lib.Critical.hasSum_lab (N := N) (fun x => by positivity) (YMFlow.Lib.Series.summable_row hrb 0 j.1.1)).summable).mul_left _
  have hfg : Summable fun p : FLab N × FLab N => f p.1 * g p.2 :=
    Summable.mul_of_nonneg (f := f) (g := g) hfs hgs hf0 hg0
  refine hfg.of_nonneg_of_le (fun _ => abs_nonneg _) fun p => ?_
  obtain ⟨k, l⟩ := p
  have hk : (1 + (pdist k.1.1 0 : ℝ)) ^ M ≤ (1 + di) ^ M * (1 + (pdist i.1.1 k.1.1 : ℝ)) ^ M := by
    rw [← mul_pow]
    have ht : (pdist k.1.1 0 : ℝ) ≤ pdist i.1.1 k.1.1 + di := by
      have h := YMFlow.Lib.LatticeSym.pdist_triangle k.1.1 i.1.1 0
      rw [YMFlow.Lib.LatticeSym.pdist_comm' k.1.1 i.1.1] at h
      have h' : ((pdist k.1.1 0 : ℕ) : ℝ) ≤ ((pdist i.1.1 k.1.1 + pdist i.1.1 0 : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_add] at h'
      exact h'
    have h0 : (0 : ℝ) ≤ pdist k.1.1 0 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ pdist i.1.1 k.1.1 := Nat.cast_nonneg _
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) M
  have hA := h1 i k
  have hB := (hT k l).trans (mul_le_mul_of_nonneg_left hk hD)
  have hC := h2 j l
  have hE1 : 0 ≤ Real.exp (-(ra * pdist i.1.1 k.1.1)) := (Real.exp_pos _).le
  have hE2 : 0 ≤ Real.exp (-(rb * pdist j.1.1 l.1.1)) := (Real.exp_pos _).le
  have hP1 : 0 ≤ Q1 * (1 + di) ^ a * Real.exp (-(ra * pdist i.1.1 k.1.1)) := by positivity
  have hP2 : 0 ≤ D * ((1 + di) ^ M * (1 + (pdist i.1.1 k.1.1 : ℝ)) ^ M) := by
    have : (0 : ℝ) ≤ pdist i.1.1 k.1.1 := Nat.cast_nonneg _
    positivity
  rw [abs_mul, abs_mul]
  calc |insertCoef (fun U => gaugeProjZ tg G b U i k) a (magTildeA1 b X)| * |treeInvExt K W0 X G0 a' k l| *
        |insertCoef (fun U => gaugeProjZ tg G b U j l) a'' (magTildeA1 b X)|
      ≤ (Q1 * (1 + di) ^ a * Real.exp (-(ra * pdist i.1.1 k.1.1))) *
          (D * ((1 + di) ^ M * (1 + (pdist i.1.1 k.1.1 : ℝ)) ^ M)) *
          (Q2 * (1 + dj) ^ a'' * Real.exp (-(rb * pdist j.1.1 l.1.1))) :=
        mul_le_mul (mul_le_mul hA hB (abs_nonneg _) hP1) hC (abs_nonneg _) (mul_nonneg hP1 hP2)
    _ = f k * g l := by simp only [hf, hg]; ring

end YMFlow.M3.Proofs.FieldEnergyS
