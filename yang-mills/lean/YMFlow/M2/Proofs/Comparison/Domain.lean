module

public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Proofs.Comparison.Sbar
public import YMFlow.M2.Proofs.Comparison.Quad
public import YMFlow.M2.Proofs.Comparison.Poly
public import YMFlow.M2.Proofs.Comparison.Deg

/-!
# p.comparison: the clauses on the domain of the derivatives

At a field `B` with `|B| ≤ M`: the cover terms of `S̄_{m+1}` are `C³` along the slices (x.remainder
`EveryFieldSbar`), and the sums of `PsiDerivZ` converge absolutely: the termwise derivatives of `S̄_{m+1}`
(layer cake, `fam_summable`), the rows of `K'` (Statement 4.9(i)), the heat recursion (l.graphs (i)), the
derivatives of the polynomials (the norms of `G'_{h,d}`, l.graphs (i), and `heatOut j d = 0` off the degrees
of the weight `j`, `Deg`); the clauses of `𝓡` are those of l.gaussaverage.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace YMFlow.M2.Proofs.Comparison

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem smoothSlicesAt_of_fam {ι : Type} {c C β : ℝ} {r : ι → Field ℤ (Lie N) → ℝ}
    (hF : M2.EveryFieldFam c C β r) (i : ι) (A : Field ℤ (Lie N)) : SmoothSlicesAt 3 (r i) A :=
  fun k es Xs => ((hF.1 i k A es Xs).contDiffAt).of_le (by norm_num)

theorem polyDerivSummable_zero {d l : ℕ} (B : Link ℤ → Lie N) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) : (0 : CKern (Link ℤ) N d).PolyDerivSummable B es Xs := by
  unfold CKern.PolyDerivSummable
  simp [polyDerivTerm, CKern.symC]

/-- `G'_{h,d}` is the output of the recursion of its weight when that weight is positive. -/
theorem gprimeZ_eq (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l) {j d : ℕ}
    (hj : 1 ≤ j) (hd : 1 ≤ d) (hdj : ¬ BadDeg j d) :
    GprimeZ K H q Kq G ((j + 2 - d) / 2) d =
      CKern.toForm (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j d) := by
  rw [badDeg_iff] at hdj
  unfold GprimeZ
  rw [if_neg (by omega), if_neg (by omega)]
  have : d + 2 * ((j + 2 - d) / 2) - 2 = j := by omega
  rw [this]

/-- The derivatives of the polynomials `P_j` are absolutely summable at every degree. -/
theorem heat_poly_summable (H : HaarChart N) (q : ℕ) (Kq : Kern) (G : ℕ → (l : ℕ) → Form N l)
    (n : ℕ) {ν' CG : ℝ} (hν' : 0 ≤ ν') (hCG : 0 ≤ CG)
    (hG : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
      (GprimeZ K H q Kq G h l).wnorm ν' ≤ ENNReal.ofReal CG)
    {B : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ f, ‖B f‖ ≤ M) {l : ℕ} (hl : 1 ≤ l) (es : Fin l → Link ℤ)
    (Xs : Fin l → Lie N) :
    ∀ j ∈ Finset.Icc 1 n, ∀ d,
      (heatOut (gammaZ K Kq) (jZ K Kq) (seedZ K H q G) j d).PolyDerivSummable B es Xs := by
  intro j hj d
  rw [Finset.mem_Icc] at hj
  by_cases hbad : BadDeg j d
  · have hY : ∀ j', 1 ≤ j' → ∀ d', BadDeg j' d' → seedZ K H q G j' d' = 0 :=
      fun _ _ _ hd' => heatSeed_deg _ _ _ _ hd'
    rw [heatOut_deg _ _ _ hY hj.1 hbad]
    exact polyDerivSummable_zero B es Xs
  by_cases hd : d = 0
  · subst hd
    unfold CKern.PolyDerivSummable
    haveI : Subsingleton (Fin (0 - l) → Link ℤ) :=
      ⟨fun a b => funext fun i => absurd i.isLt (by omega)⟩
    exact Summable.of_finite
  set M₁ := max M 1 + ∑ i, ‖Xs i‖ with hM₁
  have hS0 : 0 ≤ ∑ i, ‖Xs i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hBM : ∀ f, ‖B f‖ ≤ M₁ := fun f => by
    have := le_max_left M 1; linarith [hB f]
  have hXM : ∀ i, ‖Xs i‖ ≤ M₁ := fun i => by
    have h1 := Finset.single_le_sum (f := fun i => ‖Xs i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    have := le_max_right M 1; linarith
  have hM1 : 1 ≤ M₁ := by have := le_max_right M 1; linarith
  have hbad' := hbad
  rw [badDeg_iff] at hbad'
  have hw := hG ((j + 2 - d) / 2) d (by omega) (by omega) (by omega)
  rw [gprimeZ_eq H q Kq G hj.1 (by omega) hbad] at hw
  exact poly_summable _ hν' hCG hw hBM hM1 hl es hXM

/-- **The clauses on the domain** at a bounded field. -/
theorem domain {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (W : Fin (q + 1) → LocalAction N c Cj) (H : HaarChart N) (n : ℕ) {Ω₀ : Type}
    [MeasurableSpace Ω₀] (P : Measure Ω₀) (Z : Ω₀ → Field ℤ (Lie N)) (B : Field ℤ (Lie N)) {M : ℝ}
    (hB : ∀ f, ‖B f‖ ≤ M) {cS CS : ℝ} (hcS : 0 < cS) (hCS : 0 < CS) (hβ : 0 < F.βs (m + 1))
    (hS : M2.EveryFieldFam cS CS (F.βs (m + 1)) (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2))))
    {cF CF : ℝ} (hcF : 0 ≤ cF) (hCF : 0 ≤ CF)
    (hK' : ((W 0).kernel.prime K.params).wnorm cF ≤ ENNReal.ofReal CF)
    (hHeat : HeatConvZ K H q (W 0).kernel (actionForms W) n) {ν' CG : ℝ} (hν' : 0 ≤ ν') (hCG : 0 ≤ CG)
    (hG : ∀ h l, 1 ≤ l → 1 ≤ l + 2 * h - 2 → l + 2 * h - 2 ≤ n →
      (GprimeZ K H q (W 0).kernel (actionForms W) h l).wnorm ν' ≤ ENNReal.ofReal CG)
    (hAvg : (∀ e, Summable fun f => ‖(W 0).kernel.jmap K.params e f • B f‖) ∧
      (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q W i)
        (((W 0).kernel.jmap K.params).act B + Z ω)) ∧
      ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
        (∀ (i : F.RemIdx m q) (e' : Fin (j + 1) → Link ℤ), Integrable (fun ω =>
          dirDeriv (F.remTerm m hm1.prev q W i)
            (((W 0).kernel.jmap K.params).act B + Z ω) e' Xs) P) ∧
        (Summable fun p : F.RemIdx m q × (Fin (j + 1) → Link ℤ) =>
          |remGaussTerm F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs p.1 p.2|) ∧
        RemGaussAbsSummable F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs) :
    (∀ i, SmoothSlicesAt 3 (F.sbarTerm (m + 1) hm1 (F.βs m ^ (-(1 : ℝ) / 2)) i) B) ∧
    (∀ (i : F.RemIdx m q) (ω : Ω₀), SmoothSlicesAt 3 (F.remTerm m hm1.prev q W i)
      (((W 0).kernel.jmap K.params).act B + Z ω)) ∧
    ∀ j ∈ Finset.range 3, ∀ (es : Fin (j + 1) → Link ℤ) (Xs : Fin (j + 1) → Lie N),
      PsiDerivSummable F m hm1 W H n P Z B es Xs ∧
      RemGaussAbsSummable F m hm1.prev W P Z ((W 0).kernel.jmap K.params) B es Xs := by
  refine ⟨fun i => smoothSlicesAt_of_fam hS i B, hAvg.2.1, fun j hj es Xs => ?_⟩
  have hj3 : j < 3 := Finset.mem_range.1 hj
  obtain ⟨hI, hs, hR⟩ := hAvg.2.2 j hj es Xs
  refine ⟨⟨fam_summable hS hcS hCS hβ B (by omega) es Xs, fun e => ?_, hAvg.1, hHeat,
    heat_poly_summable H q _ _ n hν' hCG hG hB (by omega) es Xs, hI, hs⟩, hR⟩
  have hrc := (rowcol hcF hCF hK' e).1
  refine Summable.of_nonneg_of_le (fun f => by positivity) (fun f => ?_) (hrc.mul_right M)
  exact mul_le_mul_of_nonneg_left (hB f) (by positivity)

end YMFlow.M2.Proofs.Comparison
