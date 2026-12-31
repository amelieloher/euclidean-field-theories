module

public import YMFlow.M2.Proofs.LocalCoeff.BdA
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.Misc.Misc32
import YMFlow.Lib.Poly.PJ2
public import YMFlow.Lib.Poly.PJ3

/-!
# l.localcoeff: the domain `StepConv` (12:257-262)

`CompWDomain P_{i,j}` (`compWDomain_of`, DomEval) and the convergence of the sums of the formal averages of
`(P_{i,j}∘𝒲)_k`: x.formalz `PartConv` gives Heat's `FormalConv Γ Γ`, which gives `FormalSumm` for inputs and
vertices of finite degree (`formalSumm_of_formalConv`; the lemmas `sym_zero` … `MG_degLE` and
`formalSumm_of_formalConv` are copied unchanged from `M2/Tests/M2R8.lean`, ruling (d), itself a copy of the
recheck M2C2B). The seeds have degree at most `j + 2` (`seedZ_degLE`), `toFine` keeps the degree.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.LocalCoeff

open YMFlow Finset M2 MeasureTheory

variable {N : ℕ} {ε : ℝ}

section Bridge

variable {Fi Co : Type}

theorem symF_degLE {P : MFam Fi Co N} {D : ℕ} (h : P.DegLE D) : P.symF.DegLE D := by
  intro d hd; simp only [MFam.symF]; rw [h d hd]; exact Lib.Misc.sym_zero

theorem lapF_degLE (Γ : Fi → Fi → ℝ) {P : MFam Fi Co N} {D : ℕ} (h : P.DegLE D) :
    (MFam.lapF Γ P).DegLE D := by
  intro d hd
  funext s
  simp only [MFam.lapF, MKern.lap]
  rw [h (d + 2) (by omega), Lib.Misc.sym_zero]
  simp [MKern.trace]

theorem iter_degLE (Γ : Fi → Fi → ℝ) {P : MFam Fi Co N} {D : ℕ} (h : P.DegLE D) (k : ℕ) :
    ((MFam.lapF Γ)^[k] P).DegLE D := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Function.iterate_succ_apply']; exact lapF_degLE Γ ih

theorem heat_degLE (Γ : Fi → Fi → ℝ) (t : ℝ) {P : MFam Fi Co N} {D : ℕ} (h : P.DegLE D) :
    (MFam.heat Γ t P).DegLE D := by
  intro d hd
  funext s
  simp only [MFam.heat]
  have : (fun k : ℕ => t ^ k / k.factorial * ((MFam.lapF Γ)^[k] P.symF) d s) = fun _ => 0 := by
    funext k; rw [iter_degLE Γ (symF_degLE h) k d hd]; simp
  rw [this]
  simp

theorem bracket_degLE [DecidableEq Fi] [DecidableEq Co] (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {f : MFam Fi Co N} {D : ℕ} (h : f.DegLE D)
    (x : Fi) (α : LieIdx N) : (MFam.bracket Γ J f x α).DegLE D := by
  intro d hd; funext s
  simp only [MFam.bracket]
  have : ∀ ϑ : ℝ, MKern.substSlots (slotTheta J ϑ)
      (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine f x α) d) s = 0 := by
    intro ϑ
    rw [heat_degLE Γ _ (Lib.Misc.PU.dfine_degLE h x α) d hd]
    simp [MKern.substSlots]
  simp [this]

theorem MG_degLE [DecidableEq Fi] [DecidableEq Co] (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {G f : MFam Fi Co N} {D D' : ℕ}
    (hf : f.DegLE D) (hG : G.DegLE D') : (MFam.MG Γ J G f).DegLE (D + D') := by
  intro d hd
  have h0 : (fun s : Fin d → MSlot Fi Co N => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
      Γ t.1 t.2.1 * MFam.bracket Γ J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha := a.isLt
    by_cases hA : D < (a : ℕ)
    · have : ∀ t : Fi × Fi × LieIdx N,
          MFam.bracket Γ J f t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) = 0 := by
        intro t; rw [bracket_degLE Γ J hf t.1 t.2.2 a hA]; rfl
      simp [this]
    · have : ∀ t : Fi × Fi × LieIdx N,
          MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s) = 0 := by
        intro t; rw [Lib.Misc.PU.dfine_degLE hG t.2.1 t.2.2 (d - a) (by omega)]; rfl
      simp [this]
  simp only [MFam.MG]
  rw [h0, Lib.Misc.sym_zero]

/-- For inputs of finite degree (vertices of finite degree), P2's domain `FormalConv Γ Γ` gives P3's
`LocalCoeff.FormalSumm`: l.localcoeff gets `StepConv`'s `FormalSumm` from x.formalz `PartConv`. -/
theorem formalSumm_of_formalConv [DecidableEq Fi] [DecidableEq Co] (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (Y : ℕ → MFam Fi Co N)
    (hY : ∀ i, ∃ D, (Y i).DegLE D) :
    ∀ (j : ℕ) (f : MFam Fi Co N), (∃ D, f.DegLE D) → FormalConv Γ Γ J Y j f →
      LocalCoeff.FormalSumm Γ J Y j f := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro f ⟨D, hD⟩ hc
    match j, ih, hc with
    | 0, _, hc =>
      rw [FormalConv.eq_def] at hc
      rw [LocalCoeff.FormalSumm.eq_def]
      exact ⟨⟨⟨D, hD⟩, hc.1⟩, hc.2⟩
    | j + 1, ih, hc =>
      rw [FormalConv.eq_def] at hc
      rw [LocalCoeff.FormalSumm.eq_def]
      intro i
      obtain ⟨hb, hl, hr⟩ := hc i
      obtain ⟨D', hD'⟩ := hY (i + 1)
      refine ⟨⟨fun x α => ⟨⟨⟨D, Lib.Misc.PU.dfine_degLE hD x α⟩, (hb x α).1⟩, fun d s =>
        ⟨fun ϑ hϑ => (hb x α).2.2 ϑ hϑ d s, (hb x α).2.1 d s⟩⟩, hl⟩, ?_⟩
      exact ih (j - i) (by omega) _ ⟨D + D', MG_degLE Γ J hD hD'⟩ hr

end Bridge

theorem seedZ_degLE (K : Construction N ε) (H : HaarChart N) (q : ℕ) (G : ℕ → (l : ℕ) → Form N l) (j : ℕ) :
    MFam.DegLE (seedZ K H q G j) (j + 2) := by
  intro d hd
  funext s
  have h1 : d ≠ j + 2 := by omega
  have h2 : d ≠ j := by omega
  have h3 : ¬(2 ≤ d ∧ d ≤ j + 2 ∧ (j + 2 - d) % 2 = 0 ∧ (j + 2 - d) / 2 ≤ q) := by omega
  simp [seedZ, heatSeed, h1, h2, h3]

theorem toFine_degLE {P : ZPoly N} {D : ℕ} (h : P.DegLE D) (b : ℕ) : (P.toFine b).DegLE D := by
  intro d hd
  funext s
  simp [ZPoly.toFine, fineSlots, h d hd]

theorem stepConv_of {K : Construction N ε} (H : HaarChart N) {n : ℕ} (Fd : PertFlow K n) (hT : Lib.Poly.TPF N)
    (hC : FormalZ.PartConv K) {P : ZPoly N} {D : ℕ} (hP : Lib.Poly.Good P D) (m' : ℕ) :
    LocalCoeff.StepConv K H n Fd.W m' P := by
  obtain ⟨hD, hS, ν, hν, hn⟩ := hP
  refine ⟨compWDomain_of P hD (Lib.Poly.summable_coef hν.le hn), fun k j _ => ?_⟩
  obtain ⟨hgD, -, ν', hν', hn'⟩ := Lib.Poly.good_compWPoly hT ⟨hD, hS, ν, hν, hn⟩ k
  exact formalSumm_of_formalConv _ _ _ (fun i => ⟨i + 2, seedZ_degLE K H n _ i⟩) j _
    ⟨D + k, toFine_degLE hgD _⟩ (hC n Fd H m' (compWPoly P k) (D + k) j ν' hν' hgD hn')

end YMFlow.M2.Proofs.LocalCoeff
