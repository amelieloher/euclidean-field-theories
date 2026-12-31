module

public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Proofs.KForm.Shift
public import YMFlow.M1.Proofs.KForm.Term

/-!
# The form of the cover sum (Statement 6.1)

For a family `a` of smooth gauge invariant local functions whose cover form of order `2` converges
absolutely: `D²W(1)` is symmetric, invariant under conjugation by constants, bilinear in `X, X'` for each
pair of links, and vanishes on gradients (note:1310).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.KForm

variable {N : ℕ} {a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ}

theorem coverForm_apply {l : ℕ} (hl : 1 ≤ l) {es : Fin l → Link ℤ} (hs : CoverFormSummable a l es)
    (x : Fin l → Lie N) :
    coverForm a l hl es x = ∑' t : Pt ℤ × Finset (Link ℤ),
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es x := by
  have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ)
    (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) l es) hs
  have h := ContinuousMultilinearMap.tsum_eval hsm x
  exact h

theorem coverForm_adSU (hgi : ∀ Y, GaugeInv (a Y)) (hl : 1 ≤ 2) {es : Fin 2 → Link ℤ}
    (hs : CoverFormSummable a 2 es) (V : SU N) (x : Fin 2 → Lie N) :
    coverForm a 2 hl es (fun i => adSU V (x i)) = coverForm a 2 hl es x := by
  rw [coverForm_apply hl hs, coverForm_apply hl hs]
  refine tsum_congr fun t => ?_
  exact derivForm_adSU _ (gaugeInv_shift (hgi t.2) t.1) V _ es x

theorem coverForm_swap (hck : ∀ Y, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a Y) Y) (hl : 1 ≤ 2) {e e' : Link ℤ}
    (h1 : CoverFormSummable a 2 ![e', e]) (h2 : CoverFormSummable a 2 ![e, e']) (X X' : Lie N) :
    coverForm a 2 hl ![e', e] ![X', X] = coverForm a 2 hl ![e, e'] ![X, X'] := by
  rw [coverForm_apply hl h1, coverForm_apply hl h2]
  refine tsum_congr fun t => ?_
  exact derivForm_swap _ _ (isCk_shift (hck t.2) t.1) e e' X X'

/-- `D²W(1)` vanishes on gradients (Statement 2.20 for every term `a_Y ∘ θ_x`, summed absolutely). -/
theorem coverForm_vanishesOnGrad (hL : _root_.YMFlow.Lowest.Stmt N)
    (hdep : ∀ Y, DependsOn (a Y) (Y : Set (Link ℤ)))
    (hck : ∀ Y, IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a Y) Y) (hgi : ∀ Y, GaugeInv (a Y))
    (hsum : ∀ es, CoverFormSummable a 2 es) (hl : 1 ≤ 2) :
    (coverForm a 2 hl).VanishesOnGrad := by
  intro A i φ
  set B : Fin 2 → (Link ℤ →₀ Lie N) := Function.update A i (gradFin φ) with hB
  have hterm : ∀ t : Pt ℤ × Finset (Link ℤ),
      (derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2).evalFin B = 0 := by
    intro t
    have h1 := (hL (shiftLinks t.1 t.2) (fun U => a t.2 (translate t.1 U))
      (dependsOn_shift (hdep t.2) t.1) (isCk_shift (hck t.2) t.1) (gaugeInv_shift (hgi t.2) t.1))
    have h2 := h1.2 2 (by norm_num) (fun j hj1 hj2 => by
      obtain rfl : j = 1 := by omega
      exact h1.1)
    exact h2 A i φ
  unfold Form.evalFin
  have hs : ∀ es : Fin 2 → Link ℤ, Summable fun t : Pt ℤ × Finset (Link ℤ) =>
      derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 es (fun j => B j (es j)) := by
    intro es
    have hsm := Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Lie N) ℝ)
      (f := fun t : Pt ℤ × Finset (Link ℤ) =>
        derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 es) (hsum es)
    exact (ContinuousMultilinearMap.hasSum_eval hsm.hasSum _).summable
  calc _ = ∑ es ∈ Fintype.piFinset (fun j => (B j).support), ∑' t : Pt ℤ × Finset (Link ℤ),
        derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 es (fun j => B j (es j)) :=
        Finset.sum_congr rfl fun es _ => coverForm_apply hl (hsum es) _
    _ = ∑' t : Pt ℤ × Finset (Link ℤ), ∑ es ∈ Fintype.piFinset (fun j => (B j).support),
        derivForm (fun U => a t.2 (translate t.1 U)) (shiftLinks t.1 t.2) 2 es (fun j => B j (es j)) :=
        (Summable.tsum_finsetSum fun es _ => hs es).symm
    _ = ∑' t : Pt ℤ × Finset (Link ℤ), (0 : ℝ) := tsum_congr fun t => hterm t
    _ = 0 := tsum_zero

end YMFlow.M1.KForm
