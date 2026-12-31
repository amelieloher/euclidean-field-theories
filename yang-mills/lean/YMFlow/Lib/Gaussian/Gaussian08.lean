module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import YMFlow.M1.Statements.Facts
public import YMFlow.M2.Statements.Flow
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.LatticeSym.LatticeSym01
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.Lib.Taylor.Taylor12
public import YMFlow.Lib.Torus.Torus02
public import YMFlow.Lib.Torus.Torus06

/-!
# YMFlow.Lib.Gaussian.Gaussian08

Library subject `Gaussian`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.GaugeDiff.Cover`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Gaussian

open YMFlow
open scoped ENNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-- **PartLocal** (08:34). -/
theorem partLocal {c₁ : ℝ} (h : SUUsed N c₁) (hN : 0 < N) : _root_.YMFlow.M2.GaugeDiff.PartLocal N := by
  intro c Cj W n hn
  refine ⟨hn, fun l hl _ => ?_, fun A φ u hu => ?_⟩
  · simp only [dif_pos hl]
    exact coverForm_symm W l hl
  show iteratedDeriv u (invSeries n (fun l => if hl : 1 ≤ l then coverForm W.a l hl else 0) A φ) 0 /
    u.factorial = 0
  rw [div_eq_zero_iff]
  left
  set S := gaugeSupp A φ
  have hβ := gaugeCurve_facts h hN A φ
  have hv1 : ∀ (l : ℕ) (es : Fin l → Link ℤ),
      ContDiffAt ℝ u (fun (z : ℝ) i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i)) 0 := fun l es =>
    contDiffAt_pi.2 fun i => (hβ (es i)).1.of_le (WithTop.coe_le_coe.2 le_top)
  have hv2 : ∀ (l : ℕ) (es : Fin l → Link ℤ), ContDiffAt ℝ u (fun (z : ℝ) i => (z • ⇑A) (es i)) 0 :=
    fun l es => contDiffAt_pi.2 fun i => (contDiff_id.smul contDiff_const).contDiffAt
  set P1 : Pt ℤ × Finset (Link ℤ) → (l : ℕ) → (Fin l → Link ℤ) → ℝ := fun t l es =>
    iteratedDeriv u (fun (z : ℝ) => trm W l es t (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i))) 0
  set P2 : Pt ℤ × Finset (Link ℤ) → (l : ℕ) → (Fin l → Link ℤ) → ℝ := fun t l es =>
    iteratedDeriv u (fun (z : ℝ) => trm W l es t (fun i => (z • ⇑A) (es i))) 0
  have hterm : ∀ t : Pt ℤ × Finset (Link ℤ), ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
      ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), (P1 t l es - P2 t l es) = 0 := fun t => by
    have := term_invSeries h hN _ _ (term_dep W t) (term_gauge W t) (term_smooth W t) n A φ hu
    rw [iteratedDeriv_invSeries h hN] at this
    exact this
  have hs1 : ∀ l (hl : 1 ≤ l) (es : Fin l → Link ℤ), HasSum (fun t => P1 t l es)
      (iteratedDeriv u (fun (z : ℝ) => coverForm W.a l hl es (fun i => gaugeLie (z • ⇑A) (z • ⇑φ) (es i))) 0) :=
    fun l hl es => hasSum_iteratedDeriv_apply (E := Lie N) (trm W l es) (summable_trm W l hl es) _
      (hv1 l es)
  have hs2 : ∀ l (hl : 1 ≤ l) (es : Fin l → Link ℤ), HasSum (fun t => P2 t l es)
      (iteratedDeriv u (fun (z : ℝ) => coverForm W.a l hl es (fun i => (z • ⇑A) (es i))) 0) :=
    fun l hl es => hasSum_iteratedDeriv_apply (E := Lie N) (trm W l es) (summable_trm W l hl es) _
      (hv2 l es)
  have hs : ∀ l, 1 ≤ l → ∀ es : Fin l → Link ℤ, Summable fun t => P1 t l es - P2 t l es :=
    fun l hl es => (hs1 l hl es).summable.sub (hs2 l hl es).summable
  rw [iteratedDeriv_invSeries h hN]
  calc _ = ∑ l ∈ Finset.Icc 1 n, ∑' t, (l.factorial : ℝ)⁻¹ *
        ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), (P1 t l es - P2 t l es) := by
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl1 := (Finset.mem_Icc.1 hl).1
        rw [tsum_mul_left, Summable.tsum_finsetSum fun es _ => hs l hl1 es]
        congr 1
        refine Finset.sum_congr rfl fun es _ => ?_
        simp only [dif_pos hl1]
        rw [Summable.tsum_sub (hs1 l hl1 es).summable (hs2 l hl1 es).summable, (hs1 l hl1 es).tsum_eq,
          (hs2 l hl1 es).tsum_eq]
    _ = ∑' t, ∑ l ∈ Finset.Icc 1 n, (l.factorial : ℝ)⁻¹ *
        ∑ es ∈ Fintype.piFinset (fun _ : Fin l => S), (P1 t l es - P2 t l es) := by
        rw [Summable.tsum_finsetSum fun l hl => (summable_sum fun es _ =>
          hs l (Finset.mem_Icc.1 hl).1 es).mul_left _]
    _ = 0 := by
        simp only [hterm, tsum_zero]

end YMFlow.Lib.Gaussian
