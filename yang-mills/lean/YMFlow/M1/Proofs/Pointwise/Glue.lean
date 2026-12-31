module

public import YMFlow.M1.Proofs.Pointwise.Curve
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.SUChart.SUChart01

@[expose] public section

open scoped Matrix.Norms.Frobenius ContDiff

namespace YMFlow.M1.Pointwise

open YMFlow

variable {N : ℕ} {c₁ : ℝ} {L : Lib.SUChart.Mat N → Lib.SUChart.Mat N}
variable {R : Type} [DecidableEq R] [Fintype (Link R)]

/-- Summability of the derivatives of the charts of a summable family. -/
theorem ser_chart_summable {I : Type} (hL : LogOK N c₁ L) (hN : N ≠ 0) (X : I → Finset (Link R))
    (F : I → Field R (SU N) → ℝ) (hDep : ∀ i, DependsOn (F i) (X i : Set (Link R))) {n : ℕ}
    (hCk : ∀ i U, ContDiffAt ℝ n (chart (F i) (X i) U) 0) (m : I → ℝ) (hm : Summable m)
    (hM : ∀ i U l, l ≤ n → ‖iteratedFDeriv ℝ l (chart (F i) (X i) U) 0‖ ≤ m i)
    (U : Field R (SU N)) (a : Lib.Misc.Eb R N) (ha : ‖a‖ ≤ 1) (k : ℕ) (hk : k ≤ n) :
    Summable fun i => iteratedFDeriv ℝ k (chart (F i) Finset.univ U) a := by
  obtain ⟨D, hD, hDc⟩ := exists_const_Psi hL hN n
  have := hm.mul_left (k.factorial * D ^ k : ℝ)
  refine Summable.of_norm_bounded (g := fun i => (k.factorial : ℝ) * m i * D ^ k)
    (this.congr fun i => by ring) fun i => ?_
  exact norm_chart_univ_le hL hN (hDep i) (hCk i) hD hDc (hM i) U a ha k hk

/-- Real-valued data of a family of row terms with their derivative bounds. -/
structure RowData (R : Type) [DecidableEq R] [Fintype (Link R)] (N : ℕ) (I : Type) where
  X : I → Finset (Link R)
  F : I → Field R (SU N) → ℝ
  sd : I → ℕ → ℝ
  B : ℕ → ℝ
  B_nonneg : ∀ l, 0 ≤ B l
  dep : ∀ i, DependsOn (F i) (X i : Set (Link R))
  ck : ∀ i U, ContDiffAt ℝ ((6 : ℕ) : WithTop ℕ∞) (chart (F i) (X i) U) 0
  sd_nonneg : ∀ i l, 0 ≤ sd i l
  sd_bound : ∀ i U l, l ≤ 6 → ‖iteratedFDeriv ℝ l (chart (F i) (X i) U) 0‖ ≤ sd i l
  sd_empty : ∀ i l, X i = ∅ → sd i l = 0
  sum_le : ∀ e l, l ≤ 6 → Summable (fun i => if e ∈ X i then sd i l else 0) ∧
    ∑' i, (if e ∈ X i then sd i l else 0) ≤ B l

namespace RowData

variable {I : Type} (d : RowData R N I)

/-- The envelope `m_i = ∑_{l ≤ 6} sd_i(l)`. -/
noncomputable def m (i : I) : ℝ := ∑ l ∈ Finset.range 7, d.sd i l

theorem m_nonneg (i : I) : 0 ≤ d.m i := Finset.sum_nonneg fun l _ => d.sd_nonneg i l

theorem sd_le_m (i : I) {l : ℕ} (hl : l ≤ 6) : d.sd i l ≤ d.m i :=
  Finset.single_le_sum (f := fun l => d.sd i l) (fun l _ => d.sd_nonneg i l)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

theorem m_summable : Summable d.m := by
  have hs : Summable fun i => ∑ e : Link R, ∑ l ∈ Finset.range 7,
      (if e ∈ d.X i then d.sd i l else 0) :=
    summable_sum fun e _ => summable_sum fun l hl =>
      (d.sum_le e l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).1
  refine Summable.of_nonneg_of_le (fun i => d.m_nonneg i) (fun i => ?_) hs
  by_cases hX : d.X i = ∅
  · have h0 : d.m i = 0 := by simp only [m, d.sd_empty i _ hX, Finset.sum_const_zero]
    rw [h0]
    exact Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun l _ => by
      split_ifs
      · exact d.sd_nonneg i l
      · exact le_rfl
  · obtain ⟨e0, he0⟩ := Finset.nonempty_iff_ne_empty.2 hX
    have h1 : ∑ l ∈ Finset.range 7, (if e0 ∈ d.X i then d.sd i l else 0) ≤
        ∑ e : Link R, ∑ l ∈ Finset.range 7, (if e ∈ d.X i then d.sd i l else 0) :=
      Finset.single_le_sum (f := fun e : Link R => ∑ l ∈ Finset.range 7,
        (if e ∈ d.X i then d.sd i l else 0))
        (fun e _ => Finset.sum_nonneg fun l _ => by
          split_ifs
          · exact d.sd_nonneg i l
          · exact le_rfl) (Finset.mem_univ e0)
    simpa [m, he0] using h1

end RowData

end YMFlow.M1.Pointwise
