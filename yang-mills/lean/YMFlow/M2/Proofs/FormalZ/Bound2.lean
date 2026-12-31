module

public import YMFlow.M2.Proofs.FormalZ.Bound
public import YMFlow.M1.Statements.Gauss
import YMFlow.Lib.Majorant.Majorant01
import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.formalz, helper: `FormalZ.PartBound` from l.km, l.fluctuation and l.flowseries (ii)
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal
open Function

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ}

/-- The rate: `min(ν, c/2, ν_1, …, ν_j)`. -/
def rateOf (ν c : ℝ) (νs : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.range (j + 1)).inf' ⟨0, by simp⟩ fun i => if i = 0 then min ν (c / 2) else νs i

theorem rateOf_pos {ν c : ℝ} (hν : 0 < ν) (hc : 0 < c) {νs : ℕ → ℝ} (hνs : ∀ i, 1 ≤ i → 0 < νs i) (j : ℕ) :
    0 < rateOf ν c νs j := by
  refine (Finset.lt_inf'_iff _).2 fun i _ => ?_
  split_ifs with h
  · exact lt_min hν (half_pos hc)
  · exact hνs i (by omega)

theorem rateOf_le_nu (ν c : ℝ) (νs : ℕ → ℝ) (j : ℕ) : rateOf ν c νs j ≤ ν :=
  (Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos j))).trans (by simp)

theorem rateOf_le_c (ν c : ℝ) (νs : ℕ → ℝ) (j : ℕ) : rateOf ν c νs j ≤ c / 2 :=
  (Finset.inf'_le _ (Finset.mem_range.2 (Nat.succ_pos j))).trans (by simp)

theorem rateOf_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (ν c : ℝ) (νs : ℕ → ℝ) : rateOf ν c νs j ≤ νs i :=
  (Finset.inf'_le _ (Finset.mem_range.2 (by omega : i < j + 1))).trans (by simp [show i ≠ 0 by omega])

theorem le_sum_range (a : ℕ → ℝ) {i j : ℕ} (hi : i < j) :
    ENNReal.ofReal (a i) ≤ ∑ k ∈ Finset.range j, ENNReal.ofReal (a k) :=
  Finset.single_le_sum (f := fun k => ENNReal.ofReal (a k)) (fun _ _ => zero_le) (Finset.mem_range.2 hi)

theorem partBound (K : Construction N ε) (hdeg : ∀ H q G, HeatSeedDeg (seedZ K H q G))
    (hKm : KmAll.Stmt N ε K) (hFl : _root_.YMFlow.Fluctuation.Stmt N ε K) (hFS : FlowSeries.Stmt N ε K) :
    FormalZ.PartBound K := by
  intro n Fd d j ν hν
  obtain ⟨c, C, hc, hC, hdec⟩ := Lib.Misc.decay_Km K hKm hFl
  obtain ⟨hII, -, -⟩ := hFS n Fd.isFlow.1 Fd
  choose! νs Cs hνs hCs using hII
  set ν' := rateOf ν c νs j
  have hν' : 0 < ν' := rateOf_pos hν hc hνs j
  set CY := ∑ k ∈ Finset.range (j + 1), ENNReal.ofReal (Cs k)
  have hCY : CY ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  obtain ⟨Cst, hCst, hcore⟩ := bound_core K hc hC hν'.le (rateOf_le_c ν c νs j) hCY j d
  refine ⟨ν', Cst.toReal, hν', fun H m' f hf => ?_⟩
  rw [ENNReal.ofReal_toReal hCst]
  refine le_trans ?_ (mul_le_mul' le_rfl (Lib.Majorant.wnorm_mono (rateOf_le_nu ν c νs j) f))
  refine hcore _ _ f (hdec m').1 (hdec m').2 (fun i hi => ⟨fun d' hd' => ?_, fun d' => ?_⟩) hf
  · exact hdeg H n (actionForms (Fd.W m')) (i + 1) (by omega) d' (Or.inl (by omega))
  · refine (Lib.Resolvent.kernANorm_mono_FormalZ _ (rateOf_le (by omega) hi ν c νs) _).trans ?_
    exact (((hCs (i + 1) (by omega) H).1 m').2.1 d').trans (le_sum_range Cs (by omega))

end YMFlow.M2.Proofs.FormalZ
