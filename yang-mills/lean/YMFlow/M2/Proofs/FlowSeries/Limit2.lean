module

public import YMFlow.M2.Proofs.FlowSeries.Limit
import YMFlow.Lib.Misc.Misc05
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# The limits of the flow: kernels, symbols, bounds (l.flowseries, helper)

The weighted rows of the kernels of `W_{m,h}` converge to those of `W_{∞,h}`; hence the symbols converge, the
bounds of part (ii) of d.admissible pass to `W_{∞,0}`, and the Maxwell coefficient `0` passes to `W_{∞,h}`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.FlowSeries

open YMFlow Filter Topology Complex
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε} {q : ℕ} {Fd : PertFlow K q}
  {Winf : Fin (q + 1) → LocalAction N Fd.c Fd.Cj} {ainf : ℕ → ℝ}

theorem row_sub (A B : Kern) (i i' : Dir) (z : Pt ℤ) : row A i i' z - row B i i' z = row (A - B) i i' z := rfl

/-- The weighted rows of the kernels converge. -/
theorem rows_conv (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) (h : Fin (q + 1)) :
    (∀ i i', Summable fun z => wz z * |row (Winf h).kernel i i' z|) ∧
    (∀ m i i', Summable fun z => wz z * |row (Fd.W m h).kernel i i' z|) ∧
    ∀ i i', Tendsto (fun m => ∑' z, wz z * |row (Fd.W m h).kernel i i' z - row (Winf h).kernel i i' z|)
      atTop (𝓝 0) := by
  obtain ⟨c', νl, hc', hνl, -, hW⟩ := hlim
  obtain ⟨C, hC⟩ := hW 2 one_le_two
  obtain ⟨B, -, hB⟩ := Lib.OneStep.coverForm_bound (Cj := Fd.Cj) hD (Lib.Misc.flow_c_pos Fd) 2 one_le_two
  set ν := min νl (Fd.c / 2)
  have hν : 0 < ν := lt_min hνl (by linarith [Lib.Misc.flow_c_pos Fd])
  have hfin : ∀ W : LocalAction N Fd.c Fd.Cj, (coverForm W.a 2 one_le_two).wnorm ν ≠ ⊤ := fun W =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Lib.OneStep.wnorm_mono_Actions _ (min_le_right _ _)).trans (hB W.toLocalTerms))
  refine ⟨fun i i' => ?_, fun m i i' => ?_, fun i i' => ?_⟩
  · rw [kernel_eq_formKern hD]
    exact (row_formKern_bound _ hν (hfin (Winf h)) i i').1
  · rw [kernel_eq_formKern hD]
    exact (row_formKern_bound _ hν (hfin (Fd.W m h)) i i').1
  · set Cw := 6 * Real.exp ν / ν ^ 3
    have hbound : ∀ m, ∑' z, wz z * |row (Fd.W m h).kernel i i' z - row (Winf h).kernel i i' z| ≤
        Cw * max (C * Real.exp (-(c' * m))) 0 := by
      intro m
      have hd : (coverForm (Fd.W m h).a 2 one_le_two - coverForm (Winf h).a 2 one_le_two).wnorm ν ≤
          ENNReal.ofReal (C * Real.exp (-(c' * m))) :=
        (Lib.OneStep.wnorm_mono_Actions _ (min_le_left _ _)).trans (hC m h)
      have hne := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
      have h2 := (row_formKern_bound _ hν hne i i').2
      rw [Lib.Resolvent.formKern_sub, ← kernel_eq_formKern hD, ← kernel_eq_formKern hD] at h2
      simp only [row_sub]
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
      rwa [ENNReal.toReal_ofReal'] at this
    refine squeeze_zero (fun m => tsum_nonneg fun z => mul_nonneg (wz_nonneg z) (abs_nonneg _)) hbound ?_
    have : Tendsto (fun m : ℕ => max (C * Real.exp (-(c' * m))) 0) atTop (𝓝 0) := by
      simpa using (Lib.Misc.tendsto_rate C c' hc').max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this.const_mul Cw

/-- **Maxwell coefficient `0` of `W_{∞,h}`, `h ≥ 1`.** -/
theorem hasMaxwell_Winf (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (h : Fin (q + 1)) (hh : (h : ℕ) ≠ 0) : (Winf h).HasMaxwell 0 := by
  obtain ⟨hS, hSm, hT⟩ := rows_conv hD hlim h
  exact hasMaxwell_zero_of_limit (fun m => (Fd.W m h).kernel) _ hS hSm hT
    (fun m => (Fd.isFlow.2.2.2.1 m).2.2 h hh)

/-- The symbols converge. -/
theorem symbol_tendsto (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (h : Fin (q + 1)) (k : Dir → ℝ) (i i' : Dir) :
    Tendsto (fun m => (Fd.W m h).kernel.symbolK k i i') atTop (𝓝 ((Winf h).kernel.symbolK k i i')) := by
  obtain ⟨hS, hSm, hT⟩ := rows_conv hD hlim h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) (hT i i')
  rw [symbol_entry, symbol_entry,
    ← (summable_row_exp _ i i' (hSm m i i') k).tsum_sub (summable_row_exp _ i i' (hS i i') k)]
  refine tsum_of_norm_bounded (summable_diff (hSm m i i') (hS i i')).hasSum fun z => ?_
  rw [← sub_mul, norm_mul, norm_exp_I_mul_ofReal, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_wz z)

theorem quad_tendsto (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf)
    (h : Fin (q + 1)) (A : Link ℤ →₀ ℝ) :
    Tendsto (fun m => (Fd.W m h).kernel.quad A) atTop (𝓝 ((Winf h).kernel.quad A)) := by
  unfold Kern.quad
  refine tendsto_finsetSum _ fun e _ => tendsto_finsetSum _ fun e' _ => ?_
  exact ((kernel_tendsto hD hlim h e e').const_mul (A e)).mul_const (A e')

/-- **The bounds of part (ii) of d.admissible for `W_{∞,0}`.** -/
theorem sdb_Winf0 (hD : DerivNorm.Stmt N) (hlim : IsLimitActions Fd.a Fd.W Winf ainf) :
    ∃ C : ℝ, SecondDerivBounds (Winf 0).toLocalTerms C := by
  obtain ⟨C, hC⟩ := Fd.isFlow.2.2.2.2.2.1
  refine ⟨C, fun A => ⟨?_, ?_⟩, fun k => ?_⟩
  · exact ge_of_tendsto' (quad_tendsto hD hlim 0 A) fun m => ((hC m).1 A).1
  · exact le_of_tendsto' (quad_tendsto hD hlim 0 A) fun m => ((hC m).1 A).2
  · have ht : Tendsto (fun m => (fun i j => ((Fd.W m 0).symbol k - symbolK0 k) i j)) atTop
        (𝓝 (fun i j => ((Winf 0).symbol k - symbolK0 k) i j)) := by
      refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
      exact (symbol_tendsto hD hlim 0 k i j).sub_const _
    exact le_of_tendsto' ((continuous_norm.tendsto _).comp ht) fun m => (hC m).2 k

end YMFlow.M2.Proofs.FlowSeries
