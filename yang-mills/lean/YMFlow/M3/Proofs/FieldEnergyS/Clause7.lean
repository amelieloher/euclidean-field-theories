module

public import YMFlow.M3.Proofs.FieldEnergyS.NZ
public import YMFlow.Lib.Torus.Torus06

/-!
# l.fieldenergy, stage A3: the seventh clause of `F2AbsConvS`

The derivatives at the flat field of the terms of `𝒩 = (𝔨𝒟(0))⁻¹𝔨` (`gaugeNZ`) in any directions are absolutely
summable over the target labels, and their sum is the derivative of `𝒩` (`NZ.nz_slice` at `t = 0`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Classical

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {T : Type} {coarse : Pt ℤ → Prop} {tg : GaugeTarget ℤ N T} {δ c : ℝ} {C : ℕ → ℝ}
  {G : GaugeKernels ℤ N T} {b : ℕ}

/-- `gaugeNZ` along a slice: zero at a coarse point, the series of the terms otherwise. -/
theorem gaugeNZ_slice {k : ℕ} (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (φ : GLab N) (i : FLab N) :
    (fun t : Fin k → ℝ => gaugeNZ tg G b (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) φ i) =
      if InCoarseZ b φ.1 then (fun _ => 0) else fun t => ∑' τ, nzTerm tg G es Ys φ i τ t := by
  by_cases hφ : InCoarseZ b φ.1
  · rw [if_pos hφ]; funext t; simp [gaugeNZ, hφ]
  · rw [if_neg hφ]; funext t; simp [gaugeNZ, hφ, nzTerm, sl]

/-- **Clause 7 of `F2AbsConvS`**, in any directions `Y_r`. -/
theorem clause7_gen (hb : 0 < b) (htg : tg.IsRepOn (InCoarseZ b) (InCellB b))
    (hG : IsGaugeCondOn coarse tg δ c C G) (hc : 0 < c) (H : HaarChart N) (hN : 0 < N) (hδ : 0 < δ) {k : ℕ}
    (es : Fin k → Link ℤ) (Ys : Fin k → Lie N) (φ : GLab N) (i : FLab N) :
    let f := fun (τ : T) (B : Field ℤ (Lie N)) =>
      if tg.comp τ then G.inv (expField B) φ τ * G.k (expField B) τ i else 0
    Summable (fun τ : T => |dirDeriv (f τ) 0 es Ys|) ∧
    dirDeriv (fun B => gaugeNZ tg G b (expField B) φ i) 0 es Ys =
      if InCoarseZ b φ.1 then 0 else ∑' τ : T, dirDeriv (f τ) 0 es Ys := by
  intro f
  obtain ⟨ρ, hρ, A', -, h⟩ := nz_slice hb htg hG hc H hN hδ es Ys k
  obtain ⟨hsum, heq, -⟩ := (h φ i).2 k le_rfl 0 (Metric.mem_ball_self hρ)
  have hf : ∀ τ, dirDeriv (f τ) 0 es Ys =
      iteratedFDeriv ℝ k (nzTerm tg G es Ys φ i τ) 0 fun r => Pi.single r 1 := fun τ => rfl
  simp only [hf]
  refine ⟨hsum.of_nonneg_of_le (fun _ => abs_nonneg _) fun τ => YMFlow.Lib.Torus.abs_units_le _, ?_⟩
  unfold dirDeriv
  rw [gaugeNZ_slice es Ys φ i]
  by_cases hφ : InCoarseZ b φ.1
  · simp [hφ]
  · simp only [hφ, if_false]
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Fin k → ℝ) ℝ
      fun r => Pi.single r 1).map_tsum hsum.of_norm

end YMFlow.M3.Proofs.FieldEnergyS
