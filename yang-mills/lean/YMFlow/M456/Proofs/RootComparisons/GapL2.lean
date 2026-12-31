module

public import YMFlow.M456.Statements.Common
public import YMFlow.M456.Proofs.RootComparisons.Gap
public import YMFlow.M456.Proofs.RootComparisons.Mat
public import YMFlow.Lib.Misc.RR2
public import YMFlow.M456.Proofs.RootComparisons.Lp

/-!
# x.rootcomparisons: the block of the form of `H_m - S_m` at a gauge transform

At `gU` the block of the form of `H_m - S_m` is bounded by a sum of the coordinate derivatives at `U` of
Statement 5.10 (`j = 2`), whose `L²(μ_m)` norm is bounded by a constant.
-/

public section

noncomputable section

namespace YMFlow.M456.Proofs.RootComparisons

open YMFlow MeasureTheory
open scoped ENNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The coordinate derivative of `H_m - S_m` of Statement 5.10 with `j = 2`. -/
@[expose] def coordD (F : Flow K) (m : ℕ) (hm : F.Def m) (x y : Link (Torus (F.side m))) (c d : LieIdx N)
    (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  iteratedFDeriv ℝ 2 (fun A : Field (Torus (F.side m)) (Lie N) => SmoothEnergy.gap F m hm (expMul A U)) 0
    (fun i => atLink (![x, y] i) (lieBasis N (![c, d] i)))

/-- The majorant of the block. -/
def gapMaj (F : Flow K) (m : ℕ) (hm : F.Def m) (x y : Link (Torus (F.side m)))
    (U : Field (Torus (F.side m)) (SU N)) : ℝ :=
  ∑ _a : LieIdx N, ∑ _b : LieIdx N, ∑ c, ∑ d, |coordD F m hm x y c d U|

theorem gap_block_le (F : Flow K) (m : ℕ) (hm : F.Def m) (hH : GaugeInv (F.energyAt m hm))
    (hg : IsCk 6 (SmoothEnergy.gap F m hm) Finset.univ) (g : Gauge (Torus (F.side m)) N)
    (U : Field (Torus (F.side m)) (SU N)) (x y : Link (Torus (F.side m))) :
    matOpNorm (blockOf (formMat (vHess (SmoothEnergy.gap F m hm) (gaugeAct g U))) x y) ≤
      gapMaj F m hm x y U :=
  (YMFlow.Lib.Misc.matOpNorm_le _).trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    abs_bilin_gauge_le (gaugeInv_gap F m hm hH) (fun V => contDiffAt_phi_two hg V) g U x y a b)

theorem fsum_step {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type} [Fintype ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : ι → Ω → ℝ) {B : ℝ≥0∞}
    (h : ∀ i, AEStronglyMeasurable (f i) μ ∧ eLpNorm (f i) p μ ≤ B) :
    AEStronglyMeasurable (fun x => ∑ i, f i x) μ ∧
      eLpNorm (fun x => ∑ i, f i x) p μ ≤ Fintype.card ι * B :=
  eLpNorm_fsum_le hp f (fun i => (h i).1) (fun i => (h i).2)

theorem bound_le_abs (F : Flow K) (m : ℕ) (hβ : 1 ≤ F.βs m) (C : ℝ) :
    SmoothEnergy.bound F m 2 C ≤ |C| := by
  unfold SmoothEnergy.bound
  have h0 : 0 ≤ Real.log (F.βs m) ^ (2 : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg hβ) _
  have h1 : Real.exp (-(Real.log (F.βs m) ^ (2 : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-(Real.log (F.βs m) ^ (2 : ℝ)))
  calc C * Real.exp (-(Real.log (F.βs m) ^ (2 : ℝ))) ≤ |C| * Real.exp (-(Real.log (F.βs m) ^ (2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = |C| := mul_one _

theorem gapMaj_L2 (F : Flow K) (m : ℕ) (hm : F.Def m) (hβ : 1 ≤ F.βs m) {C : ℝ}
    (hc : SmoothEnergy.CoordBody F m hm (lieBasis N) 2 C) (x y : Link (Torus (F.side m))) :
    AEStronglyMeasurable (gapMaj F m hm x y) (F.law m hm) ∧
      eLpNorm (gapMaj F m hm x y) 2 (F.law m hm) ≤
        ENNReal.ofReal ((Fintype.card (LieIdx N) : ℝ) ^ 4 * |C|) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h0 : ∀ c d, AEStronglyMeasurable (fun U => |coordD F m hm x y c d U|) (F.law m hm) ∧
      eLpNorm (fun U => |coordD F m hm x y c d U|) 2 (F.law m hm) ≤ ENNReal.ofReal |C| := by
    intro c d
    obtain ⟨h1, h2⟩ := hc 2 (by norm_num) (by norm_num) ![x, y] ![c, d]
    rw [ENNReal.ofReal_ofNat] at h2
    refine ⟨?_, ?_⟩
    · have h3 : AEStronglyMeasurable (fun U => ‖coordD F m hm x y c d U‖) (F.law m hm) := h1.norm
      simp only [Real.norm_eq_abs] at h3
      exact h3
    · have h4 : eLpNorm (fun U => |coordD F m hm x y c d U|) 2 (F.law m hm) ≤
          eLpNorm (fun U => coordD F m hm x y c d U) 2 (F.law m hm) :=
        eLpNorm_mono fun U => by rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
      refine h4.trans (h2.trans ?_)
      exact ENNReal.ofReal_le_ofReal (bound_le_abs F m hβ C)
  have h1 := fun c => fsum_step hp (fun d U => |coordD F m hm x y c d U|) (h0 c)
  have h2 := fsum_step hp (fun c U => ∑ d, |coordD F m hm x y c d U|) h1
  have h3 := fsum_step hp (fun (_ : LieIdx N) U => ∑ c, ∑ d, |coordD F m hm x y c d U|)
    (fun _ => h2)
  have h4 := fsum_step hp (fun (_ : LieIdx N) U => ∑ (_ : LieIdx N), ∑ c, ∑ d,
    |coordD F m hm x y c d U|) (fun _ => h3)
  refine ⟨h4.1, h4.2.trans (le_of_eq ?_)⟩
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  ring

end YMFlow.M456.Proofs.RootComparisons
