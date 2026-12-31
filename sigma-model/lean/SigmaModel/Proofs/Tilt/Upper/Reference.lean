module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Statements.Tilt.Upper
public import SigmaModel.Proofs.Cal.MeanNorm.Blocks
public import SigmaModel.Proofs.Cal.ScalarShort.Grid

/-!
# Facts on the actual reference experiment for `TiltUpper`, P2:L5232–5251

The block spins of the run are the microscopic averages over squares (P2:L4819–4825), the
microscopic side at fixed `H` is comparable with `rBeta` (the choice of `J`), and a bound for
moments of the spins which holds after every reverse start holds under the reference law.
-/

public section

open MeasureTheory ProbabilityTheory
open SigmaModel.Compact SigmaModel.Stiff SigmaModel.Cal SigmaModel.Tilt
open scoped ENNReal NNReal

namespace SigmaModel.TiltUpper

/-- At fixed `H` the side `L^J` lies between two fixed multiples of `rBeta`. -/
theorem pow_J_bounds (s : Schedule) (hs : s.Valid) :
    Real.exp (-logLength s.n s.H - s.D₀) / s.L * rBeta s.n s.β ≤ ((s.L ^ s.J : ℕ) : ℝ) ∧
      (s.L : ℝ) ^ s.J ≤ Real.exp (-logLength s.n s.H - s.D₀) * rBeta s.n s.β := by
  have hL : (1 : ℝ) < s.L := by exact_mod_cast (show 1 < s.L from hs.2.1)
  have hL0 : (0 : ℝ) < s.L := by linarith
  have hlog : 0 < Real.log s.L := Real.log_pos hL
  set x := logLength s.n s.β - logLength s.n s.H - s.D₀ with hx
  have hx0 : 0 ≤ x := hs.2.2.2.2.2.2.2.1
  have hJ : s.J = ⌊x / Real.log s.L⌋₊ := rfl
  have h1 : (s.J : ℝ) * Real.log s.L ≤ x := by
    rw [← le_div_iff₀ hlog, hJ]
    exact Nat.floor_le (div_nonneg hx0 hlog.le)
  have h2 : x ≤ ((s.J : ℝ) + 1) * Real.log s.L := by
    rw [← div_le_iff₀ hlog, hJ]
    exact (Nat.lt_floor_add_one _).le
  have hprod : Real.exp (-logLength s.n s.H - s.D₀) * rBeta s.n s.β = Real.exp x := by
    rw [rBeta, ← Real.exp_add]
    congr 1
    rw [hx]
    ring
  have hpow (k : ℕ) : (s.L : ℝ) ^ k = Real.exp (k * Real.log s.L) := by
    rw [Real.exp_nat_mul, Real.exp_log hL0]
  constructor
  · rw [div_mul_eq_mul_div, hprod, div_le_iff₀ hL0, Nat.cast_pow, ← pow_succ, hpow]
    exact Real.exp_le_exp.2 (by exact_mod_cast h2)
  · rw [hprod, hpow]
    exact Real.exp_le_exp.2 h1

/-- The block spin of a run is the normalised sum of the microscopic spins over the square of
side `L^i`, P2:L4820–4824. -/
theorem run_X_eq {s : Schedule} (hs : s.Valid) (i : Fin (s.J + 1)) (y : s.LevelSite true i)
    (z : Run s true) :
    letI : NeZero (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) := s.levelNeZero hs true 0
    z.X hs i y = (s.β ^ spinNu s.n 1 / ((s.L ^ i.val : ℕ) : ℝ) ^ 2) •
      ∑ w ∈ square (t := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
          (w := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))
          (placed s.L i.val y (0 : Site 0 0)) (s.L ^ i.val), (z.q w : Amb s.n) := by
  let _ : NeZero (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) := s.levelNeZero hs true 0
  unfold Run.X Cal.average
  dsimp only
  have h0 : ((0 : ZMod 0).valMinAbs : ZMod (s.sideAt true ((0 : Fin (s.J + 1)) : ℕ))) = 0 := by
    rw [show (0 : ZMod 0).valMinAbs = 0 from rfl, Int.cast_zero]
  have hcorner : placed (R' := s.sideAt true ((0 : Fin (s.J + 1)) : ℕ)) s.L i.val y
      (0 : Site 0 0) =
      (((((s.L ^ i.val : ℕ) : ℤ) * (y.1.val : ℤ) : ℤ) : ZMod _),
        ((((s.L ^ i.val : ℕ) : ℤ) * (y.2.val : ℤ) : ℤ) : ZMod _)) := by
    simp only [placed, Prod.fst_zero, Prod.snd_zero, h0, add_zero, ← Nat.cast_mul,
      Int.cast_natCast]
  rw [CalScalarShort.reference_descendants_card hs (Fin.zero_le i) y,
    CalMeanNorm.descendants_eq_square s hs i y, smul_smul, div_eq_mul_inv, hcorner]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.cast_pow]
  rfl

/-- A bound for the mean of a continuous observable of the microscopic spins which holds after
every reverse start from a supported field at one level holds under the reference law. -/
theorem integral_q_le {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {E : Reference D true} (hE : E.Valid r) (w : Fin (s.J + 1))
    (g : Level s true 0 → ℝ) (hg : Continuous g) {B : ℝ}
    (hB : ∀ V ∈ levelSupport D r.t true w, ∫ z, g z.q ∂E.givenV w V ≤ B) :
    ∫ z, g z.q ∂E.P ≤ B := by
  obtain ⟨-, -, -, hM, -, hlaw, -, -, hsupp, -⟩ := hE
  have : IsProbabilityMeasure E.P := hM.1
  have : IsMarkovKernel (E.givenV w) := hM.2.2.2.2.2.2.1 w
  have hv : Measurable (fun z : Run s true => z.v w) :=
    (measurable_pi_apply w).comp (measurable_snd.comp measurable_fst)
  have hq : Measurable (fun z : Run s true => z.q) := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure (E.P.map (fun z : Run s true => z.v w)) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  have hgm : Measurable (fun p : Level s true w × Run s true => g p.2.q) :=
    hg.measurable.comp (hq.comp measurable_snd)
  obtain ⟨K, hK⟩ := (isCompact_range hg).isBounded.exists_norm_le
  have hint : Integrable (fun p : Level s true w × Run s true => g p.2.q)
      ((E.P.map (fun z : Run s true => z.v w)) ⊗ₘ E.givenV w) :=
    Integrable.of_bound hgm.aestronglyMeasurable K
      (ae_of_all _ fun p => hK _ ⟨p.2.q, rfl⟩)
  have heq : ∫ z, g z.q ∂E.P =
      ∫ V, ∫ z, g z.q ∂E.givenV w V ∂E.P.map (fun z : Run s true => z.v w) := by
    have hpair : Measurable (fun z : Run s true => (z.v w, z)) := hv.prodMk measurable_id
    rw [← Measure.integral_compProd hint, ← hlaw.2.2.1 w,
      integral_map hpair.aemeasurable hgm.aestronglyMeasurable]
  have hae : ∀ᵐ V ∂E.P.map (fun z : Run s true => z.v w), V ∈ levelSupport D r.t true w :=
    ae_iff.2 (hsupp w)
  rw [heq]
  refine (integral_mono_ae hint.integral_compProd (integrable_const B) ?_).trans_eq (by simp)
  filter_upwards [hae] with V hV
  exact hB V hV

end SigmaModel.TiltUpper
