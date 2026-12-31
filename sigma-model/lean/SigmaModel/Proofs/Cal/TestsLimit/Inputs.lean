module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.TestsLimit.Reference

/-!
# The inputs of `CalTestsLimit` at fixed levels (P2:L5184–5188)

The strengths of the levels, the moments of the block averages at the tested levels and the scalar
tail at the lag `k - j`, together with the trivial case of a test with no variable.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true}

/-- The strength of a level is comparable to the number of levels above it. -/
theorem strength_bounds (hE : E.Valid r) {H : ℝ} (hsH : s.H = H) (a : Fin (s.J+1)) :
    H ≤ D.b a.val ∧ (H + (s.J - a.val : ℕ)) / r.CL ≤ D.b a.val ∧
      D.b a.val ≤ r.CL * (H + (s.J - a.val : ℕ)) := by
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have ha : a.val ≤ s.J := Nat.le_of_lt_succ a.isLt
  have h := (hclock.2.2.2.2.1 a.val ha).2
  rw [hsH] at h
  exact ⟨hsH ▸ hclock.2.2.1 a.val ha, h⟩

/-- The moments of the block averages at a level of bounded depth, from any terminal field. -/
theorem terminal_moment (hE : E.Valid r) (hrCL : 0 < r.CL) {H Cp : ℝ} (hH : 1 ≤ H)
    (hsH : s.H = H) (hCp : 0 ≤ Cp) {q J0 : ℕ} (hq : spinNu s.n 1 ≤ q) {p : ℝ≥0}
    (hmom : ∀ (w : Fin (s.J+1)) (V : Level s true w), V ∈ levelSupport D r.t true w →
      ∀ i : Fin (s.J+1), fieldLpLe (E.givenV w V) p (fun z x => z.X hs i x)
        (Cp * (D.b (min i.val w.val : ℕ))^spinNu s.n 1))
    (j : Fin (s.J+1)) (hj : s.J - j.val ≤ J0) :
    ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) p (fun z x => z.X hs j x)
        (Cp * (r.CL * (H + J0))^q) := by
  intro V hV x
  have h1 := hmom (Fin.last s.J) V hV j x
  have e : min j.val (Fin.last s.J).val = j.val := min_eq_left (Nat.le_of_lt_succ j.isLt)
  rw [e] at h1
  refine ⟨h1.1, h1.2.trans (mul_le_mul_of_nonneg_left ?_ hCp)⟩
  have hbl : 1 ≤ D.b j.val := hH.trans (strength_bounds hE hsH j).1
  have hbl' : D.b j.val ≤ r.CL * (H + J0) := by
    refine (strength_bounds hE hsH j).2.2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hrCL.le)
    exact_mod_cast hj
  refine le_trans ?_ (pow_le_pow_left₀ (zero_le_one.trans hbl) hbl' q)
  rw [← Real.rpow_natCast (D.b j.val) q]
  exact Real.rpow_le_rpow_of_exponent_le hbl hq

/-- The scalar tail under `T₀` at a tested level of depth at most `J0`. -/
theorem tail_at_level (hE : E.Valid r) (T : Measure (Run s true)) [IsProbabilityMeasure T]
    (hT : T ≪ E.P) {BT CT M H CL : ℝ} (hBT : 0 ≤ BT)
    (i j : Fin (s.J+1)) (hij : i ≤ j) {k J0 : ℕ} (hik : s.J - i.val = k)
    (hj : s.J - j.val ≤ J0) (hJk : J0 ≤ k) (hb : 1 ≤ D.b i.val)
    (hbk : D.b i.val ≤ CL * (H + k))
    (hlog : BT * Real.log (2 + CL*H + CL*k)^2 + J0 ≤ k)
    (htail : ∀ ν : Measure (Level s true (Fin.last s.J)),
      Cal.Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      ∀ (i j : Fin (s.J+1)), i ≤ j → BT * logScale (D.b i.val)^2 ≤ (j.val-i.val : ℕ) →
        fieldLpLe (E.fromEnd ν) 2
          (fun z x => z.X hs j x - E.meanX i j (z.v i) x) (CT * (D.b i.val)^(-M))) :
    fieldLpLe (E.T0 T) 2 (fun z x => z.X hs j x - E.meanX i j (z.v i) x)
      (CT * (D.b i.val)^(-M)) := by
  obtain ⟨-, -, -, hsupp⟩ := T0_facts hE T hT
  refine htail _ hsupp i j hij ?_
  have hlag : j.val - i.val = k - (s.J - j.val) := by
    have h2 := j.isLt
    have h3 : i.val ≤ j.val := hij
    omega
  have h1 : logScale (D.b i.val)^2 ≤ Real.log (2 + CL*H + CL*k)^2 := by
    refine pow_le_pow_left₀ (Real.log_nonneg (by linarith)) ?_ 2
    refine Real.log_le_log (by linarith) ?_
    rw [mul_add] at hbk
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hBT
  have h3 : ((s.J - j.val : ℕ) : ℝ) ≤ J0 := by exact_mod_cast hj
  rw [hlag, Nat.cast_sub (hj.trans hJk)]
  linarith

/-- A test with no variable has the same mean under all probability laws. -/
theorem sum_abs_eval_of_isEmpty {σ Ω : Type*} [MeasurableSpace Ω] [IsEmpty σ]
    (f : MvPolynomial σ ℝ) (μ ν : Measure Ω) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {m : ℕ} (g h : Fin m → σ → Ω → ℝ) :
    (∑ z : Fin m, |(∫ w, MvPolynomial.eval (fun p => g z p w) f ∂μ) -
      ∫ w, MvPolynomial.eval (fun p => h z p w) f ∂ν|) / m = 0 := by
  have e : ∀ x y : σ → ℝ, x = y := fun x y => funext fun p => isEmptyElim p
  rw [Finset.sum_eq_zero fun z _ => ?_, zero_div]
  have e' : ∀ x : σ → ℝ, MvPolynomial.eval x f = MvPolynomial.eval (fun _ => 0) f :=
    fun x => by rw [e x fun _ => 0]
  rw [abs_eq_zero, sub_eq_zero]
  simp only [fun w => e' (fun p => g z p w), fun w => e' (fun p => h z p w), integral_const,
    probReal_univ]

end SigmaModel.CalTestsLimit
