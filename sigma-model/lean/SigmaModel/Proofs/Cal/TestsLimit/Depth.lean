module

public import SigmaModel.Proofs.Cal.TestsLimit.Scale
public import SigmaModel.Proofs.Cal.TestsLimit.Arithmetic

/-!
# The mean error over the windows at one depth, for `CalTestsLimit` (P2:L5174–5189)

The bounds of the single windows are averaged, with the two window comparisons supplying the mean
distances of the laws, and the error terms are bounded uniformly in the strength of level `i`.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)} {t m : ℕ}

/-- The mean over the windows of the errors is at most `ε`, when the depth is large and the two
window laws are close on average. -/
theorem average_error_le (hE : E.Valid r) (T S : Measure (Run s true))
    [IsProbabilityMeasure T] [IsProbabilityMeasure S] (hT : T ≪ E.P)
    (hS : S.map (fun z => (z.M E.samplers i, z.v i)) =
      ((E.T0 T).map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i)
    (levels : Fin t → Fin (s.J+1)) (hle : ∀ h, i ≤ levels h) (hm : 0 < m)
    (sites : Fin m → ∀ h, s.LevelSite true (levels h)) (hn : s.n = r.n)
    (f : MvPolynomial (Fin t × Fin r.n) ℝ) {Cf : ℝ} {d : ℕ} (hCf : 0 ≤ Cf)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : Fin t × Fin r.n → ℝ, (∀ q, |g q| ≤ B) →
      (∀ q, |g' q| ≤ B) → |MvPolynomial.eval g f| ≤ Cf * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ Cf * B ^ d * ∑ q, |g q - g' q|)
    (k q : ℕ) {C4 NW CL' cL CA cA Bm cm CT CL H Cb c0 E0c Cbar ε : ℝ} {PL PA : ℕ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hb : 1 ≤ D.b i.val) (hbCb : D.b i.val ≤ Cb * k)
    (hblow : (H + k) / CL ≤ D.b i.val) (hc0b : c0 * k ≤ cm * D.b i.val) (hc0A : c0 ≤ cA)
    (hq : spinNu r.n 1 ≤ q) (hC4 : 0 < C4) (hNW : 0 ≤ NW) (hCL' : 0 ≤ CL')
    (hCA : 0 ≤ CA) (hBm : 0 ≤ Bm) (hCT : 0 ≤ CT) (hCL : 0 < CL) (hH : 0 ≤ H) (hCb : 0 ≤ Cb)
    (hE0c : E0c = 2 * C4 * Cb^(2*q) * (r.n * C4 * CA * Cb^PA * 2^PA + 36 * C4 * Bm))
    (hCbar : Cbar = Cf * Real.sqrt ((Fintype.card (Fin t × Fin r.n) + 1 : ℝ) ^ (2*d+1) *
        (1 + Fintype.card (Fin t × Fin r.n) * NW ^ (2*d+2))) *
        Fintype.card (Fin t × Fin r.n))
    (hloc : letI := s.levelNeZero hs true i
      ∀ (z : Fin m) h, Measurable (fun V => E.Y i (levels h) V (sites z h)) ∧
      ∀ V V', V ∈ outputSupport s true i r.a₂ r.cut → V' ∈ outputSupport s true i r.a₂ r.cut →
      ∀ radius : ℕ,
        Set.EqOn V V' (Compact.neighbourhood (descendants s hs true i (levels h) {sites z h})
          radius) →
        ‖E.Y i (levels h) V (sites z h) - E.Y i (levels h) V' (sites z h)‖ ≤
          CL' * (D.b i.val)^PL * Real.exp (-cL*radius))
    (hag : letI := s.levelNeZero hs true i
      ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
      ∀ j : Target s, j.level ≤ i →
      ∀ g : Level s true j.level → ℝ,
        LocalTest hs true i A j g → FourthBound r E false i j g →
      ∀ V V', V ∈ startSupport D r true false i → V' ∈ startSupport D r true false i →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
        |(∫ z, g (j.field z) ∂E.reverseRun false i V) -
          ∫ z, g (j.field z) ∂E.reverseRun false i V'| ≤
            CA * (D.b i.val)^PA * (1+(A.card : ℝ))^PA * Real.exp (-cA*radius))
    (hmove : ∀ V ∈ outputSupport s true i r.a₂ r.cut, ∀ x,
      E.appendReverse i V {V' | V' x ≠ V x} ≤ ENNReal.ofReal (Bm * Real.exp (-cm * D.b i.val)))
    (hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) (C4 * (D.b i.val)^spinNu s.n 1))
    (hmomW : ∀ h, ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) ((2*d+2 : ℕ) : ℝ≥0)
        (fun z x => z.X hs (levels h) x) NW)
    (htail : ∀ h, fieldLpLe (E.T0 T) 2
      (fun z x => z.X hs (levels h) x - E.meanX i (levels h) (z.v i) x)
      (CT * (D.b i.val)^(-((q*d+1 : ℕ) : ℝ))))
    (he1 : Cf * ((1+C4) * (Cb*k)^q)^d *
      (Fintype.card (Fin t × Fin r.n) * (CL' * (Cb*k)^PL * Real.exp (-cL*k))) ≤ ε/4)
    (he2 : (Cbar * ((1+C4) * (Cb*k)^q)^d)^2 *
      (2 * (E0c * (k:ℝ)^(2*q+PA+2) * Real.exp (-c0*k))) ≤ ε^2/16)
    (he4 : 8 * (Cbar * (1+C4)^d * CT * CL + 1) / ε ≤ k)
    (hα : letI W := fun z => window hs i levels (sites z) k
      (∑ z, (Bg.tv (T.map fun w => restrictField (W z) (w.M E.samplers i))
        ((E.T0 T).map fun w => restrictField (W z) (w.M E.samplers i))).toReal) / m ≤
      ε / (8 * (Cf * ((1+C4) * (Cb*k)^q)^d + 1)))
    (hβ : letI W := fun z => window hs i levels (sites z) k
      (∑ z, (Bg.tv
        ((E.T0 T).map fun w => (restrictField (W z) (w.M E.samplers i),
          restrictField (W z) (w.v i)))
        (S.map fun w => (restrictField (W z) (w.M E.samplers i),
          restrictField (W z) (w.v i)))).toReal) / m ≤
      ε^2 / (32 * ((Cbar * ((1+C4) * (Cb*k)^q)^d)^2+1) * (4*(C4 * (Cb*k)^q)^2+1))) :
    (∑ z : Fin m, |(∫ w, MvPolynomial.eval (fun p => E.Y i (levels p.1) (w.M E.samplers i)
          (sites z p.1) (Fin.cast hn.symm p.2)) f ∂T) -
      ∫ w, MvPolynomial.eval (fun p =>
          w.X hs (levels p.1) (sites z p.1) (Fin.cast hn.symm p.2)) f ∂E.T0 T|) / m ≤ ε := by
  have _ := s.levelNeZero hs true i
  have hb0 : 0 ≤ D.b i.val := zero_le_one.trans hb
  have hCbar0 : 0 ≤ Cbar := by
    rw [hCbar]
    positivity
  have hBa0 : 0 ≤ (1+C4) * (D.b i.val)^q := by positivity
  have hBab : (1+C4) * (D.b i.val)^q ≤ (1+C4) * (Cb*k)^q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbCb q) (by positivity)
  have hN0 : 0 ≤ C4 * (D.b i.val)^q := by positivity
  have hNN : C4 * (D.b i.val)^q ≤ C4 * (Cb*k)^q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbCb q) hC4.le
  set E0 : ℝ := 2*(C4 * (D.b i.val)^q)*(r.n * ((C4 * (D.b i.val)^q) *
      (CA * (D.b i.val)^PA * 2^PA * Real.exp (-cA*k))) +
    4*(C4 * (D.b i.val)^q)*((2*k+1 : ℝ)^2*(Bm * Real.exp (-cm * D.b i.val)))) with hE0
  have hE00 : 0 ≤ E0 := by
    have := pow_nonneg hb0 PA
    positivity
  have hE0le : E0 ≤ E0c * (k:ℝ)^(2*q+PA+2) * Real.exp (-c0*k) := by
    rw [hE0c]
    exact posterior_error_le k q PA r.n hk hb0 hbCb hCb hC4.le hCA hBm hN0 hNN hc0A hc0b
  have hbound := fun z : Fin m => abs_family_scale_le hE T S hT hS levels hle (sites z) hn f
    hCf hpoly k q (τ := CT * (D.b i.val)^(-((q*d+1 : ℕ) : ℝ))) (NW := NW) (C4 := C4)
    (CL' := CL') (cL := cL) (PL := PL) (CA := CA) (cA := cA) (PA := PA) (Bm := Bm) (cm := cm)
    hb hq hC4 hNW hCL' hCA hBm (hloc z) hag hmove hmom hmomW htail
  have havg := average_bound_le hm _ _ _
    (P := Cf * ((1+C4) * (D.b i.val)^q)^d * (Fintype.card (Fin t × Fin r.n) *
      (CL' * (D.b i.val)^PL * Real.exp (-cL*k))))
    (Q := 2*(Cf * ((1+C4) * (D.b i.val)^q)^d + 1))
    (K := Cbar * ((1+C4) * (D.b i.val)^q)^d) (E0 := E0) (E1 := 4*(C4 * (D.b i.val)^q)^2)
    (τ := CT * (D.b i.val)^(-((q*d+1 : ℕ) : ℝ)))
    (by positivity) (mul_nonneg hCbar0 (pow_nonneg hBa0 _)) hE00 (by positivity)
    (fun z => ENNReal.toReal_nonneg)
    (fun z => le_add_mul_regroup (hbound z) (by rw [hCbar]; ring)) hα hβ
  have hτ0 : 0 ≤ CT * (D.b i.val)^(-((q*d+1 : ℕ) : ℝ)) :=
    mul_nonneg hCT (Real.rpow_nonneg hb0 _)
  have hη0 : 0 ≤ CL' * (D.b i.val)^PL * Real.exp (-cL*k) :=
    mul_nonneg (mul_nonneg hCL' (pow_nonneg hb0 _)) (Real.exp_nonneg _)
  have hηle : CL' * (D.b i.val)^PL * Real.exp (-cL*k) ≤
      CL' * (Cb*k)^PL * Real.exp (-cL*k) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbCb _) hCL') (Real.exp_nonneg _)
  exact havg.trans (total_error_le d hCf hCbar0 (Nat.cast_nonneg _) hε hBa0 hBab hN0 hNN
    hE00 hE0le hτ0 hη0 hηle he1 he2
    (tail_error_le q d hCbar0 hC4.le hCT hb hCL hH hk hε hblow he4))

end SigmaModel.CalTestsLimit
