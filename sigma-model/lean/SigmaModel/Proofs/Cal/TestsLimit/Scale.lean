module

public import SigmaModel.Statements.Cal.Scalar
public import SigmaModel.Proofs.Cal.TestsLimit.Family

/-!
# One test family at one scale, for `CalTestsLimit` (P2:L5174–5189)

The bound of `abs_family_le` with the quantities of the locality of the posteriors, the posterior
agreement, the scalar moments, the scalar tail and the appended move at the strength of level `i`.
-/

public section

open MeasureTheory hiding average
open ProbabilityTheory
open scoped ENNReal NNReal

namespace SigmaModel.CalTestsLimit

open Compact Stiff Cal

variable {r : Cal.Rules} {s : Schedule} {hs : s.Valid} {D : Chain s hs}
  {E : Reference D true} {i : Fin (s.J+1)} {t : ℕ}

private theorem fieldLpLe_mono {Ω I F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
    {μ : Measure Ω} {p : ℝ≥0} {f : Ω → I → F} {c c' : ℝ} (h : fieldLpLe μ p f c)
    (hc : c ≤ c') : fieldLpLe μ p f c' :=
  fun x => ⟨(h x).1, (h x).2.trans hc⟩

/-- The posterior means of a block average agree when the fields of their level agree near the
block: the form of `CalPosteriorAgreement` used here. -/
theorem norm_meanX_agree (hE : E.Valid r) (k : ℕ) {N CA cA : ℝ} {PA : ℕ} (hN : 0 < N)
    (hmom : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N)
    (hag : letI := s.levelNeZero hs true i
      ∀ (A : Finset (s.LevelSite true i)), A.Nonempty →
      ∀ j : Target s, j.level ≤ i →
      ∀ f : Level s true j.level → ℝ,
        LocalTest hs true i A j f → FourthBound r E false i j f →
      ∀ V V', V ∈ startSupport D r true false i → V' ∈ startSupport D r true false i →
      ∀ radius : ℕ, Set.EqOn V V' (Compact.neighbourhood A radius) →
        |(∫ z, f (j.field z) ∂E.reverseRun false i V) -
          ∫ z, f (j.field z) ∂E.reverseRun false i V'| ≤
            CA * (D.b i.val)^PA * (1+(A.card : ℝ))^PA * Real.exp (-cA*radius)) :
    letI := s.levelNeZero hs true i
    ∀ y, ∀ V ∈ levelSupport D r.t true i, ∀ V' ∈ levelSupport D r.t true i,
      Set.EqOn V V' (Compact.neighbourhood {y} k) →
      ‖E.meanX i i V y - E.meanX i i V' y‖ ≤
        s.n * (N * (CA * (D.b i.val)^PA * 2^PA * Real.exp (-cA*k))) := by
  have _ := s.levelNeZero hs true i
  have hMk : E.Markov := hE.2.2.2.1
  have : IsMarkovKernel (E.givenV i) := hMk.2.2.2.2.2.2.1 _
  intro y V hV V' hV' heq
  refine norm_meanX_sub_le y V V' hN k hmom (fun f hf hf4 hon => ?_) heq
  have h := hag {y} (Finset.singleton_nonempty y) none (Fin.zero_le i) f hf hf4 V V' hV hV' k hon
  rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two] at h
  exact h

/-- The bound for one test family at one scale. -/
theorem abs_family_scale_le (hE : E.Valid r) (T S : Measure (Run s true))
    [IsProbabilityMeasure T] [IsProbabilityMeasure S] (hT : T ≪ E.P)
    (hS : S.map (fun z => (z.M E.samplers i, z.v i)) =
      ((E.T0 T).map (Run.M E.samplers i)) ⊗ₘ E.appendReverse i)
    (levels : Fin t → Fin (s.J+1)) (hle : ∀ h, i ≤ levels h)
    (site : ∀ h, s.LevelSite true (levels h)) (hn : s.n = r.n)
    (f : MvPolynomial (Fin t × Fin r.n) ℝ) {Cf : ℝ} {d : ℕ} (hCf : 0 ≤ Cf)
    (hpoly : ∀ B : ℝ, 1 ≤ B → ∀ g g' : Fin t × Fin r.n → ℝ, (∀ q, |g q| ≤ B) →
      (∀ q, |g' q| ≤ B) → |MvPolynomial.eval g f| ≤ Cf * B ^ d ∧
        |MvPolynomial.eval g f - MvPolynomial.eval g' f| ≤ Cf * B ^ d * ∑ q, |g q - g' q|)
    (k q : ℕ) {C4 NW CL' cL CA cA Bm cm τ : ℝ} {PL PA : ℕ}
    (hb : 1 ≤ D.b i.val) (hq : spinNu r.n 1 ≤ q) (hC4 : 0 < C4) (hNW : 0 ≤ NW)
    (hCL : 0 ≤ CL') (hCA : 0 ≤ CA) (hBm : 0 ≤ Bm)
    (hloc : letI := s.levelNeZero hs true i
      ∀ h, Measurable (fun V => E.Y i (levels h) V (site h)) ∧
      ∀ V V', V ∈ outputSupport s true i r.a₂ r.cut → V' ∈ outputSupport s true i r.a₂ r.cut →
      ∀ radius : ℕ,
        Set.EqOn V V' (Compact.neighbourhood (descendants s hs true i (levels h) {site h})
          radius) →
        ‖E.Y i (levels h) V (site h) - E.Y i (levels h) V' (site h)‖ ≤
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
      (fun z x => z.X hs (levels h) x - E.meanX i (levels h) (z.v i) x) τ) :
    let W := window hs i levels site k
    let N := C4 * (D.b i.val)^q
    let Ba := (1+C4) * (D.b i.val)^q
    |(∫ w, MvPolynomial.eval (fun p =>
          E.Y i (levels p.1) (w.M E.samplers i) (site p.1) (Fin.cast hn.symm p.2)) f ∂T) -
      ∫ w, MvPolynomial.eval (fun p =>
          w.X hs (levels p.1) (site p.1) (Fin.cast hn.symm p.2)) f ∂E.T0 T| ≤
      Cf * Ba ^ d * (Fintype.card (Fin t × Fin r.n) *
        (CL' * (D.b i.val)^PL * Real.exp (-cL*k))) + 2 * (Cf * Ba ^ d + 1) *
        (Bg.tv (T.map fun w => restrictField W (w.M E.samplers i))
          ((E.T0 T).map fun w => restrictField W (w.M E.samplers i))).toReal +
      Cf * Ba ^ d * Real.sqrt ((Fintype.card (Fin t × Fin r.n) + 1 : ℝ) ^ (2*d+1) *
        (1 + Fintype.card (Fin t × Fin r.n) * NW ^ (2*d+2))) *
        (Fintype.card (Fin t × Fin r.n) * Real.sqrt (2*(2*N*(r.n * (N *
          (CA * (D.b i.val)^PA * 2^PA * Real.exp (-cA*k))) +
          4*N*((2*k+1 : ℝ)^2*(Bm * Real.exp (-cm * D.b i.val)))) +
          4*N^2 * (Bg.tv
            ((E.T0 T).map fun z =>
              (restrictField W (z.M E.samplers i), restrictField W (z.v i)))
            (S.map fun z =>
              (restrictField W (z.M E.samplers i), restrictField W (z.v i)))).toReal) +
          2*τ^2)) := by
  intro W N Ba
  have _ := s.levelNeZero hs true i
  have hb0 : 0 ≤ D.b i.val := zero_le_one.trans hb
  have hbq : 1 ≤ (D.b i.val)^q := one_le_pow₀ hb
  have hN0 : 0 < N := mul_pos hC4 (zero_lt_one.trans_le hbq)
  have hNBa : N ≤ Ba := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hb0 _)
  have hBa : 1 ≤ Ba := one_le_mul_of_one_le_of_one_le (by linarith) hbq
  have hν : (D.b i.val)^spinNu s.n 1 ≤ (D.b i.val)^q := by
    rw [← Real.rpow_natCast (D.b i.val) q, hn]
    exact Real.rpow_le_rpow_of_exponent_le hb hq
  have hmomN : ∀ V ∈ levelSupport D r.t true i,
      fieldLpLe (E.givenV i V) 4 (fun z x => z.X hs i x) N := fun V hV =>
    fieldLpLe_mono (hmom V hV) (mul_le_mul_of_nonneg_left hν hC4.le)
  have hηA : 0 ≤ CA * (D.b i.val)^PA * 2^PA * Real.exp (-cA*k) := by
    have := pow_nonneg hb0 PA
    positivity
  have h := abs_family_le hE T S hT hS levels hle site hn f hCf hpoly k (Ba := Ba) (N := N)
    (NW := NW) (η := CL' * (D.b i.val)^PL * Real.exp (-cL*k))
    (ηA := r.n * (N * (CA * (D.b i.val)^PA * 2^PA * Real.exp (-cA*k))))
    (p := Bm * Real.exp (-cm * D.b i.val)) (τ := τ) hBa hN0.le hNBa hNW
    (mul_nonneg (mul_nonneg hCL (pow_nonneg hb0 _)) (Real.exp_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hN0.le hηA))
    (mul_nonneg hBm (Real.exp_nonneg _)) (fun h => (hloc h).1)
    (fun h V hV V' hV' heq => (hloc h).2 V V' hV hV' k heq)
    (fun y V hV V' hV' heq => by
      refine (norm_meanX_agree hE k hN0 hmomN hag y V hV V' hV' heq).trans_eq ?_
      rw [hn])
    hmove hmomN hmomW htail
  exact h

end SigmaModel.CalTestsLimit
