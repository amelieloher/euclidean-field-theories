module

public import SigmaModel.Proofs.Tilt.SeparatedTrace.Trace
public import SigmaModel.Statements.Cal.Reference
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Cal.ScalarLong.Test
public import SigmaModel.Proofs.Cal.ScalarLong.Tools
public import SigmaModel.Proofs.Spin.Prediction.NormalizeTelescope

/-!
# The trace of the moment discrepancy at separated sites (P2:L5398–5411)

For a valid reference experiment, a tilted law `T` and sites separated in the sense of the
separated trace estimate, the trace of the moment discrepancy of order `m` in one vector
argument is bounded by the error of that estimate and by the discrepancies of the moments of
degree below `m`.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

open Cal

variable {s : Schedule} {hs : s.Valid} {D : Chain s hs}

/-- The assertion of the separated trace estimate at one experiment and one level, with the
constants `Ct`, `At`, `M`, for at most `a₀` sites (P2:L5130–5157). -/
@[expose] def TraceEstimate (r : Cal.Rules) (E : Reference D true) (i : Fin (s.J+1))
    (a₀ : ℕ) (Ct At M : ℝ) : Prop :=
  ∀ (x : s.LevelSite true i) (a : Fin s.n →₀ ℕ), monomialDegree a ≤ a₀-2 →
    ∃ P : MvPolynomial (Fin s.n) ℝ,
      P.totalDegree ≤ monomialDegree a ∧ rotorCoeffNorm P ≤ Ct ∧
      ∀ t : ℕ, t+1 ≤ a₀ →
      ∀ (xs : Fin (t+1) → s.LevelSite true i) (α : Fin (t+1) → Fin s.n →₀ ℕ),
        xs 0 = x → α 0 = a →
        (∑ h, monomialDegree (α h)) ≤ a₀-2 →
        (∀ h k : Fin (t+1), h ≠ k → (D.b i.val)^At ≤ siteDist (xs h) (xs k)) →
      ∀ ν : Measure (Level s true (Fin.last s.J)),
        Supported ν (levelSupport D r.t true (Fin.last s.J)) →
      let f := fun z : Run s true =>
        let u := z.U D i x
        (‖u‖^2 * monomialValue a u - MvPolynomial.eval (fun k => u k) P) *
          ∏ h ∈ (Finset.univ.erase (0 : Fin (t+1))),
            monomialValue (α h) (z.U D i (xs h))
      Integrable f (E.fromEnd ν) ∧ |∫ z, f z ∂E.fromEnd ν| ≤ Ct * (D.b i.val)^(-M)

theorem measurable_runU (i : Fin (s.J+1)) (y : s.LevelSite true i) (h : Fin s.n) :
    Measurable fun z : Run s true => z.U D i y h := by
  unfold Run.U Run.X Cal.average Run.q
  fun_prop

theorem norm_runU_le {r : Cal.Rules} {E : Reference D true} (hE : E.Valid r)
    (i : Fin (s.J+1)) (y : s.LevelSite true i) (z : Run s true) :
    ‖z.U D i y‖ ≤ (D.b i.val) ^ (-spinNu s.n 1) * s.β ^ spinNu s.n 1 := by
  have hb : 0 ≤ D.b i.val := zero_le_one.trans (CalScalarLong.one_le_strength hE i)
  have hβ : 0 ≤ s.β := zero_le_one.trans (hs.2.2.2.2.1.trans hs.2.2.2.2.2.1)
  unfold Run.U Run.X
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hb _),
    Real.norm_of_nonneg (Real.rpow_nonneg hβ _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hb _)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hβ _)
    (CalScalarLong.norm_average_spin 0 i z.q y)

/-- The end laws of a tilted law and of the reference law are supported. -/
theorem supported_end {r : Cal.Rules} {E : Reference D true} (hE : E.Valid r)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) :
    Supported (T.map (Run.v (Fin.last s.J))) (levelSupport D r.t true (Fin.last s.J)) := by
  have hv : Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  exact ⟨(Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mpr inferInstance,
    hT.map hv (hE.2.2.2.2.2.2.2.2.1 (Fin.last s.J))⟩

/-- The reference law is restored from its end marginal. -/
theorem fromEnd_reference {r : Cal.Rules} {E : Reference D true} (hE : E.Valid r) :
    E.fromEnd (E.P.map (Run.v (Fin.last s.J))) = E.P := by
  have hv : Measurable (Run.v (s := s) (ref := true) (Fin.last s.J)) :=
    (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
  have h := congrArg Measure.snd (hE.2.2.2.2.2.1.2.2.1 (Fin.last s.J))
  have hM : ProbabilityTheory.IsMarkovKernel (E.givenV (Fin.last s.J)) :=
    hE.2.2.2.1.2.2.2.2.2.2.1 (Fin.last s.J)
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hid : Measurable fun z : Run s true => z := measurable_id
  rw [Measure.snd_compProd, Measure.snd_map_prodMk hv hid, Measure.map_id'] at h
  exact h.symm

/-- The trace of the moment discrepancy of order `m` in the argument of one site. -/
theorem rotorCoeffNorm_laplacian_le {r : Cal.Rules} {E : Reference D true} (hE : E.Valid r)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) (i : Fin (s.J+1))
    {A : Type*} [Fintype A] [DecidableEq A] (y : A → s.LevelSite true i) {m : ℕ}
    (hm : 2 ≤ m) (hcard : Fintype.card A ≤ m) {Ct At M : ℝ} (hCt : 0 ≤ Ct)
    (htr : TraceEstimate r E i (m+1) Ct At M)
    (hsep : ∀ a b : A, a ≠ b → (D.b i.val)^At ≤ siteDist (y a) (y b))
    (X : Run s true → EuclideanSpace ℝ (A × Fin s.n))
    (hX : ∀ z a h, X z (a, h) = z.X hs i (y a) h) {G : ℝ}
    (hG : ∀ l < m, ∀ w : Fin l → A × Fin s.n,
      |gap E.P (E.T0 T) fun z => ∏ j, X z (w j)| ≤ G) (a : A) :
    rotorCoeffNorm (profileLaplacian a (momentPolynomial E.P (E.T0 T) X m)) ≤
      ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * s.n) ^ (m - 2) *
        (((D.b i.val) ^ spinNu s.n 1) ^ m * (2 * (Ct * (D.b i.val)^(-M)) + Ct * G)) := by
  set ν := spinNu s.n 1 with hνdef
  set b := D.b i.val with hbdef
  have hb1 : 1 ≤ b := CalScalarLong.one_le_strength hE i
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  have hν : 0 ≤ ν := SpinPredictionBounds.spinNu_nonneg hs.1
  have hbν : 1 ≤ b ^ ν := Real.one_le_rpow hb1 hν
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 (by omega) Fin.elim0)
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hT0 : IsProbabilityMeasure (E.T0 T) :=
    (CalTiltProjection.proof r s hs D E hE T inferInstance hT i).1
  let U : Run s true → A → Amb s.n := fun z c => z.U D i (y c)
  have hU : ∀ c h, Measurable fun z => U z c h := fun c h => measurable_runU i (y c) h
  have hK : ∀ z c, ‖U z c‖ ≤ b ^ (-ν) * s.β ^ ν := fun z c => norm_runU_le hE i (y c) z
  have hXU : ∀ z c h, X z (c, h) = b ^ ν * U z c h := by
    intro z c h
    simp only [hX, U, Run.U, ← hbdef, ← hνdef, PiLp.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero, one_mul]
  -- integrability of the words
  have hint : ∀ (μ : Measure (Run s true)) [IsFiniteMeasure μ] (l : ℕ)
      (w : Fin l → A × Fin s.n), Integrable (fun z => ∏ j, X z (w j)) μ := by
    intro μ _ l w
    have he : (fun z => ∏ j, X z (w j)) =
        fun z => (b ^ ν) ^ l * ∏ j, U z (w j).1 (w j).2 := by
      funext z
      rw [Finset.prod_congr rfl fun j _ => hXU z (w j).1 (w j).2, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [he]
    exact (integrable_word μ hU hK w).const_mul _
  have hint' : ∀ (μ : Measure (Run s true)) [IsFiniteMeasure μ]
      (c : Fin (m - 2) → A × Fin s.n),
      Integrable (fun z => (∑ h, X z (a, h) ^ 2) * ∏ j, X z (c j)) μ := by
    intro μ _ c
    have he : (fun z => (∑ h, X z (a, h) ^ 2) * ∏ j, X z (c j)) =
        fun z => ∑ h, ∏ j, X z ((Fin.cons (a, h) (Fin.cons (a, h) c) :
          Fin (m - 2 + 1 + 1) → A × Fin s.n) j) := by
      funext z
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    rw [he]
    exact integrable_finsetSum _ fun h _ => hint μ _ _
  -- each word of the trace
  have hword : ∀ c : Fin (m - 2) → A × Fin s.n,
      |gap E.P (E.T0 T) fun z => (∑ h, X z (a, h) ^ 2) * ∏ j, X z (c j)| ≤
        (b ^ ν) ^ m * (2 * (Ct * b^(-M)) + Ct * G) := by
    intro c
    have hdeg : monomialDegree (wordExponent c a) ≤ m + 1 - 2 := by
      rw [monomialDegree_wordExponent]
      exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; omega)
    obtain ⟨Q, hQ, hQn, htr⟩ := htr (y a) (wordExponent c a) hdeg
    have hcA : Fintype.card A = Fintype.card A - 1 + 1 := by
      have := Fintype.card_pos_iff.mpr ⟨a⟩
      omega
    let e0 : Fin (Fintype.card A - 1 + 1) ≃ A := (Fintype.equivFinOfCardEq hcA).symm
    let e : Fin (Fintype.card A - 1 + 1) ≃ A := (Equiv.swap 0 (e0.symm a)).trans e0
    have he0 : e 0 = a := by simp [e]
    have hsum : (∑ h, monomialDegree (wordExponent c (e h))) ≤ m + 1 - 2 := by
      rw [e.sum_comp fun d => monomialDegree (wordExponent c d),
        sum_monomialDegree_wordExponent]
      omega
    have h := htr (Fintype.card A - 1) (by omega) (fun h => y (e h))
      (fun h => wordExponent c (e h)) (congrArg y he0) (congrArg (wordExponent c) he0) hsum
      (fun h k hhk => hsep _ _ (e.injective.ne hhk))
    set F : Run s true → ℝ := fun z =>
      (‖U z a‖ ^ 2 * monomialValue (wordExponent c a) (U z a) -
          MvPolynomial.eval (fun k => U z a k) Q) *
        ∏ d ∈ Finset.univ.erase a, monomialValue (wordExponent c d) (U z d) with hF
    have hFe : (fun z : Run s true =>
        (‖z.U D i (y a)‖ ^ 2 * monomialValue (wordExponent c a) (z.U D i (y a)) -
            MvPolynomial.eval (fun k => z.U D i (y a) k) Q) *
          ∏ h ∈ Finset.univ.erase (0 : Fin (Fintype.card A - 1 + 1)),
            monomialValue (wordExponent c (e h)) (z.U D i (y (e h)))) = F := by
      funext z
      refine congrArg _ (Finset.prod_equiv e (fun h => ?_) fun _ _ => rfl)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, ← he0, ne_eq,
        e.apply_eq_iff_eq]
    have hbound : ∀ ν' : Measure (Level s true (Fin.last s.J)),
        Supported ν' (levelSupport D r.t true (Fin.last s.J)) →
          Integrable F (E.fromEnd ν') ∧ |∫ z, F z ∂E.fromEnd ν'| ≤ Ct * b^(-M) := by
      intro ν' hν'
      have := h ν' hν'
      dsimp only at this
      rwa [hFe] at this
    have hFP := hbound _ (supported_end hE E.P Measure.AbsolutelyContinuous.rfl)
    rw [fromEnd_reference hE] at hFP
    have hFT := hbound _ (supported_end hE T hT)
    exact abs_gap_trace_word_le (T := E.T0 T) (P := E.P) hm hU hK hbν hXU hG a c Q hQ hQn F
      hF hFP hFT
  rw [profileLaplacian_momentPolynomial X a m (fun c => hint _ _ c) (fun c => hint _ _ c)
    (fun c => hint' _ c) (fun c => hint' _ c), C_mul', EntropyHarmonic.coeffNorm_smul,
    Real.norm_natCast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((rotorCoeffNorm_words_le _).trans ?_) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun c _ => hword c).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hB : 0 ≤ (b ^ ν) ^ m * (2 * (Ct * b^(-M)) + Ct * G) := by
    have : 0 ≤ b^(-M) := Real.rpow_nonneg hb0.le _
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hbν) _) (by positivity)
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hB
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- The error of one word after restoring the scale. -/
theorem restored_error_le {q w Ct G B K : ℝ} {m : ℕ} (hCt : 0 ≤ Ct)
    (hG : 0 ≤ G) (hB : q ^ m ≤ B) (hK : q ^ m * w ≤ K) :
    q ^ m * (2 * (Ct * w) + Ct * G) ≤ B * (Ct * G) + 2 * Ct * K := by
  have h1 := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2 * Ct by linarith)
  have h2 := mul_le_mul_of_nonneg_right hB (mul_nonneg hCt hG)
  nlinarith

/-- Summing over the labels, with the count of the words. -/
theorem sum_le_of_words {A : Type*} [Fintype A] {m : ℕ} {a : A → ℝ} (n : ℕ)
    (hcard : Fintype.card A ≤ m) {E₀ : ℝ} (hE₀ : 0 ≤ E₀) (h1 : m = 1 → ∀ i, a i = 0)
    (h2 : 2 ≤ m → ∀ i, a i ≤ ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * n) ^ (m - 2) * E₀) :
    ∑ i, a i ≤ (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * n) ^ (m - 2) * E₀ := by
  have hcoef : 0 ≤ ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * n) ^ (m - 2) * E₀ :=
    mul_nonneg (by positivity) hE₀
  have hbound : ∀ i, a i ≤ ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * n) ^ (m - 2) * E₀ := by
    intro i
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨i⟩
      exact (h1 (by omega) i).le.trans hcoef
    · exact h2 hm2 i
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hbound i).trans ?_
  rw [Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hcoef).trans (le_of_eq ?_)
  ring

/-- The traces in all arguments together, after restoring the scale. For `m = 1` they vanish. -/
theorem sum_rotorCoeffNorm_laplacian_le {r : Cal.Rules} {E : Reference D true} (hE : E.Valid r)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P) (i : Fin (s.J+1))
    {A : Type*} [Fintype A] [DecidableEq A] (y : A → s.LevelSite true i) {m : ℕ}
    (hm : 0 < m) (hcard : Fintype.card A ≤ m) {Ct At M : ℝ} (hCt : 0 ≤ Ct)
    (htr : TraceEstimate r E i (m+1) Ct At M)
    (hsep : ∀ a b : A, a ≠ b → (D.b i.val)^At ≤ siteDist (y a) (y b))
    (X : Run s true → EuclideanSpace ℝ (A × Fin s.n))
    (hX : ∀ z a h, X z (a, h) = z.X hs i (y a) h) {G : ℝ} (hG0 : 0 ≤ G)
    (hG : ∀ l < m, ∀ w : Fin l → A × Fin s.n,
      |gap E.P (E.T0 T) fun z => ∏ j, X z (w j)| ≤ G) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hbB : ((D.b i.val) ^ spinNu s.n 1) ^ m ≤ B)
    (hbK : ((D.b i.val) ^ spinNu s.n 1) ^ m * (D.b i.val)^(-M) ≤ K) :
    ∑ a, rotorCoeffNorm (profileLaplacian a (momentPolynomial E.P (E.T0 T) X m)) ≤
      (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * s.n) ^ (m - 2) *
        (B * (Ct * G) + 2 * Ct * K) := by
  have hb0 : 0 ≤ D.b i.val := zero_le_one.trans (CalScalarLong.one_le_strength hE i)
  have hinner := restored_error_le hCt hG0 hbB hbK
  have hE₀ : 0 ≤ B * (Ct * G) + 2 * Ct * K :=
    add_nonneg (mul_nonneg hB (mul_nonneg hCt hG0)) (mul_nonneg (by linarith) hK)
  refine sum_le_of_words (a := fun a : A =>
    rotorCoeffNorm (profileLaplacian a (momentPolynomial E.P (E.T0 T) X m)))
    s.n hcard hE₀ (fun h1 a => ?_) (fun hm2 a => ?_)
  · subst h1
    rw [profileLaplacian_momentPolynomial_one]
    simp [rotorCoeffNorm]
  · exact (rotorCoeffNorm_laplacian_le hE T hT i y hm2 hcard hCt htr hsep X hX hG a).trans
      (mul_le_mul_of_nonneg_left hinner (by positivity))

end SigmaModel.TiltSeparatedTrace
