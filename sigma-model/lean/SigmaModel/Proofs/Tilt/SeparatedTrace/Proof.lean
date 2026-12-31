module

public import SigmaModel.Statements.Tilt.Moments
public import SigmaModel.Statements.Tilt.LargeRules
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Uniform
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Config

/-!
# `TiltSeparatedTrace`, P2:L5398–5416

The coefficient norm of the moment discrepancy is bounded by its positive parts at finitely many
admissible profiles and by its traces (`EntropyHarmonicCone`, proved). The positive parts vanish
in spatial mean by `TiltPositive`. At separated sites each trace is reduced to moments of lower
degree by `CalTrace`, with error `C (H+l)^(-2)`, and those vanish by the induction hypothesis.

The two statements `TiltPositive` and `CalTrace` are hypotheses of `TiltSeparatedTrace.proof_of`.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

open Cal

/-- The thresholds at one depth and one finite set of offsets. -/
theorem uniform_bound (r : Cal.Rules) (hrCL : 0 < r.CL) {H CL : ℝ} (hCL : CL = max r.CL 1)
    (hH : 1 ≤ H) {m : ℕ} (hm : 0 < m) (low : ∀ k < m, DegreeMoments r H k)
    {Ct At M ν Cc C N : ℝ} (hCt : 0 < Ct) (hAt : 0 < At) (hν : ν = spinNu r.n 1)
    (hM : M = ν * m + 2) (hCc : 0 < Cc)
    (hN : N = (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * r.n) ^ (m - 2))
    (hC : C = 2 * Cc * N * Ct * CL^2 + 1) {P : ℕ} (hAtP : At ≤ P) (l : ℕ) (hP : CL^P ≤ H + l)
    (htr : ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ i : Fin (s.J+1), depth i = l → TraceEstimate r E i (m+1) Ct At M)
    (A : Finset (Site 0 0)) (hA : A.Nonempty) (hcard : A.card ≤ m)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (H+l)^(P+1) ≤ siteDist a b)
    (U : Finset (A × Fin r.n → ℝ))
    (hcone : ∀ Q : MvPolynomial (A × Fin r.n) ℝ, Q.IsHomogeneous m →
      rotorCoeffNorm Q ≤ Cc * ((∑ u ∈ U, max (eval u Q) 0) +
        ∑ a, rotorCoeffNorm (profileLaplacian a Q)))
    (hpos : ∀ u ∈ U, ∀ δ : ℝ, 0 < δ →
      UniformTilts r H l fun s hs _ E hj T o h =>
        positiveGap E.P (E.T0 T) (square o h)
          (fun x z => runTest hs l hj A (profileFamily u s.n) x z ^ m) ≤ δ)
    (δ : ℝ) (hδ : 0 < δ) :
    UniformTilts r H l fun _ hs _ E hl T o h =>
      (∑ x ∈ square o h,
        rotorCoeffNorm (momentPolynomial E.P (E.T0 T)
          (runProfile hs l hl A x) m)) / (square o h).card ≤
          C*(H+l)^(-2 : ℝ) + δ := by
  have hHl : 1 ≤ H + l := le_add_of_le_of_nonneg hH (Nat.cast_nonneg _)
  have hHl0 : 0 < H + l := zero_lt_one.trans_le hHl
  have hCL0 : 0 < CL := zero_lt_one.trans_le (hCL ▸ le_max_right _ _)
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨B, hBdef⟩ : ∃ y : ℝ, y = (CL * (H + l)) ^ (ν * m) := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ Real.rpow_nonneg (mul_nonneg hCL0.le hHl0.le) _
  obtain ⟨κ, hκdef⟩ : ∃ y : ℝ, y = Cc * (N * (B * Ct)) := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := hκdef ▸ mul_nonneg hCc.le (mul_nonneg hN0 (mul_nonneg hB hCt.le))
  obtain ⟨n, hn⟩ : ∃ y : ℕ, y = wordCount A.card r.n m := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁⟩ : ∃ y : ℝ, y = δ / (2 * (Cc * (U.card + 1))) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by
    rw [hδ₁]
    exact div_pos hδ (mul_pos two_pos (mul_pos hCc (by positivity)))
  obtain ⟨δ₂, hδ₂⟩ : ∃ y : ℝ, y = δ / (2 * (κ * n + 1)) := ⟨_, rfl⟩
  have hδ₂0 : 0 < δ₂ := by
    rw [hδ₂]
    have : 0 ≤ κ * n := mul_nonneg hκ (Nat.cast_nonneg _)
    exact div_pos hδ (mul_pos two_pos (by linarith))
  have h₁ := uniformTilts_finset (r := r) (H := H) (j := l) U
    (F := fun u s hs _ E hj T o h => positiveGap E.P (E.T0 T) (square o h)
      (fun x z => runTest hs l hj A (profileFamily u s.n) x z ^ m) ≤ δ₁)
    fun u hu => hpos u hu δ₁ hδ₁0
  have h₂ := uniformTilts_finset (r := r) (H := H) (j := l)
    (Finset.univ : Finset (Σ k : Fin m, (Fin k.val → A × Fin r.n)))
    (F := fun w s hs _ E hj T o h => meanGap E.P (E.T0 T) (square o h)
      (fun x z => eval (runProfile hs l hj A x z) (wordFamily w.2 s.n)) ≤ δ₂)
    fun w _ => low w.1.val w.1.isLt l A hA (wordFamily w.2) (wordFamily_isHomogeneous w.2)
      δ₂ hδ₂0
  refine uniformTilts_mono (uniformTilts_and h₁ h₂)
    ((A ×ˢ A).sup (fun p => siteDist p.1 p.2) + 1) ?_
  intro s hs D hsH hl E hE o h hh hside T _ hT hg
  have hsn : s.n = r.n := hE.1.1
  have hlow : ∀ k < m, ∀ w : Fin k → A × Fin s.n, meanGap E.P (E.T0 T) (square o h)
      (fun x z => ∏ j, runProfile hs l hl A x z (w j)) ≤ δ₂ := by
    intro k hk w
    have h := hg.2 ⟨⟨k, hk⟩, fun j => ((w j).1, Fin.cast hsn (w j).2)⟩ (Finset.mem_univ _)
    simp only [eval_wordFamily hsn] at h
    exact h
  have hmean := config_bound hE hrCL hCL hsH hH l hl hP hCt.le hAt.le hAtP A hm hcard hν hM
    hsep o h hh hside T hT (htr s hs D hsH E hE) U (fun u => profileFamily u s.n) hCc.le
    (cone_transport hsn le_rfl U hcone) hδ₁0.le hδ₂0.le hg.1 hlow hN hBdef
  rw [← hκdef, ← hn] at hmean
  exact final_bound hCc (Real.rpow_nonneg hHl0.le _) hκ hδ (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) hmean hC hδ₁ hδ₂

/-- The separated trace bound at one set of rules. -/
theorem of_rules (r : Cal.Rules) (hr : r.Valid)
    (hpos : ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ k < m, DegreeMoments r H k) →
      ∀ (j : ℕ) (A : Finset (Site 0 0)), A.Nonempty →
      ∀ u : (n : ℕ) → A × Fin n → ℝ, AdmissibleProfile (u r.n) →
      ∀ δ : ℝ, 0 < δ →
        UniformTilts r H j fun s hs _ E hj T o h =>
          positiveGap E.P (E.T0 T) (square o h)
            (fun x z => runTest hs j hj A (u s.n) x z ^ m) ≤ δ)
    (htr : ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ a₀ : ℕ, 2 ≤ a₀ →
      ∀ M : ℝ, 0 < M →
      ∃ C A₀ : ℝ, 0 < C ∧ 0 < A₀ ∧ ∃ j₀ : ℕ,
      ∀ (s : Schedule) (hs : s.Valid) (D : Chain s hs), s.H = H →
      ∀ E : Reference D true, E.Valid r →
      ∀ i : Fin (s.J+1), j₀ ≤ depth i → TraceEstimate r E i a₀ C A₀ M) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ m : ℕ, 0 < m →
      (∀ k < m, DegreeMoments r H k) →
    ∃ (C : ℝ) (A₀ l₀ : ℕ), 0 < C ∧ 0 < A₀ ∧
    ∀ l ≥ l₀, ∀ A : Finset (Site 0 0), A.Nonempty → A.card ≤ m →
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → (H+l)^A₀ ≤ siteDist a b) →
      ∀ δ : ℝ, 0 < δ →
        UniformTilts r H l fun _ hs _ E hl T o h =>
          (∑ x ∈ square o h,
            rotorCoeffNorm (momentPolynomial E.P (E.T0 T)
              (runProfile hs l hl A x) m)) / (square o h).card ≤
              C*(H+l)^(-2 : ℝ) + δ := by
  have hn : 3 ≤ r.n := hr.1
  have hrCL : 0 < r.CL := by
    unfold Cal.Rules.Valid at hr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hr
    exact h
  obtain ⟨H₁, hH₁, hpos⟩ := hpos
  obtain ⟨H₂, _, htr⟩ := htr
  refine ⟨max H₁ H₂, hH₁.trans (le_max_left _ _), fun H hH m hm low => ?_⟩
  have hH1 : 1 ≤ H := hH₁.trans ((le_max_left _ _).trans hH)
  -- the cone constants, uniform in the number of offsets
  have hcone := fun k => EntropyHarmonicCone.proof r.n m k hn hm
  choose Cc hCc hcone using hcone
  obtain ⟨Ccone, hCcone⟩ : ∃ y : ℝ, y = ∑ k ∈ Finset.range (m+1), Cc k := ⟨_, rfl⟩
  have hCc0 : 0 < Ccone :=
    hCcone ▸ Finset.sum_pos (fun k _ => hCc k) Finset.nonempty_range_add_one
  have hCle : ∀ k ≤ m, Cc k ≤ Ccone := fun k hk => hCcone ▸
    Finset.single_le_sum (f := Cc) (fun i _ => (hCc i).le) (Finset.mem_range.mpr (by omega))
  obtain ⟨ν, hν⟩ : ∃ y : ℝ, y = spinNu r.n 1 := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := hν ▸ SpinPredictionBounds.spinNu_nonneg hn
  obtain ⟨M, hM⟩ : ∃ y : ℝ, y = ν * m + 2 := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    have : 0 ≤ ν * m := mul_nonneg hν0 (Nat.cast_nonneg _)
    linarith
  obtain ⟨Ct, At, hCt, hAt, j₀, htr⟩ :=
    htr H ((le_max_right _ _).trans hH) (m+1) (by omega) M hM0
  obtain ⟨CL, hCL⟩ : ∃ y : ℝ, y = max r.CL 1 := ⟨_, rfl⟩
  have hCL0 : 0 < CL := zero_lt_one.trans_le (hCL ▸ le_max_right _ _)
  obtain ⟨P, hPdef⟩ : ∃ y : ℕ, y = ⌈At⌉₊ := ⟨_, rfl⟩
  have hAtP : At ≤ P := hPdef ▸ Nat.le_ceil At
  obtain ⟨N, hN⟩ : ∃ y : ℝ,
      y = (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * r.n) ^ (m - 2) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨C, hC⟩ : ∃ y : ℝ, y = 2 * Ccone * N * Ct * CL^2 + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by
    rw [hC]
    have : 0 ≤ 2 * Ccone * N * Ct * CL^2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCc0.le) hN0) hCt.le)
        (sq_nonneg _)
    linarith
  refine ⟨C, P+1, max j₀ ⌈CL^P⌉₊, hC0, Nat.succ_pos _,
    fun l hl A hA hcard hsep δ hδ => ?_⟩
  have hPl : CL^P ≤ H + l := by
    have h1 : CL^P ≤ (⌈CL^P⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈CL^P⌉₊ : ℝ) ≤ l := by exact_mod_cast (le_max_right _ _).trans hl
    linarith
  obtain ⟨U, hU, hcone⟩ := hcone A.card A (Fintype.card_coe A)
  have hcone' : ∀ Q : MvPolynomial (A × Fin r.n) ℝ, Q.IsHomogeneous m →
      rotorCoeffNorm Q ≤ Ccone * ((∑ u ∈ U, max (eval u Q) 0) +
        ∑ a, rotorCoeffNorm (profileLaplacian a Q)) := by
    intro Q hQ
    refine (hcone Q hQ).trans (mul_le_mul_of_nonneg_right (hCle _ hcard) ?_)
    exact add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
      (Finset.sum_nonneg fun _ _ => EntropyHarmonic.coeffNorm_nonneg _)
  exact uniform_bound r hrCL hCL hH1 hm low hCt hAt hν hM hCc0 hN hC hAtP l hPl
    (fun s hs D hsH E hE i hi => htr s hs D hsH E hE i
      (hi ▸ (le_max_left _ _).trans hl)) A hA hcard hsep U hcone'
    (fun u hu δ' hδ' => hpos H ((le_max_left _ _).trans hH) m hm low l A hA (profileFamily u)
      (by rw [profileFamily_self]; exact hU u hu) δ' hδ') δ hδ

end SigmaModel.TiltSeparatedTrace

namespace SigmaModel

open TiltSeparatedTrace

/-- `TiltSeparatedTrace`, P2:L5398–5416, from the positive part estimate and the separated trace
estimate. -/
theorem TiltSeparatedTrace.proof_of (positive : TiltPositive.Stmt) (trace : CalTrace.Stmt) :
    TiltSeparatedTrace.Stmt := by
  unfold TiltPositive.Stmt at positive
  unfold CalTrace.Stmt at trace
  unfold TiltSeparatedTrace.Stmt
  refine Tilt.forLargeRules_mono (fun r hr h => of_rules r hr h.1 h.2)
    (Tilt.forLargeRules_and positive (Tilt.calRules_mono (fun _ _ h _ => h) trace))

end SigmaModel
