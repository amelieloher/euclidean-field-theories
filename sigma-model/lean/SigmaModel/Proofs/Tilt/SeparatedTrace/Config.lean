module

public import SigmaModel.Proofs.Entropy.Harmonic.Cone
public import SigmaModel.Proofs.Tilt.SeparatedTrace.Mean

/-!
# Test families and the estimate in one experiment (P2:L5398–5416)

The profiles of the cone inequality and the words of lower degree are fixed before the
experiment, at the dimension of the rules. In one experiment at depth `l`, with offsets separated
by `(H+l)^(P+1)`, the strengths are comparable with `H+l` and the spatial mean of the coefficient
norm is bounded with constants which do not depend on the experiment.
-/

public section

open MeasureTheory MvPolynomial SigmaModel.Compact SigmaModel.Stiff SigmaModel.Tilt

namespace SigmaModel.TiltSeparatedTrace

open Cal

/-- A profile at the dimension `d`, read at every dimension. -/
@[expose] noncomputable def profileFamily {A : Type*} {d : ℕ} (u : A × Fin d → ℝ) (n : ℕ) :
    A × Fin n → ℝ := fun p => if h : n = d then u (p.1, Fin.cast h p.2) else 0

theorem profileFamily_self {A : Type*} {d : ℕ} (u : A × Fin d → ℝ) :
    profileFamily u d = u := by
  funext p
  simp [profileFamily]

/-- The monomial of a word at the dimension `d`, read at every dimension. -/
@[expose] noncomputable def wordFamily {A : Type*} {d k : ℕ} (w : Fin k → A × Fin d) (n : ℕ) :
    MvPolynomial (A × Fin n) ℝ :=
  if h : d = n then ∏ i, X ((w i).1, Fin.cast h (w i).2) else 0

theorem wordFamily_isHomogeneous {A : Type*} {d k : ℕ} (w : Fin k → A × Fin d) (n : ℕ) :
    (wordFamily w n).IsHomogeneous k := by
  unfold wordFamily
  by_cases h : d = n
  · rw [dite_eq_left h]
    have h' := IsHomogeneous.prod Finset.univ
      (fun i => (X ((w i).1, Fin.cast h (w i).2) : MvPolynomial (A × Fin n) ℝ))
      (fun _ => 1) fun _ _ => isHomogeneous_X ℝ _
    simpa using h'
  · rw [dite_eq_right h]
    exact isHomogeneous_zero _ _ _

theorem eval_wordFamily {A : Type*} {d n k : ℕ} (hn : n = d) (w : Fin k → A × Fin n)
    (v : A × Fin n → ℝ) :
    eval v (wordFamily (fun j => ((w j).1, Fin.cast hn (w j).2)) n) = ∏ j, v (w j) := by
  subst hn
  simp [wordFamily, map_prod]

/-- The cone inequality at a dimension equal to the one where the profiles were chosen. -/
theorem cone_transport {A : Type*} [Fintype A] {d n m : ℕ} (hn : n = d) {Cc C : ℝ}
    (hC : Cc ≤ C) (U : Finset (A × Fin d → ℝ))
    (h : ∀ Q : MvPolynomial (A × Fin d) ℝ, Q.IsHomogeneous m →
      rotorCoeffNorm Q ≤ Cc * ((∑ u ∈ U, max (eval u Q) 0) +
        ∑ a, rotorCoeffNorm (profileLaplacian a Q)))
    (Q : MvPolynomial (A × Fin n) ℝ) (hQ : Q.IsHomogeneous m) :
    rotorCoeffNorm Q ≤ C * ((∑ u ∈ U, max (eval (profileFamily u n) Q) 0) +
      ∑ a, rotorCoeffNorm (profileLaplacian a Q)) := by
  subst hn
  simp only [profileFamily_self]
  refine (h Q hQ).trans (mul_le_mul_of_nonneg_right hC ?_)
  exact add_nonneg (Finset.sum_nonneg fun _ _ => le_max_right _ _)
    (Finset.sum_nonneg fun _ _ => EntropyHarmonic.coeffNorm_nonneg _)

/-- The number of words of degree below `m` over `a` labels in dimension `d`. -/
@[expose] def wordCount (a d m : ℕ) : ℕ :=
  Fintype.card (Σ k : Fin m, (Fin k.val → Fin a × Fin d))

theorem card_words (A : Type*) [Fintype A] [DecidableEq A] (d m : ℕ) :
    Fintype.card (Σ k : Fin m, (Fin k.val → A × Fin d)) = wordCount (Fintype.card A) d m := by
  unfold wordCount
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]

/-- The estimate in one experiment. All constants on the right depend only on the rules, `H`, the
depth, the degree and the number of offsets. -/
theorem config_bound {s : Schedule} {hs : s.Valid} {D : Chain s hs} {r : Cal.Rules}
    {E : Reference D true} (hE : E.Valid r) (hrCL : 0 < r.CL) {H CL : ℝ} (hCL : CL = max r.CL 1)
    (hsH : s.H = H) (hH : 1 ≤ H) (l : ℕ) (hl : l ≤ s.J) {P : ℕ} (hP : CL^P ≤ H + l)
    {Ct At M ν : ℝ} (hCt : 0 ≤ Ct) (hAt : 0 ≤ At) (hAtP : At ≤ P) (A : Finset (Site 0 0))
    {m : ℕ} (hm : 0 < m) (hcard : A.card ≤ m) (hν : ν = spinNu r.n 1) (hM : M = ν * m + 2)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (H+l)^(P+1) ≤ siteDist a b)
    (o : s.LevelSite true (Fin.last s.J)) (h : ℕ)
    (hh : (A ×ˢ A).sup (fun p => siteDist p.1 p.2) + 1 ≤ h) (hside : 2*h ≤ s.sideAt true s.J)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    (htr : ∀ i : Fin (s.J+1), depth i = l → TraceEstimate r E i (m+1) Ct At M)
    {ι : Type*} (U : Finset ι) (u : ι → A × Fin s.n → ℝ) {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcone : ∀ Q : MvPolynomial (A × Fin s.n) ℝ, Q.IsHomogeneous m →
      rotorCoeffNorm Q ≤ Cc * ((∑ v ∈ U, max (eval (u v) Q) 0) +
        ∑ a, rotorCoeffNorm (profileLaplacian a Q)))
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hpos : ∀ v ∈ U, positiveGap E.P (E.T0 T) (square o h)
      (fun x z => runTest hs l hl A (u v) x z ^ m) ≤ δ₁)
    (hlow : ∀ k < m, ∀ w : Fin k → A × Fin s.n, meanGap E.P (E.T0 T) (square o h)
      (fun x z => ∏ j, runProfile hs l hl A x z (w j)) ≤ δ₂)
    {N B : ℝ} (hN : N = (m : ℝ) * ((m * (m - 1) : ℕ) : ℝ) * ((m : ℝ) * r.n) ^ (m - 2))
    (hB : B = (CL * (H + l)) ^ (ν * m)) :
    (∑ x ∈ square o h,
        rotorCoeffNorm (momentPolynomial E.P (E.T0 T) (runProfile hs l hl A x) m)) /
        (square o h).card ≤
      Cc * (N * (2 * Ct * (CL^2 * (H+l)^(-2 : ℝ)))) + Cc * (U.card * δ₁) +
        Cc * (N * (B * Ct)) * (wordCount A.card r.n m * δ₂) := by
  have hsn : s.n = r.n := hE.1.1
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hHl : 1 ≤ H + l := le_add_of_le_of_nonneg hH (Nat.cast_nonneg _)
  have hHl0 : 0 < H + l := zero_lt_one.trans_le hHl
  have hCL1 : 1 ≤ CL := hCL ▸ le_max_right _ _
  have hdepth : depth (levelAt s l hl) = l := by
    simp only [depth, levelAt]
    omega
  have hb := strength_bounds hE hrCL (levelAt s l hl) hdepth hsH hH0
  rw [← hCL] at hb
  have hb0 : 0 < D.b (levelAt s l hl).val :=
    zero_lt_one.trans_le (CalScalarLong.one_le_strength hE _)
  have hνs : ν = spinNu s.n 1 := by rw [hν, hsn]
  have hν0 : 0 ≤ ν := hνs ▸ SpinPredictionBounds.spinNu_nonneg hs.1
  have hpow := strength_powers (m := m) hb0 hHl0 hb.1 hb.2 hν0 hM
  have hbB : (D.b (levelAt s l hl).val ^ spinNu s.n 1) ^ m ≤ B := by
    rw [← hνs, hB]
    exact hpow.2
  have hbK : (D.b (levelAt s l hl).val ^ spinNu s.n 1) ^ m *
      D.b (levelAt s l hl).val ^ (-M) ≤ CL^2 * (H+l)^(-2 : ℝ) := by
    rw [← hνs]
    exact hpow.1
  have hB0 : 0 ≤ B := hB ▸ Real.rpow_nonneg (mul_nonneg (zero_le_one.trans hCL1) hHl0.le) _
  have hK0 : 0 ≤ CL^2 * (H+l)^(-2 : ℝ) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hHl0.le _)
  have hsites : ∀ (x : s.LevelSite true (Fin.last s.J)) (a c : A), a ≠ c →
      (D.b (levelAt s l hl).val) ^ At ≤
        siteDist (placed s.L l x a.1 : s.LevelSite true (levelAt s l hl))
          (placed s.L l x c.1) := by
    intro x a c hac
    rw [siteDist_anchor hs _ l x A hh hside]
    exact (rpow_le_of_large hb0.le hb.1 hCL1 hHl hAt hAtP hP).trans
      (hsep a.1 a.2 c.1 c.2 (Subtype.coe_injective.ne hac))
  have hmean := mean_bound hE T hT l hl A hm hcard (square o h) hCt
    (htr (levelAt s l hl) hdepth) hsites hB0 hK0 hbB hbK U u hCc hcone hδ₁ hδ₂ hpos hlow
  have hwords : Fintype.card (Σ k : Fin m, (Fin k.val → A × Fin s.n)) =
      wordCount A.card r.n m := by
    rw [card_words, Fintype.card_coe, hsn]
  have hcast : (s.n : ℝ) = (r.n : ℝ) := congrArg Nat.cast hsn
  rw [hwords, hcast, ← hN] at hmean
  exact hmean

/-- The thresholds `δ₁`, `δ₂` turn the estimate in one experiment into the stated one. -/
theorem final_bound {X Cc N Ct K C Z δ κ δ₁ δ₂ u w : ℝ} (hCc : 0 < Cc) (hZ : 0 ≤ Z)
    (hκ : 0 ≤ κ) (hδ : 0 < δ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hX : X ≤ Cc * (N * (2 * Ct * (K * Z))) + Cc * (u * δ₁) + κ * (w * δ₂))
    (hC : C = 2 * Cc * N * Ct * K + 1) (h₁ : δ₁ = δ / (2 * (Cc * (u + 1))))
    (h₂ : δ₂ = δ / (2 * (κ * w + 1))) : X ≤ C * Z + δ := by
  have h1 : Cc * (u * δ₁) ≤ δ / 2 := by
    rw [h₁, ← mul_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (mul_pos two_pos (mul_pos hCc (by linarith))) two_pos]
    have := mul_pos hδ hCc
    nlinarith
  have h2 : κ * (w * δ₂) ≤ δ / 2 := by
    have h0 : 0 ≤ κ * w := mul_nonneg hκ hw
    rw [h₂, ← mul_assoc, ← mul_div_assoc,
      div_le_div_iff₀ (mul_pos two_pos (by linarith)) two_pos]
    nlinarith
  have h3 : Cc * (N * (2 * Ct * (K * Z))) = C * Z - Z := by
    rw [hC]
    ring
  linarith

end SigmaModel.TiltSeparatedTrace
