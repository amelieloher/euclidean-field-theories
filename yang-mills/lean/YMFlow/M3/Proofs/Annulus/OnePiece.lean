module

public import YMFlow.M3.Proofs.Annulus.LineTail

/-!
# l.annulus, helper: the estimate of one piece of a cubic graph (B:974-986)

For a family of lines `G R x` (the lines may depend on the separation `x` of the centres) with a weight `ψ R`,
line data `F` which agree with the lattice lines on the region of a line (`AgreeR`), of polynomial growth
(`LineGrowth`, uniformly in `R` up to a factor `(1 + R)^a`), supported in `|x| ≤ κ(R + d + d')` and such that the cutoff
`cutF` is one on their support unless the offsets are large (`R ≤ κ(d + d')`), each piece of the cubic graph
(`Reindex.piece`) is the sum over the shapes `δ` of the leading integrals `∫ lead gF x M M'` (`M`, `M'` the first
moments of the vertices) up to `C R⁻¹(log R)³` (`piece_bound`): `two_sum` for the cut part (`piece_est`) and
`tail_large` for the rest.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {N : ℕ}

/-! ## The cutoffs -/

section Cutoffs

variable {χ : ℝ → ℝ}

lemma chiR_mem (hχ : IsCutoff χ) (R : ℝ) (x : Dir → ℝ) : 0 ≤ chiR χ R x ∧ chiR χ R x ≤ 1 :=
  hχ.2.1 _ (div_nonneg (YMFlow.Lib.Misc.esq_nonneg x) (sq_nonneg R))

lemma cutF_mem (hχ : IsCutoff χ) (R : ℝ) (p : Sp3) : 0 ≤ cutF χ R p ∧ cutF χ R p ≤ 1 := by
  have h1 := chiR_mem hχ (4 * R) p.1
  have h2 := chiR_mem hχ (R / 8) p.1
  have h3 : 0 ≤ thetaR χ R p.2.1 p.2.2 ∧ thetaR χ R p.2.1 p.2.2 ≤ 1 :=
    hχ.2.1 _ (div_nonneg (by have := osq_nonneg p.2.1; have := osq_nonneg p.2.2; positivity) (sq_nonneg R))
  have he : 0 ≤ etaR χ R p.1 ∧ etaR χ R p.1 ≤ 1 := by
    unfold etaR
    constructor
    · exact mul_nonneg h1.1 (by linarith)
    · nlinarith
  unfold cutF
  constructor
  · exact mul_nonneg he.1 h3.1
  · nlinarith

lemma abs_one_sub_cutF_le (hχ : IsCutoff χ) (R : ℝ) (p : Sp3) : |1 - cutF χ R p| ≤ 1 := by
  have := cutF_mem hχ R p
  rw [abs_le]; constructor <;> linarith

lemma osq_le (U : Fin 3 → Dir → ℝ) : osq U ≤ 12 * ‖U‖ ^ 2 := by
  unfold osq
  calc ∑ b, ∑ a, U b a ^ 2 ≤ ∑ _b : Fin 3, ∑ _a : Dir, ‖U‖ ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => by
          have h : |U b a| ≤ ‖U‖ := by
            rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (U b) a).trans (norm_le_pi_norm U b)
          nlinarith [abs_nonneg (U b a), sq_abs (U b a)]
    _ = 12 * ‖U‖ ^ 2 := by simp; ring

/-- The cutoff is one where `R/4 ≤ |x| ≤ 4R` and the offsets are at most `R/2048`. -/
lemma cutF_one (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {p : Sp3} (h1 : R / 4 ≤ enorm4 p.1)
    (h2 : enorm4 p.1 ≤ 4 * R) (h3 : ‖p.2.1‖ ≤ R / 2048) (h4 : ‖p.2.2‖ ≤ R / 2048) : cutF χ R p = 1 := by
  unfold cutF
  rw [etaR_one hχ hR h1 h2, thetaR_one hχ hR, one_mul]
  have k1 := osq_le p.2.1
  have k2 := osq_le p.2.2
  have k3 : ‖p.2.1‖ ^ 2 ≤ (R / 2048) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have k4 : ‖p.2.2‖ ^ 2 ≤ (R / 2048) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  nlinarith

/-- Where the cutoff is not one but `R/4 ≤ |x| ≤ 4R`, the offsets are large: `R ≤ 2048(d + d')`. -/
lemma large_of_cutF_ne (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) {w : WCfg} (h1 : R / 4 ≤ enorm4 (pOf w).1)
    (h2 : enorm4 (pOf w).1 ≤ 4 * R) (h : cutF χ R (pOf w) ≠ 1) :
    R ≤ 2048 * (vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) := by
  by_contra hc
  rw [not_le] at hc
  have a1 := norm_U_le w
  have a2 := norm_U'_le w
  have b1 := vdS_nonneg w.1.1 w.2.1.1
  have b2 := vdS_nonneg w.1.2 w.2.1.2
  exact h (cutF_one hχ hR h1 h2 (by linarith) (by linarith))

end Cutoffs

/-! ## The first moments -/

/-- The first moment of a vertex: `Σ_s [tⁿ]Φ'''(shape)(u_α)·(offsets of the slots)`. -/
def Mo {c₀ : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c₀ Cj) (X : Lie N) (δ : D3) (α : Fin 3 → LieIdx N) (n : Fin 3) :
    Fin 3 → Dir → ℝ :=
  ∑' s, wgt W X δ α n s • offE δ s

/-- The facts on the weights (`Weights.weights`) for one local term and one unit vector. -/
def WgtFacts {c₀ : ℝ} {Cj : ℕ → ℝ} (W : LocalTerms N c₀ Cj) (X : Lie N) (c A : ℝ) : Prop :=
  ∀ (δ : D3) (α : Fin 3 → LieIdx N) (n : Fin 3),
    (Summable fun s => |wgt W X δ α n s| * Real.exp (c * vdS δ s)) ∧
    ∑' s, |wgt W X δ α n s| * Real.exp (c * vdS δ s) ≤ A ∧
    (Summable fun s => |wgt W X δ α n s| * (1 + ‖offE δ s‖) ^ 3) ∧
    ∑' s, |wgt W X δ α n s| * (1 + ‖offE δ s‖) ^ 3 ≤ A ∧
    ∑' s, wgt W X δ α n s = 0

/-! ## The hypotheses on a family of lines -/

/-- **The hypotheses on the lines of a cubic graph** at the colours `q`, `r` and the order `n` of the lines. -/
def LineHyp (χ : ℝ → ℝ) (X : Lie N) (ψ : ℝ → (Dir → ℝ) → ℝ)
    (G : ℝ → (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (F : LineDataD N) (Kψ Kg : ℝ) (m a : ℕ) (κ : ℝ) : Prop :=
  BdR (OA (1 / 9) 9) 0 0 ψ ∧ (∀ R, 32 ≤ R → ∀ x, |ψ R x| ≤ Kψ) ∧
  (∀ i i' b γ ρ, BdT OL (-2) 1 (fun R w => F i i' b R w γ ρ)) ∧
  (∀ R, 32 ≤ R → AgreeR X R (G R) F) ∧ 0 ≤ Kg ∧
  (∀ R, 32 ≤ R → LineGrowth X (G R) (Kg * (1 + R) ^ a) m) ∧ 1 ≤ κ ∧
  ∀ R, 32 ≤ R → ∀ (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg), lineP X (ψ R) (G R) q r n w ≠ 0 →
    ‖(pOf w).1‖ ≤ κ * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) ∧
    (cutF χ R (pOf w) ≠ 1 → R ≤ κ * (vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2))

/-! ## One shape -/

section Delta

variable {c₀ : ℝ} {Cj : ℕ → ℝ} {W : LocalTerms N c₀ Cj} {X : Lie N} {χ : ℝ → ℝ}
  {ψ : ℝ → (Dir → ℝ) → ℝ} {G : ℝ → (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)} {F : LineDataD N}
  {Kψ Kg κ : ℝ} {m a : ℕ}

/-- The tail data of a piece with the shapes `δ`. -/
def tdat (W : LocalTerms N c₀ Cj) (X : Lie N) (δ : D3 × D3) (q r : Fin 3 → LieIdx N) (n₁ n₂ : Fin 3) :
    TailData (Pt ℤ × Pt ℤ) (Pt ℤ × Pt ℤ) where
  a := wgt W X δ.1 q n₁
  a' := wgt W X δ.2 r n₂
  d := vdS δ.1
  d' := vdS δ.2
  cv s s' := cen δ.1 s - cen δ.2 s'
  hd := vdS_nonneg δ.1
  hd' := vdS_nonneg δ.2

lemma pOf_eq (w : WCfg) : pOf w = (ptR w.2.2 + (cen w.1.1 w.2.1.1 - cen w.1.2 w.2.1.2), offE w.1.1 w.2.1.1,
    offE w.1.2 w.2.1.2) := Prod.ext (pOf_fst w) rfl

/-- The lines of a piece grow polynomially in `R` and the sizes of the shapes, on their support. -/
lemma lineP_poly (hH : LineHyp χ X ψ G F Kψ Kg m a κ) {R : ℝ} (hR : 32 ≤ R) (q r : Fin 3 → LieIdx N) (n : Fin 3)
    (w : WCfg) : |lineP X (ψ R) (G R) q r n w| ≤
      Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * (Kg * (1 + R) ^ a) * 10 ^ m)) ^ 3 *
        (κ + 1) ^ (3 * (m + 4)) * (1 + R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) ^ (3 * (m + 4)) := by
  obtain ⟨-, hK, -, -, hKg, hG, hκ, hS⟩ := hH
  have hKψ : 0 ≤ Kψ := (abs_nonneg _).trans (hK R hR 0)
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hd := vdS_nonneg w.1.1 w.2.1.1
  have hd' := vdS_nonneg w.1.2 w.2.1.2
  have hKg' : 0 ≤ Kg * (1 + R) ^ a := mul_nonneg hKg (pow_nonneg (by linarith) _)
  set B : ℝ := Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * (Kg * (1 + R) ^ a) * 10 ^ m)
    with hB
  have hB0 : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcA) hKg') (pow_nonneg (by norm_num) _))
  set P : ℝ := 1 + R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2 with hP
  have hP0 : 0 ≤ P := by linarith
  have hk1 : 0 ≤ κ + 1 := by linarith
  by_cases h0 : lineP X (ψ R) (G R) q r n w = 0
  · rw [h0, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hKψ (pow_nonneg hB0 3)) (pow_nonneg hk1 _)) (pow_nonneg hP0 _)
  have hx := (hS R hR q r n w h0).1
  have hl1 : |lineP X (ψ R) (G R) q r n w| ≤ Kψ * B ^ 3 * Qw w ^ (3 * (m + 4)) :=
    lineP_le (hK R hR) hKg' (hG R hR) q r n w
  have hQ : Qw w ≤ (κ + 1) * P := by
    have e : (κ + 1) * P = κ * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) + (1 + vdS w.1.1 w.2.1.1 +
        vdS w.1.2 w.2.1.2) + R + κ := by simp only [hP]; ring
    rw [e]; unfold Qw; linarith
  have hQ' : Qw w ^ (3 * (m + 4)) ≤ (κ + 1) ^ (3 * (m + 4)) * P ^ (3 * (m + 4)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (le_trans zero_le_one (one_le_Qw w)) hQ _
  have e : Kψ * B ^ 3 * ((κ + 1) ^ (3 * (m + 4)) * P ^ (3 * (m + 4))) =
      Kψ * B ^ 3 * (κ + 1) ^ (3 * (m + 4)) * P ^ (3 * (m + 4)) := (mul_assoc _ _ _).symm
  exact (hl1.trans (mul_le_mul_of_nonneg_left hQ' (mul_nonneg hKψ (pow_nonneg hB0 3)))).trans_eq e

lemma arith1 {R : ℝ} (hR : 32 ≤ R) (n : Fin 3) {Cg S S' A : ℝ} (hCg : 0 ≤ Cg) (hS : 0 ≤ S) (hS' : 0 ≤ S')
    (hSA : S ≤ A) (hSA' : S' ≤ A) :
    (4 * (2 * (9 * R) + 3) ^ 4 + (2 * (9 * R)) ^ 4) * (Cg * (R ^ (-6 + 2 * ((n : ℕ) : ℤ)) * Real.log R ^ 3) *
      R⁻¹ ^ 3) * S * S' ≤ (4 * 19 ^ 4 + 18 ^ 4) * Cg * A * A * R⁻¹ * Real.log R ^ 3 := by
  have hR0 : 0 < R := by linarith
  have hn : -6 + 2 * ((n : ℕ) : ℤ) ≤ -2 := by have := n.isLt; omega
  have hz : R ^ (-6 + 2 * ((n : ℕ) : ℤ)) ≤ (R ^ 2)⁻¹ := by
    calc R ^ (-6 + 2 * ((n : ℕ) : ℤ)) ≤ R ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by linarith) hn
      _ = (R ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hP : 4 * (2 * (9 * R) + 3) ^ 4 + (2 * (9 * R)) ^ 4 ≤ (4 * 19 ^ 4 + 18 ^ 4) * R ^ 4 := by
    have h1 : (2 * (9 * R) + 3) ^ 4 ≤ (19 * R) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    have e1 : (19 * R) ^ 4 = 19 ^ 4 * R ^ 4 := by ring
    have e2 : (2 * (9 * R)) ^ 4 = 18 ^ 4 * R ^ 4 := by ring
    rw [e2]; linarith
  have hl : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hz0 : 0 ≤ R ^ (-6 + 2 * ((n : ℕ) : ℤ)) := zpow_nonneg hR0.le _
  have hA : 0 ≤ A := hS.trans hSA
  calc _ ≤ ((4 * 19 ^ 4 + 18 ^ 4) * R ^ 4) * (Cg * ((R ^ 2)⁻¹ * Real.log R ^ 3) * R⁻¹ ^ 3) * A * A := by
        gcongr
    _ = _ := by field_simp

/-- The configurations of the two vertices and the translation, at fixed shapes. -/
abbrev SCfg : Type := ((Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ)) × Pt ℤ

/-- The tails of one shape: the lines and their part off the cutoff are absolutely summable against the weights,
and the part off the cutoff is `O(R⁻¹(log R)³)`. -/
lemma tails_delta (hχ : IsCutoff χ) {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W X c A)
    (hH : LineHyp χ X ψ G F Kψ Kg m a κ) (q r : Fin 3 → LieIdx N) (δ : D3 × D3) (n₁ n₂ n₃ : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      Summable (fun p : SCfg =>
        |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2)|) ∧
      Summable (fun p : SCfg => |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 *
        ((1 - cutF χ R (pOf (δ, p.1, p.2))) * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))|) ∧
      ∑' p : SCfg, |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 *
        ((1 - cutF χ R (pOf (δ, p.1, p.2))) * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  have hH' := hH
  obtain ⟨-, hK, -, -, hKg, -, hκ, hS⟩ := hH
  obtain ⟨ha, hA1, -, -, -⟩ := hW δ.1 q n₁
  obtain ⟨ha', hA1', -, -, -⟩ := hW δ.2 r n₂
  have hA0 : 0 ≤ A := (tsum_nonneg fun s => by positivity).trans hA1
  have hKψ : 0 ≤ Kψ := (abs_nonneg _).trans (hK 32 le_rfl 0)
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  obtain ⟨Dt, -, hDt⟩ := tail_total (tdat W X δ q r n₁ n₂) hc ha hA1 ha' hA1' (3 * (m + 4) + 3 * a) hκ
  obtain ⟨Dl, hDl0, hDl⟩ := tail_large (tdat W X δ q r n₁ n₂) hc ha hA1 ha' hA1' (3 * (m + 4) + 3 * a) hκ
  obtain ⟨K0, hK0e⟩ : ∃ K0 : ℝ, K0 = Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * Kg *
      10 ^ m)) ^ 3 * (κ + 1) ^ (3 * (m + 4)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by
    rw [hK0e]
    exact mul_nonneg (mul_nonneg hKψ (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) hcA) hKg) (pow_nonneg (by norm_num) _))) 3)) (pow_nonneg (by linarith) _)
  have hl32 : 1 ≤ Real.log 32 := BdR.one_le_log le_rfl
  refine ⟨Dl * K0 * A * A, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hLb : ∀ p : SCfg, |lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2)| ≤
      K0 * (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * (m + 4) + 3 * a) := fun p => by
    have hd := vdS_nonneg δ.1 p.1.1
    have hd' := vdS_nonneg δ.2 p.1.2
    have hP : 1 + R ≤ 1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2 := by linarith
    have hPa : (1 + R) ^ (3 * a) ≤ (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * a) :=
      pow_le_pow_left₀ (by linarith) hP _
    refine (lineP_poly hH' hR q r n₃ (δ, p.1, p.2)).trans ?_
    have e1 : Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * (Kg * (1 + R) ^ a) * 10 ^ m)) ^ 3 *
        (κ + 1) ^ (3 * (m + 4)) = K0 * (1 + R) ^ (3 * a) := by rw [hK0e]; ring
    rw [e1, pow_add, ← mul_assoc]
    have h0 : 0 ≤ (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * (m + 4)) := pow_nonneg (by linarith) _
    calc K0 * (1 + R) ^ (3 * a) * (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * (m + 4))
        ≤ K0 * (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * a) *
          (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ (3 * (m + 4)) := by gcongr
      _ = _ := by ring
  have hLs : ∀ p : SCfg, lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2) ≠ 0 →
      ‖ptR p.2 + (cen δ.1 p.1.1 - cen δ.2 p.1.2)‖ ≤ κ * (R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) := fun p h => by
    have := (hS R hR q r n₃ (δ, p.1, p.2) h).1
    rwa [pOf_fst] at this
  have hZ : ∀ p : SCfg, (1 - cutF χ R (pOf (δ, p.1, p.2))) *
      lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2) ≠ 0 → R ≤ κ * (vdS δ.1 p.1.1 + vdS δ.2 p.1.2) := by
    intro p h
    have h2 : lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2) ≠ 0 := right_ne_zero_of_mul h
    have h3 : cutF χ R (pOf (δ, p.1, p.2)) ≠ 1 := by
      intro h1
      apply h
      rw [h1, sub_self, zero_mul]
    exact (hS R hR q r n₃ (δ, p.1, p.2) h2).2 h3
  obtain ⟨hsum, -⟩ := hDt R K0 hR0.le hK0 (fun p => lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2)) hLb hLs
  obtain ⟨hT, hTb⟩ := hDl R K0 hR0 hK0 (fun p => lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))
    (fun p => 1 - cutF χ R (pOf (δ, p.1, p.2))) hLb (fun p => abs_one_sub_cutF_le hχ R _) hLs hZ
  refine ⟨hsum, hT, hTb.trans ?_⟩
  have hl := BdR.one_le_log hR
  have hl3 : 1 ≤ Real.log R ^ 3 := one_le_pow₀ hl
  rw [div_eq_mul_inv]
  have h0 : 0 ≤ Dl * K0 * A * A * R⁻¹ := by positivity
  calc Dl * K0 * A * A * R⁻¹ = Dl * K0 * A * A * R⁻¹ * 1 := (mul_one _).symm
    _ ≤ Dl * K0 * A * A * R⁻¹ * Real.log R ^ 3 := mul_le_mul_of_nonneg_left hl3 h0

/-- The cut part of one shape: `two_sum` for `gF` (`piece_est`). -/
lemma cut_delta (hχ : IsCutoff χ) {c A : ℝ} (hW : WgtFacts W X c A)
    (hH : LineHyp χ X ψ G F Kψ Kg m a κ) (q r : Fin 3 → LieIdx N) (δ : D3 × D3) (n₁ n₂ n₃ : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      Summable (fun p : SCfg => |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 *
        ((1 - cutF χ R (pOf (δ, p.1, p.2))) * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))|) →
      |∑' ss : (Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ), wgt W X δ.1 q n₁ ss.1 * wgt W X δ.2 r n₂ ss.2 *
          ∑' v, lineP X (ψ R) (G R) q r n₃ (δ, ss, v) -
        ∫ x, lead (gF χ ψ X (Fd F δ) q r n₃ R) x (Mo W X δ.1 q n₁) (Mo W X δ.2 r n₂)| ≤
        C * R⁻¹ * Real.log R ^ 3 + ∑' p : SCfg, |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 *
          ((1 - cutF χ R (pOf (δ, p.1, p.2))) * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))| := by
  obtain ⟨hψ, -, hF, hA, -, -, -, -⟩ := hH
  obtain ⟨-, -, ha3, hA3, h0⟩ := hW δ.1 q n₁
  obtain ⟨-, -, ha3', hA3', h0'⟩ := hW δ.2 r n₂
  have hA0 : 0 ≤ A := (tsum_nonneg fun s => by positivity).trans hA3
  obtain ⟨Cg, hCg0, hg⟩ := gF_global hχ hψ (X := X) (F := Fd F δ) (fun b γ ρ => hF _ _ b γ ρ) q r n₃
  refine ⟨(4 * 19 ^ 4 + 18 ^ 4) * Cg * A * A, by positivity, fun R hR hT => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hcd, hsupp, hB0, hB3⟩ := hg R hR
  have hcut : ∀ p : SCfg, cutF χ R (pOf (δ, p.1, p.2)) * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2) =
      gF χ ψ X (Fd F δ) q r n₃ R (ptR p.2 + (cen δ.1 p.1.1 - cen δ.2 p.1.2), offE δ.1 p.1.1, offE δ.2 p.1.2) := by
    intro p
    have h1 := cut_lineP hχ hR0 (ψ := ψ R) (hA R hR) q r n₃ (δ, p.1, p.2)
    have h2 : gF χ (fun _ => ψ R) X (Fd F (δ, p.1, p.2).1) q r n₃ R (pOf (δ, p.1, p.2)) =
        gF χ ψ X (Fd F δ) q r n₃ R (pOf (δ, p.1, p.2)) := rfl
    rw [h1, h2, pOf_eq]
  have est := piece_est (E₁ := Fin 3 → Dir → ℝ) (E₂ := Fin 3 → Dir → ℝ) (ι₁ := Pt ℤ × Pt ℤ) (ι₂ := Pt ℤ × Pt ℤ)
    (g := gF χ ψ X (Fd F δ) q r n₃ R) hcd (ρ := 9 * R) (by linarith) hsupp hB0 hB3 ha3 ha3'
    h0 h0' (fun s s' => cen δ.1 s - cen δ.2 s') (L := fun p => lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2))
    (cut := fun p => cutF χ R (pOf (δ, p.1, p.2))) hcut hT
  have hS3 : 0 ≤ ∑' s, |wgt W X δ.1 q n₁ s| * (1 + ‖offE δ.1 s‖) ^ 3 := tsum_nonneg fun s => by positivity
  have hS3' : 0 ≤ ∑' s, |wgt W X δ.2 r n₂ s| * (1 + ‖offE δ.2 s‖) ^ 3 := tsum_nonneg fun s => by positivity
  have e1 := arith1 hR n₃ hCg0 hS3 hS3' hA3 hA3'
  exact est.trans (add_le_add e1 le_rfl)

/-- **One shape**: the sum over the configurations of the two vertices with the shapes `δ` is the leading integral
up to `C R⁻¹(log R)³`. -/
lemma piece_delta (hχ : IsCutoff χ) {c A : ℝ} (hc : 0 < c) (hW : WgtFacts W X c A)
    (hH : LineHyp χ X ψ G F Kψ Kg m a κ) (q r : Fin 3 → LieIdx N) (δ : D3 × D3) (n₁ n₂ n₃ : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 ≤ R →
      Summable (fun p : SCfg =>
        |wgt W X δ.1 q n₁ p.1.1 * wgt W X δ.2 r n₂ p.1.2 * lineP X (ψ R) (G R) q r n₃ (δ, p.1, p.2)|) ∧
      |∑' ss : (Pt ℤ × Pt ℤ) × (Pt ℤ × Pt ℤ), wgt W X δ.1 q n₁ ss.1 * wgt W X δ.2 r n₂ ss.2 *
          ∑' v, lineP X (ψ R) (G R) q r n₃ (δ, ss, v) -
        ∫ x, lead (gF χ ψ X (Fd F δ) q r n₃ R) x (Mo W X δ.1 q n₁) (Mo W X δ.2 r n₂)| ≤
        C * R⁻¹ * Real.log R ^ 3 := by
  obtain ⟨C₁, hC₁, h₁⟩ := tails_delta hχ hc hW hH q r δ n₁ n₂ n₃
  obtain ⟨C₂, hC₂, h₂⟩ := cut_delta hχ hW hH q r δ n₁ n₂ n₃
  refine ⟨C₂ + C₁, by positivity, fun R hR => ?_⟩
  obtain ⟨hs, hT, hTb⟩ := h₁ R hR
  refine ⟨hs, (h₂ R hR hT).trans ?_⟩
  have e : (C₂ + C₁) * R⁻¹ * Real.log R ^ 3 = C₂ * R⁻¹ * Real.log R ^ 3 + C₁ * R⁻¹ * Real.log R ^ 3 := by ring
  rw [e]
  exact add_le_add le_rfl hTb

end Delta

end YMFlow.M3.Proofs.Annulus
