module

public import YMFlow.M3.Proofs.Annulus.Pieces

/-!
# l.annulus, helper: a bound of a cubic graph at one `R` (B:974-975)

If at one `R` the weight is bounded, the lines grow polynomially and the separation is at most `κ(R + d + d')` where
a line does not vanish (`LineHypR`), the cubic graph is at most `D Kψ K³ (1 + R)^{3(m+4)+4}` (`cubic_bdd`; the pieces,
`xGraph_pieces`, and the tails, `tail_total`). Used for `2 ≤ R ≤ 32`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

variable {N : ℕ} {c₀ : ℝ} {Cj : ℕ → ℝ}

/-- The bound of the weight, the growth and the support of the lines of a cubic graph at one `R`. -/
def LineHypR (X : Lie N) (ψ : (Dir → ℝ) → ℝ) (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)) (Kψ K : ℝ)
    (m : ℕ) (κ R : ℝ) : Prop :=
  (∀ x, |ψ x| ≤ Kψ) ∧ LineGrowth X G K m ∧
  ∀ (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg), lineP X ψ G q r n w ≠ 0 →
    ‖(pOf w).1‖ ≤ κ * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2)

/-- The constant of `lineP_polyR`. -/
def KcR (X : Lie N) (m : ℕ) (κ : ℝ) : ℝ :=
  (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * 10 ^ m)) ^ 3 * (κ + 1) ^ (3 * (m + 4))

lemma KcR_nonneg (X : Lie N) (m : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ KcR X m κ := by
  unfold KcR; have := YMFlow.Lib.Taylor.cA_nonneg (adMat X); positivity

lemma lineP_polyR {X : Lie N} {ψ : (Dir → ℝ) → ℝ} {G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)}
    {Kψ K : ℝ} {m : ℕ} {κ R : ℝ} (hK : 0 ≤ K) (hκ : 1 ≤ κ) (hR : 0 ≤ R) (hH : LineHypR X ψ G Kψ K m κ R)
    (q r : Fin 3 → LieIdx N) (n : Fin 3) (w : WCfg) :
    |lineP X ψ G q r n w| ≤
      Kψ * K ^ 3 * KcR X m κ * (1 + R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) ^ (3 * (m + 4)) := by
  obtain ⟨hψ, hG, hS⟩ := hH
  have hKψ : 0 ≤ Kψ := (abs_nonneg _).trans (hψ 0)
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hd := vdS_nonneg w.1.1 w.2.1.1
  have hd' := vdS_nonneg w.1.2 w.2.1.2
  set P : ℝ := 1 + R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2 with hP
  have hP0 : 0 ≤ P := by linarith
  have hk0 : 0 ≤ KcR X m κ := KcR_nonneg X m (by linarith)
  by_cases h0 : lineP X ψ G q r n w = 0
  · rw [h0, abs_zero]; positivity
  have hx := hS q r n w h0
  have hl1 := lineP_le hψ hK hG q r n w
  have hQ : Qw w ≤ (κ + 1) * P := by
    have e : (κ + 1) * P = κ * (R + vdS w.1.1 w.2.1.1 + vdS w.1.2 w.2.1.2) + (1 + vdS w.1.1 w.2.1.1 +
        vdS w.1.2 w.2.1.2) + R + κ := by simp only [hP]; ring
    rw [e]; unfold Qw; linarith
  have hQ' : Qw w ^ (3 * (m + 4)) ≤ (κ + 1) ^ (3 * (m + 4)) * P ^ (3 * (m + 4)) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (le_trans zero_le_one (one_le_Qw w)) hQ _
  refine hl1.trans ?_
  calc Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * K * 10 ^ m)) ^ 3 *
        Qw w ^ (3 * (m + 4)) ≤
      Kψ * (Fintype.card (LieIdx N) * (243 * YMFlow.Lib.Taylor.cA (adMat X) * K * 10 ^ m)) ^ 3 *
        ((κ + 1) ^ (3 * (m + 4)) * P ^ (3 * (m + 4))) := by gcongr
    _ = Kψ * K ^ 3 * KcR X m κ * P ^ (3 * (m + 4)) := by unfold KcR; ring

/-- **A bound of a cubic graph at one `R`.** -/
theorem cubic_bdd (hLF : M3.LineFrame.Stmt N) {W : LocalTerms N c₀ Cj} {X : Lie N} {c A : ℝ} (hc : 0 < c)
    (hW : WgtFacts W X c A) (m : ℕ) {κ : ℝ} (hκ : 1 ≤ κ) :
    ∃ D, 0 ≤ D ∧ ∀ (R Kψ K : ℝ) (ψ : (Dir → ℝ) → ℝ) (G : (Dir → ℝ) → Fin 3 → TKer N (Link ℤ) (Link ℤ)),
      0 ≤ R → 0 ≤ K → LineHypR X ψ G Kψ K m κ R → (∀ x b, (G x b).CommColourX X) →
      Summable (xSummand W X ψ G 2) →
      |∑' p, xSummand W X ψ G 2 p| ≤ D * (Kψ * K ^ 3) * (1 + R) ^ (3 * (m + 4) + 4) := by
  have ht := fun (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) (δ : D3 × D3) =>
    tail_total (tdat W X δ q r k.1 k.2.1) hc (hW δ.1 q k.1).1 (hW δ.1 q k.1).2.1 (hW δ.2 r k.2.1).1
      (hW δ.2 r k.2.1).2.1 (3 * (m + 4)) hκ
  choose Dt hDt0 hDt using ht
  set Kc := KcR X m κ
  have hKc : 0 ≤ Kc := KcR_nonneg X m (by linarith)
  have hAA : 0 ≤ A * A := mul_self_nonneg A
  refine ⟨∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3, ∑ δ : D3 × D3,
      Dt q r k δ * Kc * (A * A),
    Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ =>
      Finset.sum_nonneg fun δ _ => by have := hDt0 q r k δ; positivity,
    fun R Kψ K ψ G hR hK hH hCC hs => ?_⟩
  have hKψ : 0 ≤ Kψ := (abs_nonneg _).trans (hH.1 0)
  set K0 := Kψ * K ^ 3 * Kc with hK0e
  have hK0 : 0 ≤ K0 := by positivity
  set M := 3 * (m + 4) with hM
  have hLb : ∀ (q r : Fin 3 → LieIdx N) (n : Fin 3) (δ : D3 × D3) (p : SCfg),
      |lineP X ψ G q r n (δ, p.1, p.2)| ≤ K0 * (1 + R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) ^ M :=
    fun q r n δ p => lineP_polyR hK hκ hR hH q r n (δ, p.1, p.2)
  have hLs : ∀ (q r : Fin 3 → LieIdx N) (n : Fin 3) (δ : D3 × D3) (p : SCfg),
      lineP X ψ G q r n (δ, p.1, p.2) ≠ 0 →
      ‖ptR p.2 + (cen δ.1 p.1.1 - cen δ.2 p.1.2)‖ ≤ κ * (R + vdS δ.1 p.1.1 + vdS δ.2 p.1.2) := fun q r n δ p h => by
    have := hH.2.2 q r n (δ, p.1, p.2) h
    rwa [pOf_fst] at this
  have hT := fun (q r : Fin 3 → LieIdx N) (k : Fin 3 × Fin 3 × Fin 3) (δ : D3 × D3) =>
    hDt q r k δ R K0 hR hK0 (fun p : SCfg => lineP X ψ G q r k.2.2 (δ, p.1, p.2)) (hLb q r k.2.2 δ)
      (hLs q r k.2.2 δ)
  have hpc : ∀ q r k, Summable (piece W X ψ G q r k) ∧
      |∑' L, piece W X ψ G q r k L| ≤ ∑ δ : D3 × D3, Dt q r k δ * K0 * (1 + R) ^ (M + 4) * A * A := by
    intro q r k
    by_cases hk : (k.1 : ℕ) + k.2.1 + k.2.2 = 2
    swap
    · rw [piece_zero W X ψ G q r k hk]
      refine ⟨summable_zero, ?_⟩
      simp only [Pi.zero_apply, tsum_zero, abs_zero]
      exact Finset.sum_nonneg fun δ _ => by
        have := hDt0 q r k δ
        have : 0 ≤ Dt q r k δ * K0 * (1 + R) ^ (M + 4) * (A * A) := by positivity
        linarith [mul_assoc (Dt q r k δ * K0 * (1 + R) ^ (M + 4)) A A]
    set f : WCfg → ℝ := fun w =>
      wgt W X w.1.1 q k.1 w.2.1.1 * wgt W X w.1.2 r k.2.1 w.2.1.2 * lineP X ψ G q r k.2.2 w with hf
    have e : (fun w => piece W X ψ G q r k (cfgEquiv w)) = f := funext fun w => piece_cfgOf W X ψ G q r k hk w
    have hab : Summable (fun w => |f w|) :=
      (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2 ⟨fun δ => (hT q r k δ).1, Summable.of_finite⟩
    have hp' : Summable (fun w => piece W X ψ G q r k (cfgEquiv w)) := by rw [e]; exact hab.of_abs
    refine ⟨cfgEquiv.summable_iff.1 hp', ?_⟩
    rw [← cfgEquiv.tsum_eq, e]
    have h1 := norm_tsum_le_tsum_norm (f := f) (by simpa only [Real.norm_eq_abs] using hab)
    simp only [Real.norm_eq_abs] at h1
    refine h1.trans ?_
    rw [hab.tsum_prod' fun δ => (hT q r k δ).1, tsum_fintype]
    exact Finset.sum_le_sum fun δ _ => (hT q r k δ).2
  rw [xGraph_pieces hLF W X ψ G hCC hs fun q r k => (hpc q r k).1]
  calc |∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3, ∑' L, piece W X ψ G q r k L| ≤
      ∑ q : Fin 3 → LieIdx N, ∑ r : Fin 3 → LieIdx N, ∑ k : Fin 3 × Fin 3 × Fin 3, ∑ δ : D3 × D3,
        Dt q r k δ * K0 * (1 + R) ^ (M + 4) * A * A := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hpc q r k).2)
    _ = _ := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun δ _ => ?_
        simp only [K0]; ring

end YMFlow.M3.Proofs.Annulus
