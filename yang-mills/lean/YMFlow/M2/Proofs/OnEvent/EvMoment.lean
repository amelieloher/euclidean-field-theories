module

public import YMFlow.Lib.OneStep.OneStep01
public import YMFlow.M2.Proofs.OnEvent.ExactS
public import YMFlow.M2.Proofs.OnEvent.Pointwise
public import YMFlow.Lib.Graphs.Graphs01
public import YMFlow.Lib.Graphs.Graphs06
public import YMFlow.M2.Statements.Heat

/-!
# OnEvent: the moments at one coarse field of the event (09:325-343)

The vertices `Y_k` as polynomials, and the moments of the exact formula against the averages of the local
polynomials: `|A|` is at most a power of the logarithm where `χ ≠ 0`, so the Taylor expansion applies there.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open MeasureTheory Finset YMFlow YMFlow.M2 YMFlow.Lib.Poly YMFlow.Lib.Taylor

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The vertices are polynomials. -/
theorem exists_isY (hV : Vertices.PartTorus K) {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} (W : Fin (q + 1) → LocalAction N c Cj)
    (H : HaarChart N) {Lc Lf : ℕ+} (hb : (Lf : ℕ) = K.b * Lc) :
    ∃ y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ, IsY K W H y := by
  refine ⟨fun k => MvPolynomial.rename (Prod.map (Sum.map Subtype.val id) id)
    (YMFlow.Lib.Gaussian.polyF (seedT K H q (actionForms W) Lc Lf k) (k + 2)), fun k hk A B hA => ?_⟩
  rw [hV c Cj q W H Lc Lf hb k hk A B hA, YMFlow.Lib.Gaussian.polyEvalT_eq, fP, MvPolynomial.eval_rename]
  congr 2
  funext a
  obtain ⟨x | f, α⟩ := a <;> rfl

variable {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}

/-- The local polynomial of the operators `D_L` up to the order `n`. -/
def polL (K : Construction N ε) {Lc : ℕ+} (Lf : ℕ+) (s : ℝ) (n : ℕ) (L : List (Cs Lc N)) :
    MvPolynomial (LocalVar K.b Lc Lf N) ℝ := gsum s n (dop (Lhat K Lf) L)

/-- The moments of the exact formula. -/
def momS (S : EventSetting F m hm1 c₁ χ₀ D) (Y : Link (Torus (F.side (m + 1))) → Prop) (V : F.Coarse m)
    (L : List (Cs (F.side (m + 1)) N)) : ℝ :=
  ∫ p, DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L
    (S.Bfld V, jmS (gaugeAct (S.g V) (Qp F m hm1 p))) ∂(F.condLaw m hm1 V)

/-- The radius of the fields on `χ ≠ 0`. -/
def radS (D β : ℝ) : ℝ := 2 * Real.log β ^ (2 * D + 7)

theorem radS_ge {D β : ℝ} (hD : 0 ≤ D) (hl : 1 ≤ Real.log β) : 1 ≤ radS D β ∧ Real.log β ^ D ≤ radS D β := by
  have h1 : 1 ≤ Real.log β ^ (2 * D + 7) := Real.one_le_rpow hl (by linarith)
  have h2 : Real.log β ^ D ≤ Real.log β ^ (2 * D + 7) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  unfold radS
  constructor <;> linarith

/-- The averages of one lie in `[0, 1]`. -/
theorem avg_one_mem (hχ : CutoffSpec χ₀) (S : EventSetting F m hm1 c₁ χ₀ D) (V : F.Coarse m) :
    0 ≤ S.avg (fun _ _ => (1 : ℝ)) V ∧ S.avg (fun _ _ => (1 : ℝ)) V ≤ 1 := by
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have e : S.avg (fun _ _ => (1 : ℝ)) V = ∫ p, S.chi p.1 V ∂(F.condLaw m hm1 V) := by
    simp only [EventSetting.avg, smul_eq_mul, mul_one]
  rw [e]
  refine ⟨integral_nonneg fun p => YMFlow.Lib.OneStep.chi_nonneg S hχ _ _, ?_⟩
  by_cases hi : Integrable (fun p : F.Fine m × Ω (F.side (m + 1)) => S.chi p.1 V) (F.condLaw m hm1 V)
  · refine (integral_mono hi (integrable_const (1 : ℝ)) fun p => YMFlow.Lib.OneStep.chi_le_one S hχ _ _).trans ?_
    simp
  · rw [integral_undef hi]; exact zero_le_one

/-- **The moments against the averages.** -/
theorem moment_avg (hD : DerivNorm.Stmt N) (H : HaarChart N) {c : ℝ} (Cj : ℕ → ℝ) (q : ℕ) (hc : 0 < c) (hN : 0 < N)
    (hV : Vertices.PartTorus K) (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ (_ : Fin (q + 1) → LocalAction N c Cj) {c₁ : ℝ}, LogRadius N c₁ →
      ∀ {χ₀ : ℝ → ℝ}, CutoffSpec χ₀ → ∀ {D : ℝ}
      {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} (S : EventSetting F m hm1 c₁ χ₀ D), 1 ≤ Real.log (F.βs m) →
      S.s * radS D (F.βs m) < r → S.s * radS D (F.βs m) ≤ 1 → ∀ (Y : Link (Torus (F.side (m + 1))) → Prop) (V : F.Coarse m),
      (∀ᵐ p ∂(F.condLaw m hm1 V), S.chi p.1 V ≠ 0 → ∀ f, Y f → gaugeAct (S.g V) (Qp F m hm1 p) f =
        K.qLocal (expField (S.s • S.Afld p.1 V)) f) →
      AvgIntegrable S (fun _ _ => (1 : ℝ)) V →
      ∀ L : List (Cs (F.side (m + 1)) N), L.length ≤ 3 → (∀ b ∈ L, Y b.1) →
      AvgIntegrable S (localEval (polL K (F.side m) S.s n L)) V →
      |momS S Y V L - S.avg (localEval (polL K (F.side m) S.s n L)) V| ≤
        M * radS D (F.βs m) ^ (3 * (n + 2)) * S.s ^ (n + 1) +
          M * F.βs m ^ 3 * (1 - S.avg (fun _ _ => (1 : ℝ)) V) ∧
      |S.avg (localEval (polL K (F.side m) S.s n L)) V| ≤
        ((n : ℝ) + 1) * (M * radS D (F.βs m) ^ (3 * (n + 2))) ∧
      ∀ k ≤ n, |S.avg (localEval (PowerSeries.coeff k (dop (Lhat K (F.side m)) L))) V| ≤
        M * radS D (F.βs m) ^ (3 * (n + 2)) := by
  obtain ⟨r, hr, M₀, hM₀, h0⟩ := ap_DLx (K := K) (Cj := Cj) (q := q) hD H hc n
  obtain ⟨M₁, hM₁, h1⟩ := abs_DLx_le N
  obtain ⟨_, _, h2⟩ := exists_local (K := K) (Cj := Cj) (q := q) hD H hc (ν := 1) zero_le_one n
  refine ⟨r, hr, max M₀ M₁, hM₀.trans (le_max_left _ _), ?_⟩
  intro W c₁ hc₁ χ₀ hχ D F m hm1 S hl hsr hs1 Y V hQ hi1 L hL hY hiL
  haveI := YMFlow.Lib.Misc.isProbabilityMeasure_condLaw F m hm1 V
  have hD0 : 0 ≤ D := by linarith [S.six_le_D]
  obtain ⟨hρ1, hρD⟩ := radS_ge (β := F.βs m) hD0 hl
  set ρ := radS D (F.βs m)
  have hs := YMFlow.Lib.Graphs.s_pos S
  have hb := F.side_succ hm1
  obtain ⟨y, hy⟩ := exists_isY hV W H hb
  have hβ : 1 ≤ F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  have hB : ∀ f, ‖S.Bfld V f‖ ≤ ρ := fun f => (YMFlow.Lib.Graphs.norm_Bfld_le S V f).trans hρD
  have hsB : ∀ f, ‖S.s • S.Bfld V f‖ ≤ 1 := fun f => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (hB f) hs.le).trans hs1
  have hA : ∀ U, S.chi U V ≠ 0 → ∀ e, ‖S.Afld U V e‖ ≤ ρ := fun U hU e =>
    (YMFlow.Lib.Graphs.norm_Afld_lt S hχ (by linarith) U V hU e).le
  have hT : ∀ U e, inTreeT K.b e → S.Afld U V e = 0 := fun U e he =>
    YMFlow.Lib.Graphs.Afld_tree S hc₁ hN U V e he
  -- the value of the polynomial
  have hcf : ∀ U k, localEval (PowerSeries.coeff k (dop (Lhat K (F.side m)) L)) (S.Afld U V) (S.Bfld V) =
      PowerSeries.coeff k (PowerSeries.map (MvPolynomial.eval (cW (S.Afld U V) (S.Bfld V)))
        (dop (Lam (TbT K.params (F.side (m + 1)) (F.side m)) y) L)) := fun U k => by
    rw [PowerSeries.coeff_map]
    exact (h2 (F.side m) (F.side (m + 1)) hb L (L.map fun b => b.1.1).toFinset hL (fun b hb' =>
      List.mem_toFinset.2 (List.mem_map.2 ⟨b, hb', rfl⟩))).2 W y hy _ _ (hT U) k
  have hev : ∀ U, localEval (polL K (F.side m) S.s n L) (S.Afld U V) (S.Bfld V) =
      evn S.s n (PowerSeries.map (MvPolynomial.eval (cW (S.Afld U V) (S.Bfld V)))
        (dop (Lam (TbT K.params (F.side (m + 1)) (F.side m)) y) L)) := by
    intro U
    rw [polL, localEval_gsum, evn]
    exact Finset.sum_congr rfl fun k _ => by rw [hcf U k]
  have hAp : ∀ U, S.chi U V ≠ 0 → ∀ Q : F.Coarse m, (∀ f, Y f → Q f = K.qLocal (expField (S.s • S.Afld U V)) f) →
      Ap S.s n (M₀ * ρ ^ (3 * (n + 2))) (DLx (ellB Y S.s (F.βs m) (gaugeAct (S.g V) V)) vC L (S.Bfld V, jmS Q))
        (PowerSeries.map (MvPolynomial.eval (cW (S.Afld U V) (S.Bfld V)))
          (dop (Lam (TbT K.params (F.side (m + 1)) (F.side m)) y) L)) := by
    intro U hU Q hQ'
    have := h0 (F.side m) (F.side (m + 1)) hb W y hy Y S.s ρ hs (s_le_one S) hρ1 hsr (gaugeAct (S.g V) V) Q
      (S.Afld U V) (S.Bfld V) (hT U) (hA U hU) hB hQ' L hL hY
    rwa [YMFlow.Lib.OneStep.s_inv_sq S] at this
  have hρp : 0 ≤ ρ ^ (3 * (n + 2)) := by positivity
  have hmx : ∀ {a : ℝ}, 0 ≤ a → M₀ * a ≤ max M₀ M₁ * a := fun ha => mul_le_mul_of_nonneg_right (le_max_left _ _) ha
  have hbd : ∀ (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (A : ℝ), 0 ≤ A →
      (∀ U, S.chi U V ≠ 0 → |localEval f (S.Afld U V) (S.Bfld V)| ≤ A) → |S.avg (localEval f) V| ≤ A := by
    intro f A hA0 hf
    have h4 : ∀ U, |S.chi U V • localEval f (S.Afld U V) (S.Bfld V)| ≤ A := by
      intro U
      rw [smul_eq_mul, abs_mul, abs_of_nonneg (YMFlow.Lib.OneStep.chi_nonneg S hχ _ _)]
      by_cases hU : S.chi U V = 0
      · rw [hU, zero_mul]; exact hA0
      · exact (mul_le_of_le_one_left (abs_nonneg _) (YMFlow.Lib.OneStep.chi_le_one S hχ _ _)).trans (hf U hU)
    have h5 := norm_integral_le_of_norm_le_const (μ := F.condLaw m hm1 V) (f := fun p =>
      S.chi p.1 V • localEval f (S.Afld p.1 V) (S.Bfld V)) (.of_forall fun p => h4 p.1)
    rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h5
  refine ⟨?_, ?_, fun k hk => ?_⟩
  · have h3 := abs_moment_sub_le hχ S Y V L (polL K (F.side m) S.s n L)
      (E := M₀ * ρ ^ (3 * (n + 2)) * S.s ^ (n + 1)) (M := M₁ * F.βs m ^ 3) (by positivity)
      (fun q' => h1 _ Y S.s (F.βs m) hs.le (s_le_one S) hβ _ q' _ hsB L hL hY)
      (by
        filter_upwards [hQ] with p hp hχp
        rw [hev]
        exact (hAp p.1 hχp _ (hp hχp)).2) hiL hi1
    refine h3.trans (add_le_add (mul_le_mul_of_nonneg_right (hmx hρp) (by positivity)) ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (by linarith [(avg_one_mem hχ S V).2])
  · refine hbd _ _ (by positivity) fun U hU => ?_
    rw [hev]
    exact (abs_evn_le hs.le (s_le_one S) n (hAp U hU _ fun _ _ => rfl).1).trans
      (mul_le_mul_of_nonneg_left (hmx hρp) (by positivity))
  · refine hbd _ _ (by positivity) fun U hU => ?_
    rw [hcf]
    exact ((hAp U hU _ fun _ _ => rfl).1 k hk).trans (hmx hρp)

end YMFlow.M2.Proofs.OnEvent
