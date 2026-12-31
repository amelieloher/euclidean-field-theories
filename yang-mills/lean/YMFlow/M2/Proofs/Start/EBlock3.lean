module

public import YMFlow.M2.Proofs.Start.EBlock2
public import YMFlow.M2.Proofs.Start.E2

/-!
# l.start: `EBlockBounds K 1` from `EReading K`

Each term of the `E`-block is `G_i(exp(β_m^{-1/2}A))` (`EReading`); the chain rule (`term_bound`) bounds its
derivatives of order `j ∈ {2, 3}` by `tB κ_i ‖D^lE_{X_i}‖ Cm s j · R^j`; the weighted sums of these bounds are
`≤ C β_m^{-1+η}` (`wsum_le`, `final_E`). The second derivatives at `0` (weighted as in (e.norm)) follow by
`caseJ_le`. Then l.start follows from `start_of_EB`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `0 < β_m^{-1/2} ≤ 1`. -/
private theorem s_bounds (F : Flow K) (m : ℕ) (hm : F.Def m) :
    0 < F.βs m ^ (-(1 : ℝ) / 2) ∧ F.βs m ^ (-(1 : ℝ) / 2) ≤ 1 := by
  have h3 := (F.adm m hm).three_le
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)⟩

/-- **The bound of one term of the `E`-block** of order `j ∈ [1, 3]`. -/
private theorem eterm_le {G : Field ℤ (SU N) → ℝ} {T : Finset (Link ℤ)} (hdep : DependsOn G (T : Set (Link ℤ)))
    (hCk : IsCk 6 G T) {κ : ℝ} {sp : ℕ → ℝ≥0∞} (hsp : ∀ l : ℕ, l ≤ 6 → supDeriv G T l ≤ ENNReal.ofReal κ * sp l)
    (hfin : ∀ l : ℕ, l ≤ 6 → ENNReal.ofReal κ * sp l ≠ ⊤) {Cm : ℝ} (hCm1 : 1 ≤ Cm)
    (hCm : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ A : Lie N,
      ContDiffAt ℝ i (YMFlow.Lib.Misc.logExp s A) 0 ∧
        ‖iteratedFDeriv ℝ i (YMFlow.Lib.Misc.logExp s A) 0‖ ≤ Cm * s ^ i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {r : Field ℤ (Lie N) → ℝ} (hr : ∀ A, r A = G (expField (s • A)))
    {j : ℕ} (hj1 : 1 ≤ j) (hj3 : j ≤ 3) (A : Field ℤ (Lie N)) (es : Fin j → Link ℤ) (Xs : Fin j → Lie N)
    {R : ℝ} (hR : 0 ≤ R) (hXs : ∀ k, ‖Xs k‖ ≤ R) :
    |dirDeriv r A es Xs| ≤ tB κ sp Cm s j * R ^ j := by
  have hr' : r = fun A : Field ℤ (Lie N) => G (expField (s • A)) := funext hr
  rw [hr']
  exact term_bound hdep hCk hj1 (by omega) (fun l hl => hsp l ((Finset.mem_Icc.1 hl).2.trans (by omega)))
    (fun l hl => hfin l ((Finset.mem_Icc.1 hl).2.trans (by omega))) hCm1
    (fun i h1 h2 => hCm i h1 (h2.trans hj3)) hs0 hs1 A es Xs hR hXs

/-- The dependence of a term of the `E`-block. -/
private theorem eterm_dep {G : Field ℤ (SU N) → ℝ} {T : Set (Link ℤ)} (hdep : DependsOn G T) {s : ℝ}
    {r : Field ℤ (Lie N) → ℝ} (hr : ∀ A, r A = G (expField (s • A))) : DependsOn r T := by
  intro A A' h
  rw [hr, hr]
  apply hdep
  intro e he
  simp [expField, h e he]

/-- `card^1 ≤ card^2` on the terms which contain `e₁`. -/
private theorem pow_card_le {ι : Type} (T : ι → Finset (Link ℤ)) (b : ι → ℝ≥0∞) (e₁ : Link ℤ) :
    ∑' i, (if e₁ ∈ T i then b i * ((T i).card : ℝ≥0∞) ^ 1 else 0) ≤
      ∑' i, (if e₁ ∈ T i then b i * ((T i).card : ℝ≥0∞) ^ 2 else 0) := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  split_ifs with h
  · have h1 : (1 : ℝ≥0∞) ≤ (T i).card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨e₁, h⟩)
    exact mul_le_mul' le_rfl (pow_le_pow_right₀ h1 (by norm_num))
  · exact le_rfl

/-- The constant of the weighted sums of order `j`. -/
private def kE (Cm a CP : ℝ) (j : ℕ) : ℝ := j.factorial * (Cm * j * a) ^ j * (4 * j) * CP

private theorem kE_nonneg {Cm a CP : ℝ} (hCm : 0 ≤ Cm) (ha : 0 ≤ a) (hCP : 0 ≤ CP) (j : ℕ) :
    0 ≤ kE Cm a CP j := by
  unfold kE; positivity

/-- The weighted sum of order `j` from `wsum_le` and `final_E`. -/
private theorem wsum_final {c C : ℝ} {Cj : ℕ → ℝ} {L : ℕ+} {α : ℝ} {H : Field (Torus L) (SU N) → ℝ}
    (d : AdmissibleData N c C Cj L α H) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hτ : c * s ≤ 2 * d.τ)
    {ι : Type} (κ : ι → ℝ) (T : ι → Finset (Link ℤ)) (Xo : ι → Finset (Link (Torus L))) (e₁ : Link ℤ)
    (hT : ∀ i, (sdiam (T i) : ℝ) ≤ Real.log α ^ 5 + 1)
    (hcount : ∀ (w : Finset (Link (Torus L)) → ℝ≥0∞) (B : ℝ≥0∞),
      (∀ e', ∑ X ∈ Finset.univ.filter (fun X => e' ∈ X), w X ≤ B) →
      ∑' i, ENNReal.ofReal (κ i) * (if e₁ ∈ T i then w (Xo i) else 0) ≤ 4 * B)
    (hfin : ∀ i (l : ℕ), l ≤ 6 → ENNReal.ofReal (κ i) * supDeriv (d.E (Xo i)) (Xo i) l ≠ ⊤)
    {Cm D η CP : ℝ} (hCm : 0 ≤ Cm) (hD : 0 ≤ D) (hCP0 : 0 ≤ CP) (hCP : pP α D ≤ CP * α ^ η)
    {j : ℕ} (hj : j ≤ 6) :
    ∑' i, (if e₁ ∈ T i then ENNReal.ofReal (tB (κ i) (fun l => supDeriv (d.E (Xo i)) (Xo i) l) Cm s j) *
        ENNReal.ofReal ((1 + (sdiam (T i) : ℝ)) ^ D) * ((T i).card : ℝ≥0∞) ^ 2 else 0) ≤
      ENNReal.ofReal (kE Cm (max 1 (2 / c)) CP j * α ^ (-1 + η)) := by
  refine (wsum_le d hs0 hs1 hτ κ T Xo e₁ hT hcount hfin hCm hD hj).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := final_E (β := α) (Kj := (j.factorial : ℝ) * (Cm * j * max 1 (2 / c)) ^ j) (n := 4 * j)
    (by linarith [d.three_le]) d.W.c_pos (by positivity) (by positivity) hCP0 hCP
  unfold kE
  calc _ = (j.factorial : ℝ) * (Cm * j * max 1 (2 / c)) ^ j * pP α D * ((4 * j) * α ^ (-1 - c)) := by ring
    _ ≤ _ := h

/-- **`EBlockBounds K 1` from the reading of the `E`-terms on `ℤ⁴`.** -/
theorem eblock_of_reading (hR : EReading K) : EBlockBounds K 1 := by
  intro D hD η hη
  obtain ⟨Cm, hCm1, hCm⟩ := exists_logC (N := N) 3
  obtain ⟨CP, hCP0, hCP⟩ := pP_le hD hη
  have ha0 : 0 ≤ max 1 (2 / K.c) := le_trans zero_le_one (le_max_left _ _)
  refine ⟨kE Cm (max 1 (2 / K.c)) CP 3 + kE Cm (max 1 (2 / K.c)) CP 2, fun q c' Cj' F m hm W => ?_⟩
  obtain ⟨hτ, κ, G, T, hκ0, hκX, hfun, hdep, hCk, hsup, hdiam, hcount⟩ := hR F m hm
  obtain ⟨hs0, hs1⟩ := s_bounds F m hm
  set d := F.adm m hm with hd
  set s := F.βs m ^ (-(1 : ℝ) / 2) with hs
  have hτ0 : 0 < d.τ := tau_pos d hs0 hτ
  have hfin : ∀ i (l : ℕ), l ≤ 6 → ENNReal.ofReal (κ i) * supDeriv (d.E i.1.2.1) i.1.2.1 l ≠ ⊤ := by
    intro i l hl
    by_cases h0 : κ i = 0
    · simp [h0]
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (sup_ne_top d (hκX i h0) hτ0 hl)
  have hT : ∀ i, (sdiam (T i) : ℝ) ≤ Real.log (F.βs m) ^ 5 + 1 := fun i => by
    have h1 : (sdiam (T i) : ℝ) ≤ (sdiam i.1.2.1 : ℝ) + 1 := by exact_mod_cast hdiam i
    linarith [i.1.2.2.1]
  have hr := hfun q c' Cj' W
  have hβ3 := d.three_le
  have hβ0 : 0 ≤ F.βs m ^ (-1 + η) := Real.rpow_nonneg (by linarith) _
  have hk3 := kE_nonneg (Cm := Cm) (by linarith) ha0 hCP0 3
  have hk2 := kE_nonneg (Cm := Cm) (by linarith) ha0 hCP0 2
  refine ⟨T, fun i => tB (κ i) (fun l => supDeriv (d.E i.1.2.1) i.1.2.1 l) Cm s 3,
    fun i => eterm_dep (hdep i) (hr i), fun i => tB_nonneg _ _ (by linarith) hs0.le 3,
    fun i A es Xs R hR0 hXs => eterm_le (hdep i) (hCk i) (hsup i) (hfin i) hCm1 hCm hs0 hs1 (hr i)
      (by norm_num) le_rfl A es Xs hR0 hXs, fun e₁ => ?_, fun e₁ => ?_⟩
  · refine (wsum_final (Cm := Cm) d hs0 hs1 hτ κ T (fun i => i.1.2.1) e₁ hT (hcount e₁) hfin (by linarith) hD hCP0
      (hCP _ hβ3) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hk2 hβ0]
  · have hB : ∀ i (es : Fin (1 + 1) → Link ℤ) (as : Fin (1 + 1) → LieIdx N),
        |dirDeriv (F.remTerm m hm q W (Sum.inr (Sum.inl i))) 0 es (fun k => lieBasis N (as k))| ≤
          tB (κ i) (fun l => supDeriv (d.E i.1.2.1) i.1.2.1 l) Cm s 2 := fun i es as => by
      have h := eterm_le (hdep i) (hCk i) (hsup i) (hfin i) hCm1 hCm hs0 hs1 (hr i) (j := 2) (by norm_num)
        (by norm_num) 0 es (fun k => lieBasis N (as k)) zero_le_one
        (fun k => (YMFlow.Lib.SUChart.norm_lieBasis (as k)).le)
      simpa using h
    refine (caseJ_le (fun i => eterm_dep (hdep i) (hr i)) 0 hB hD e₁).trans ?_
    refine le_trans ?_ ((wsum_final (Cm := Cm) d hs0 hs1 hτ κ T (fun i => i.1.2.1) e₁ hT (hcount e₁) hfin (by linarith)
      hD hCP0 (hCP _ hβ3) (j := 2) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_))
    · exact pow_card_le T (fun i => ENNReal.ofReal (tB (κ i) (fun l => supDeriv (d.E i.1.2.1) i.1.2.1 l) Cm s 2) *
        ENNReal.ofReal ((1 + (sdiam (T i) : ℝ)) ^ D)) e₁
    · nlinarith [mul_nonneg hk3 hβ0]

/-- **l.start from the reading of the `E`-terms on `ℤ⁴`** (which enters as a hypothesis).
-/
theorem start_of_reading (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K)
    (hSt : Stability.Stmt N ε K) (hCmp : M2.Comparison.Stmt N ε K) (hGA : M2.GaussAverage.Stmt N ε K)
    (hRem : M2.Remainder.Stmt N ε K) (H : HaarChart N) (hR : EReading K) : M2.Start.Stmt N ε K :=
  start_of_EB hNo hFl hSt hCmp hGA hRem H (eblock_of_reading hR)

end YMFlow.M2.Proofs.Start
