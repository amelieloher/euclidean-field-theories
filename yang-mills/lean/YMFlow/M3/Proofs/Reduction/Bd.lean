module

public import YMFlow.M3.Proofs.Reduction.Sb

/-!
# l.reduction, helper: the remainder lines are smaller than every power of `R⁻¹`

`E = 𝒢̇ - (χ_R𝒢̇ - 𝒢^χ) = (1 - χ_R)𝒢̇ + A + Aᵀ`, `A = 𝒟(χ_Rℳ̇) - χ_R(𝒟ℳ̇)`, and
`F = 𝒩̇ - (χ_R𝒩̇ - 𝒩^χ) = (1 - χ_R)𝒩̇ + ((1 - χ_R)ℳ̇)𝒦` (with `ℳ̇𝒦 = 0`): `A(e,e')` vanishes unless
`|m_e - m_{e'}| > R - 1` since `𝒟` has range one, and `1 - χ_R` vanishes on the ball of radius `R`
(`bdE`, `bdF`). Both `E(i,j)` with `i`, `j` on one link vanish (`E_diag`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Reduction

open YMFlow

variable {N : ℕ} {c₀ c₁ : ℝ} {Cj₀ Cj₁ : ℕ → ℝ}

section A

variable {X : Lie N} {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ}

theorem lineA_eq (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (i j : FLab N) :
    lineA X χ R i j = ∑' m, (chiR χ R (ptR m.1 - midpt j.1) - chiR χ R (midpt i.1 - midpt j.1)) •
      (Lib.Ward.tl (Dker0 X).lab i m * Lib.Ward.tl (MdotKer X).lab m j) := by
  have s1 := sm_of_nn (nn_D X (MdotKer X)) i j
  have s2 := sm_of_nn (nn_D X (Mc X χ R)) i j
  rw [lineA, cut, Lib.Ward.mm, Lib.Ward.mm, ← tsum_const_smul'', ← s2.summable.tsum_sub (s1.smul _).summable]
  refine tsum_congr fun m => ?_
  show Lib.Ward.tl (Dker0 X).lab i m * (chiR χ R (ptR m.1 - midpt j.1) • Lib.Ward.tl (MdotKer X).lab m j) -
    chiR χ R (midpt i.1 - midpt j.1) • (Lib.Ward.tl (Dker0 X).lab i m * Lib.Ward.tl (MdotKer X).lab m j) = _
  rw [mul_smul_comm, sub_smul]

include hχ in
theorem lineA_zero (hR : 0 < R) {i j : FLab N} (h : enorm4 (midpt i.1 - midpt j.1) ≤ R - 1) : lineA X χ R i j = 0 := by
  rw [lineA_eq]
  refine (tsum_congr fun m => ?_).trans tsum_zero
  by_cases hm : 1 < enorm4 (ptR m.1 - midpt i.1)
  · rw [tl_D_eq_zero X i m hm, zero_mul, smul_zero]
  · have h1 : enorm4 (ptR m.1 - midpt j.1) ≤ R := by
      have := Lib.Taylor.enorm4_add_le (ptR m.1 - midpt i.1) (midpt i.1 - midpt j.1)
      rw [sub_add_sub_cancel] at this
      linarith [not_lt.1 hm]
    rw [Lib.Misc.chiR_one hχ hR h1, Lib.Misc.chiR_one hχ hR (by linarith), sub_self, zero_smul]

include hχ in
theorem lineA_le (i j : FLab N) :
    Lib.Ward.n3 (lineA X χ R i j) ≤ 2 * ∑' m, Lib.Ward.n3 (Lib.Ward.tl (Dker0 X).lab i m) * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab m j) := by
  have hs := (nn_D X (MdotKer X)) i j
  have hc : ∀ m : GLab N, |chiR χ R (ptR m.1 - midpt j.1) - chiR χ R (midpt i.1 - midpt j.1)| ≤ 2 := fun m =>
    (abs_sub _ _).trans (by linarith [Lib.Misc.chiR_abs hχ R (ptR m.1 - midpt j.1), Lib.Misc.chiR_abs hχ R (midpt i.1 - midpt j.1)])
  have hle : ∀ m : GLab N, Lib.Ward.n3 ((chiR χ R (ptR m.1 - midpt j.1) - chiR χ R (midpt i.1 - midpt j.1)) •
      (Lib.Ward.tl (Dker0 X).lab i m * Lib.Ward.tl (MdotKer X).lab m j)) ≤
      2 * (Lib.Ward.n3 (Lib.Ward.tl (Dker0 X).lab i m) * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab m j)) := fun m => by
    rw [Lib.Ward.n3_smul]
    exact mul_le_mul (hc m) (Lib.Ward.n3_mul_le _ _) (Lib.Ward.n3_nonneg _) zero_le_two
  rw [lineA_eq, ← tsum_mul_left]
  exact (Lib.Ward.n3_tsum_le (Lib.Ward.Sm.of_le (hs.mul_left 2) hle)).trans (Summable.tsum_le_tsum hle
    (Lib.Ward.Sm.of_le (hs.mul_left 2) hle) (hs.mul_left 2))

end A

/-- `|1 - χ_R(x - y)|` is smaller than every power of `R⁻¹` against powers of the weights. -/
theorem one_sub_chi_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) {R : ℝ} (hR : 0 < R) (x y : Dir → ℝ) (k : ℕ) :
    |1 - chiR χ R (x - y)| ≤ R⁻¹ ^ k * ((1 + enorm4 x) * (1 + enorm4 y)) ^ k := by
  have := Lib.Ward.wt_nn x; have := Lib.Ward.wt_nn y
  by_cases h : enorm4 (x - y) ≤ R
  · rw [Lib.Misc.chiR_one hχ hR h, sub_self, abs_zero]; positivity
  · have h0 := chiR_nonneg hχ R (x - y)
    have h1 := (abs_le.1 (Lib.Misc.chiR_abs hχ R (x - y))).2
    rw [abs_of_nonneg (by linarith)]
    exact (by linarith : 1 - chiR χ R (x - y) ≤ 1).trans (far_le hR (not_le.1 h) k)

theorem one_sub_chi_abs {χ : ℝ → ℝ} (hχ : IsCutoff χ) (R : ℝ) (x : Dir → ℝ) : |1 - chiR χ R x| ≤ 1 := by
  have h0 := chiR_nonneg hχ R x
  have h1 := (abs_le.1 (Lib.Misc.chiR_abs hχ R x)).2
  rw [abs_le]; constructor <;> linarith

section E

variable {X : Lie N} {χ : ℝ → ℝ} (hχ : IsCutoff χ)

/-- The line `E`. -/
def lineE (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : FLab N → FLab N → Lib.Ward.T3 := fun i j =>
  Lib.Ward.tl (GdotKer X).labFF i j - (cut linkSites linkSites (chiR χ R) (Lib.Ward.tl (GdotKer X).labFF) i j -
    Lib.Ward.tl (GchiKer χ X R).labFF i j)

theorem lineE_eq (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) (i j : FLab N) :
    lineE X χ R i j = (1 - chiR χ R (midpt i.1 - midpt j.1)) • Lib.Ward.tl (GdotKer X).labFF i j +
      (lineA X χ R i j + lineA X χ R j i) := by
  rw [lineE, line_Gchi, cut, sub_smul, one_smul]
  show _ - (chiR χ R (midpt i.1 - midpt j.1) • _ - _) = _
  abel_nf

include hχ in
/-- **`E(i,j) = 0` for `i`, `j` on one link.** -/
theorem E_diag {R : ℝ} (hR : 2 ≤ R) {i j : FLab N} (h : i.1 = j.1) : lineE X χ R i j = 0 := by
  have h0 : enorm4 (midpt i.1 - midpt j.1) = 0 := by rw [h, sub_self]; simp [enorm4, esq]
  rw [lineE_eq, Lib.Misc.chiR_one hχ (by linarith) (by rw [h0]; linarith), sub_self, zero_smul, zero_add,
    lineA_zero hχ (by linarith) (by rw [h0]; linarith),
    lineA_zero hχ (by linarith) (by rw [← Lib.Taylor.enorm4_neg, neg_sub, h0]; linarith), add_zero]

variable (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁)

include hχ W0 W1 in
/-- **`E` is smaller than every power of `R⁻¹`.** -/
theorem bdE (hM : (MdotKer X).PairSymm X ptSites linkSites)
    (hg : Lib.Ward.GG (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (GdotKer X).labFF)) (k : ℕ) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → LB (Lib.Ward.wS linkSites) (Lib.Ward.wS linkSites) K (C * R⁻¹ ^ k) (lineE X χ R) := by
  obtain ⟨K0, C0, hC0, h0⟩ := hg
  obtain ⟨K1, C1, hC1, h1⟩ := sum_dec_gg Lib.Ward.isWt_pt (Lib.Ward.decD W0 W1 X) (ggMd hM)
  refine ⟨K0 + K1 + k, C0 + 2 * (2 * C1 * 2 ^ k), by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have w1 : ∀ i : FLab N, 1 ≤ Lib.Ward.wS linkSites i := Lib.Ward.wS_one_le _
  have hi1 : (R - 1)⁻¹ ≤ 2 * R⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hR0]; linarith
  have hi : (R - 1)⁻¹ ^ k ≤ 2 ^ k * R⁻¹ ^ k := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hi1 k
  have L1 := lb_far (pa := fun i : FLab N => midpt i.1) (pb := fun j : FLab N => midpt j.1)
    (L := fun i j => (1 - chiR χ R (midpt i.1 - midpt j.1)) • Lib.Ward.tl (GdotKer X).labFF i j) hR0 hC0 (K := K0)
    (fun i j => by
      rw [Lib.Ward.n3_smul]
      exact (mul_le_of_le_one_left (Lib.Ward.n3_nonneg _) (one_sub_chi_abs hχ R _)).trans (h0 i j))
    (fun i j hij => by rw [Lib.Misc.chiR_one hχ hR0 hij, sub_self, zero_smul]) k
  have L2 := lb_far (pa := fun i : FLab N => midpt i.1) (pb := fun j : FLab N => midpt j.1) (L := lineA X χ R)
    (by linarith : (0 : ℝ) < R - 1) (by positivity : 0 ≤ 2 * C1) (K := K1)
    (fun i j => (lineA_le hχ i j).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h1 i j).2 zero_le_two))
    (fun i j hij => lineA_zero hχ hR0 hij) k
  have L3 : LB (fun i : FLab N => 1 + enorm4 (midpt i.1)) (fun j : FLab N => 1 + enorm4 (midpt j.1)) (K1 + k)
      (2 * C1 * (R - 1)⁻¹ ^ k) fun i j => lineA X χ R j i := fun i j => (L2 j i).trans (le_of_eq (by ring))
  have o1 : ∀ i : FLab N, 1 ≤ 1 + enorm4 (midpt i.1) := fun i => Lib.Ward.wt_one _
  have hK1 : K0 + k ≤ K0 + K1 + k := by omega
  have hK2 : K1 + k ≤ K0 + K1 + k := by omega
  have hA0 : 0 ≤ 2 * C1 * (R - 1)⁻¹ ^ k := mul_nonneg (by positivity) (pow_nonneg (inv_nonneg.2 (by linarith)) k)
  have L := (L1.up o1 o1 (by positivity) hK1).add ((L2.up o1 o1 hA0 hK2).add
    (L3.up o1 o1 hA0 hK2))
  have e : lineE X χ R = fun i j => (1 - chiR χ R (midpt i.1 - midpt j.1)) • Lib.Ward.tl (GdotKer X).labFF i j +
      (lineA X χ R i j + lineA X χ R j i) := funext fun i => funext fun j => lineE_eq X χ R i j
  rw [e]
  refine L.mono ?_ (fun i => Lib.Ward.wt_nn _) (fun i => Lib.Ward.wt_nn _)
  have : 0 ≤ R⁻¹ ^ k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * C1)]

end E

section F

variable {X : Lie N} {χ : ℝ → ℝ} (hχ : IsCutoff χ) (W0 : LocalTerms N c₀ Cj₀) (W1 : LocalTerms N c₁ Cj₁)

/-- The line `F`. -/
def lineF (W0 : LocalTerms N c₀ Cj₀) (X : Lie N) (χ : ℝ → ℝ) (R : ℝ) : GLab N → FLab N → Lib.Ward.T3 := fun φ j =>
  Lib.Ward.tl (NdotKer X).labGF φ j - (cut ptSites linkSites (chiR χ R) (Lib.Ward.tl (NdotKer X).labGF) φ j -
    Lib.Ward.tl (NchiKer W0 χ X R).labGF φ j)

theorem lineF_eq {R : ℝ} (hmk : Lib.Ward.mm (Lib.Ward.tl (MdotKer X).lab) (Lib.Ward.tl (Kker W0 X).lab) = 0)
    (hnn : Lib.Ward.NN (Mc X χ R) (Kker W0 X)) (hnn' : Lib.Ward.NN (MdotKer X) (Kker W0 X)) (φ : GLab N) (j : FLab N) :
    lineF W0 X χ R φ j = (1 - chiR χ R (ptR φ.1 - midpt j.1)) • Lib.Ward.tl (NdotKer X).labGF φ j +
      ∑' q, (1 - chiR χ R (ptR φ.1 - midpt q.1)) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) := by
  have s1 := sm_of_nn hnn' φ j
  have s2 : Lib.Ward.Sm fun q => chiR χ R (ptR φ.1 - midpt q.1) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) :=
    (Sm.congr' (sm_of_nn hnn φ j)) fun q =>
      smul_mul_assoc (chiR χ R (ptR φ.1 - midpt q.1)) (Lib.Ward.tl (MdotKer X).lab φ q) (Lib.Ward.tl (Kker W0 X).lab q j)
  have h0 : ∑' q, Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j = 0 := congrFun (congrFun hmk φ) j
  have e1 : Lib.Ward.mm (Lib.Ward.tl (Mc X χ R).lab) (Lib.Ward.tl (Kker W0 X).lab) φ j =
      ∑' q, chiR χ R (ptR φ.1 - midpt q.1) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) :=
    tsum_congr fun q =>
      smul_mul_assoc (chiR χ R (ptR φ.1 - midpt q.1)) (Lib.Ward.tl (MdotKer X).lab φ q) (Lib.Ward.tl (Kker W0 X).lab q j)
  have e2 : ∑' q, (1 - chiR χ R (ptR φ.1 - midpt q.1)) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) =
      -Lib.Ward.mm (Lib.Ward.tl (Mc X χ R).lab) (Lib.Ward.tl (Kker W0 X).lab) φ j := by
    rw [e1, ← zero_sub, ← h0, ← s1.summable.tsum_sub s2.summable]
    exact tsum_congr fun q => by rw [sub_smul, one_smul]
  rw [lineF, line_Nchi W0 R hnn, e2, cut, sub_smul, one_smul]
  show _ - (chiR χ R (ptR φ.1 - midpt j.1) • _ - _) = _
  abel_nf

include hχ W1 in
/-- **`F` is smaller than every power of `R⁻¹`.** -/
theorem bdF (hM : (MdotKer X).PairSymm X ptSites linkSites) (hMK : (MdotKer X).mul (Kker W0 X) = 0)
    (hn : Lib.Ward.GG (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) (Lib.Ward.tl (NdotKer X).labGF)) (k : ℕ) :
    ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 2 ≤ R → LB (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) K (C * R⁻¹ ^ k) (lineF W0 X χ R) := by
  obtain ⟨K0, C0, hC0, h0⟩ := hn
  obtain ⟨K3, C3, hC3, h3⟩ := ggMd hM
  have hnn' : Lib.Ward.NN (MdotKer X) (Kker W0 X) := (Lib.Ward.mm_gg_dec Lib.Ward.isWt_link (ggMd hM) (DecL.flip (decK W0 W1 X))).1
  have hmk : Lib.Ward.mm (Lib.Ward.tl (MdotKer X).lab) (Lib.Ward.tl (Kker W0 X).lab) = 0 := by rw [← hnn'.mul_lab, hMK]; rfl
  set f : GLab N → FLab N → Lib.Ward.T3 := fun φ q => ((1 + enorm4 (midpt q.1)) ^ k * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q)) • (1 : Lib.Ward.T3)
    with hfdef
  have nf : ∀ φ q, Lib.Ward.n3 (f φ q) = (1 + enorm4 (midpt q.1)) ^ k * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q) := fun φ q => by
    rw [hfdef, Lib.Ward.n3_smul, n3_one, mul_one,
      abs_of_nonneg (mul_nonneg (pow_nonneg (Lib.Ward.wt_nn (midpt q.1)) k) (Lib.Ward.n3_nonneg _))]
  have hf : Lib.Ward.GG (Lib.Ward.wS ptSites) (Lib.Ward.wS linkSites) f := ⟨K3 + k, C3, hC3, fun φ q => by
    rw [nf]
    have u1 : 1 ≤ 1 + enorm4 (ptR φ.1) := Lib.Ward.wt_one _
    have w0 := Lib.Ward.wt_nn (midpt q.1)
    have hu := pow_le_pow_right₀ u1 (Nat.le_add_right K3 k)
    have h3' : Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q) ≤ C3 * ((1 + enorm4 (ptR φ.1)) ^ K3 * (1 + enorm4 (midpt q.1)) ^ K3) :=
      h3 φ q
    show _ ≤ C3 * ((1 + enorm4 (ptR φ.1)) ^ (K3 + k) * (1 + enorm4 (midpt q.1)) ^ (K3 + k))
    calc (1 + enorm4 (midpt q.1)) ^ k * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q)
        ≤ (1 + enorm4 (midpt q.1)) ^ k * (C3 * ((1 + enorm4 (ptR φ.1)) ^ K3 * (1 + enorm4 (midpt q.1)) ^ K3)) :=
          mul_le_mul_of_nonneg_left h3' (by positivity)
      _ = C3 * ((1 + enorm4 (ptR φ.1)) ^ K3 * (1 + enorm4 (midpt q.1)) ^ (K3 + k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) hC3⟩
  obtain ⟨K2, C2, hC2, h2⟩ := sum_gg_dec Lib.Ward.isWt_link hf (DecL.flip (decK W0 W1 X))
  refine ⟨K0 + K2 + k, C0 + C2, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have L1 := lb_far (pa := fun φ : GLab N => ptR φ.1) (pb := fun j : FLab N => midpt j.1)
    (L := fun φ j => (1 - chiR χ R (ptR φ.1 - midpt j.1)) • Lib.Ward.tl (NdotKer X).labGF φ j) hR0 hC0 (K := K0)
    (fun φ j => by
      rw [Lib.Ward.n3_smul]
      exact (mul_le_of_le_one_left (Lib.Ward.n3_nonneg _) (one_sub_chi_abs hχ R _)).trans (h0 φ j))
    (fun φ j hij => by rw [Lib.Misc.chiR_one hχ hR0 hij, sub_self, zero_smul]) k
  have L2 : LB (fun φ : GLab N => 1 + enorm4 (ptR φ.1)) (fun j : FLab N => 1 + enorm4 (midpt j.1)) (K2 + k)
      (C2 * R⁻¹ ^ k) fun φ j =>
        ∑' q, (1 - chiR χ R (ptR φ.1 - midpt q.1)) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) := by
    intro φ j
    have u0 := Lib.Ward.wt_nn (ptR φ.1)
    have w1 : 1 ≤ 1 + enorm4 (midpt j.1) := Lib.Ward.wt_one _
    have hle : ∀ q : FLab N, Lib.Ward.n3 ((1 - chiR χ R (ptR φ.1 - midpt q.1)) •
        (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j)) ≤
        R⁻¹ ^ k * (1 + enorm4 (ptR φ.1)) ^ k * (Lib.Ward.n3 (f φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j)) := fun q => by
      rw [Lib.Ward.n3_smul, nf]
      have := Lib.Ward.wt_nn (midpt q.1)
      calc |1 - chiR χ R (ptR φ.1 - midpt q.1)| * Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j)
          ≤ (R⁻¹ ^ k * ((1 + enorm4 (ptR φ.1)) * (1 + enorm4 (midpt q.1))) ^ k) *
            (Lib.Ward.n3 (Lib.Ward.tl (MdotKer X).lab φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j)) :=
            mul_le_mul (one_sub_chi_le hχ hR0 _ _ k) (Lib.Ward.n3_mul_le _ _) (Lib.Ward.n3_nonneg _) (by positivity)
        _ = _ := by rw [mul_pow]; ring
    have hsum : Summable fun q : FLab N =>
        R⁻¹ ^ k * (1 + enorm4 (ptR φ.1)) ^ k * (Lib.Ward.n3 (f φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j)) :=
      (h2 φ j).1.mul_left _
    have hb : ∑' q, Lib.Ward.n3 (f φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j) ≤
        C2 * ((1 + enorm4 (ptR φ.1)) ^ K2 * (1 + enorm4 (midpt j.1)) ^ K2) := (h2 φ j).2
    have hw := pow_le_pow_right₀ w1 (Nat.le_add_right K2 k)
    calc Lib.Ward.n3 (∑' q, (1 - chiR χ R (ptR φ.1 - midpt q.1)) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j))
        ≤ ∑' q, R⁻¹ ^ k * (1 + enorm4 (ptR φ.1)) ^ k * (Lib.Ward.n3 (f φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j)) :=
          (Lib.Ward.n3_tsum_le (Lib.Ward.Sm.of_le hsum hle)).trans (Summable.tsum_le_tsum hle (Lib.Ward.Sm.of_le hsum hle) hsum)
      _ = R⁻¹ ^ k * (1 + enorm4 (ptR φ.1)) ^ k * ∑' q, Lib.Ward.n3 (f φ q) * Lib.Ward.n3 (Lib.Ward.tl (Kker W0 X).lab q j) := tsum_mul_left
      _ ≤ R⁻¹ ^ k * (1 + enorm4 (ptR φ.1)) ^ k *
          (C2 * ((1 + enorm4 (ptR φ.1)) ^ K2 * (1 + enorm4 (midpt j.1)) ^ K2)) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = C2 * R⁻¹ ^ k * ((1 + enorm4 (ptR φ.1)) ^ (K2 + k) * (1 + enorm4 (midpt j.1)) ^ K2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) (by positivity)
  have o1 : ∀ φ : GLab N, 1 ≤ 1 + enorm4 (ptR φ.1) := fun _ => Lib.Ward.wt_one _
  have o2 : ∀ j : FLab N, 1 ≤ 1 + enorm4 (midpt j.1) := fun _ => Lib.Ward.wt_one _
  have L := (L1.up o1 o2 (by positivity) (by omega : K0 + k ≤ K0 + K2 + k)).add
    (L2.up o1 o2 (by positivity) (by omega : K2 + k ≤ K0 + K2 + k))
  have hnn := nnMcK W0 W1 hM R hχ hR0
  have e : lineF W0 X χ R = fun φ j => (1 - chiR χ R (ptR φ.1 - midpt j.1)) • Lib.Ward.tl (NdotKer X).labGF φ j +
      ∑' q, (1 - chiR χ R (ptR φ.1 - midpt q.1)) • (Lib.Ward.tl (MdotKer X).lab φ q * Lib.Ward.tl (Kker W0 X).lab q j) :=
    funext fun φ => funext fun j => lineF_eq W0 hmk hnn hnn' φ j
  rw [e]
  exact L.mono (le_of_eq (by ring)) (fun _ => Lib.Ward.wt_nn _) (fun _ => Lib.Ward.wt_nn _)

end F

end YMFlow.M3.Proofs.Reduction
