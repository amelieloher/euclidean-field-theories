module

public import YMFlow.M3.Proofs.Kernels.Poly
public import Mathlib.Analysis.Real.Pi.Bounds
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.kernels, helper: the lattice extension of a singular symbol

`ext χ n σ d = ∫_B σ(k)(e^{ik·d} - χ(4|k|²)T_n(ik·d)) dk` over the box `B = [-π,π]⁴` (the closed ball of radius `π`
for the sup norm), with `T_n` the first `n` terms of the exponential series (helper Ex.Bracket, `br χ (n+3)`).
For a symbol continuous on `0 < ‖k‖ < 4` with `|σ(k)| ≤ C‖k‖^a` near `0` and `a + n + 4 > 0` the integrand is
integrable; changing `n` changes `ext` by a polynomial in `d`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

namespace YMFlow.M3.Proofs.Kernels

/-- The box `[-π,π]⁴`. -/
def Box : Set (Dir → ℝ) := Metric.closedBall 0 π

/-- The domain of the symbols: `0 < ‖k‖ < 4`. -/
def Om : Set (Dir → ℝ) := {k | k ≠ 0 ∧ ‖k‖ < 4}

lemma isOpen_Om : IsOpen Om :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

lemma measurableSet_Box : MeasurableSet Box := Metric.isClosed_closedBall.measurableSet

lemma mem_Box {k : Dir → ℝ} : k ∈ Box ↔ ‖k‖ ≤ π := mem_closedBall_zero_iff

lemma mem_Om_of_Box {k : Dir → ℝ} (hk : k ∈ Box) (h0 : k ≠ 0) : k ∈ Om :=
  ⟨h0, lt_of_le_of_lt (mem_Box.1 hk) (by linarith [Real.pi_lt_four])⟩

lemma volume_Box_lt_top : volume Box < ⊤ := measure_closedBall_lt_top

/-- The bracket with `n` subtracted Taylor terms. -/
def bk (χ : ℝ → ℝ) (n : ℕ) (k d : Dir → ℝ) : ℂ := Lib.Taylor.br χ ((n : ℤ) + 3) k d

lemma nT_add_three (n : ℕ) : Lib.Taylor.nT ((n : ℤ) + 3) = n := by unfold Lib.Taylor.nT; omega

lemma bk_eq (χ : ℝ → ℝ) (n : ℕ) (k d : Dir → ℝ) :
    bk χ n k d = Complex.exp (I * (M3.Extension.kdot k d : ℂ)) -
      (χ (4 * esq k) : ℂ) * Lib.Taylor.texp n (I * (M3.Extension.kdot k d : ℂ)) := by
  rw [bk, Lib.Taylor.br, nT_add_three]

lemma norm_bk_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) (n : ℕ) (k d : Dir → ℝ) :
    ‖bk χ n k d‖ ≤ Lib.Taylor.cB n * (‖k‖ * max 1 ‖d‖) ^ n := by
  have := Lib.Taylor.norm_br_le hχ ((n : ℤ) + 3) k d
  rwa [nT_add_three] at this

lemma continuous_bk {χ : ℝ → ℝ} (hχ : Continuous χ) (n : ℕ) (d : Dir → ℝ) :
    Continuous fun k => bk χ n k d := by
  simp only [bk_eq, Lib.Taylor.texp, M3.Extension.kdot, esq]
  fun_prop

/-- The lattice extension. -/
def ext (χ : ℝ → ℝ) (n : ℕ) (σ : (Dir → ℝ) → ℂ) (d : Dir → ℝ) : ℂ := ∫ k in Box, σ k * bk χ n k d

/-- Continuity on `Om` and the bound `C‖k‖^a` near `0`. -/
def SymBd (a : ℤ) (σ : (Dir → ℝ) → ℂ) : Prop :=
  ContinuousOn σ Om ∧ ∃ C : ℝ, ∀ k, k ≠ 0 → ‖k‖ ≤ 1 → ‖σ k‖ ≤ C * ‖k‖ ^ (a : ℝ)

/-! ## Integrability on the box -/

lemma ae_restrict_ne_zero (s : Set (Dir → ℝ)) : ∀ᵐ k ∂(volume.restrict s), k ≠ 0 :=
  ae_restrict_of_ae Lib.Taylor.ae_ne_zero

lemma aesm_of_continuousOn {f : (Dir → ℝ) → ℂ} (hf : ContinuousOn f (Box \ {0})) :
    AEStronglyMeasurable f (volume.restrict Box) := by
  have h := hf.aestronglyMeasurable (μ := volume) (measurableSet_Box.diff (measurableSet_singleton 0))
  rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))] at h

/-- A function continuous on `B \ {0}` with `‖f‖ ≤ K(‖k‖^s + 1)` there, `s > -4`, is integrable on `B`. -/
lemma integrableOn_of_bound {f : (Dir → ℝ) → ℂ} (hf : ContinuousOn f (Box \ {0})) {s K : ℝ} (hs : -4 < s)
    (hb : ∀ k ∈ Box, k ≠ 0 → ‖f k‖ ≤ K * (‖k‖ ^ s + 1)) : IntegrableOn f Box := by
  have hg : Integrable (fun k => K * (Lib.Taylor.ann 0 π (-s) k + 1)) (volume.restrict Box) := by
    refine Integrable.const_mul ?_ K
    refine Integrable.add ?_ ?_
    · exact (Lib.Taylor.ann_integrable (Or.inr (by linarith))).integrableOn
    · exact integrableOn_const volume_Box_lt_top.ne
  refine hg.mono' (aesm_of_continuousOn hf) ?_
  filter_upwards [ae_restrict_ne_zero Box, ae_restrict_mem measurableSet_Box] with k hk0 hkB
  have h1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
  rw [Lib.Taylor.ann_of_mem h1 (mem_Box.1 hkB), neg_neg]
  exact hb k hkB hk0

/-- The bound of a symbol on the box: `‖σ‖ ≤ K(‖k‖^a + 1)`. -/
lemma SymBd.bound_box {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k ∈ Box, k ≠ 0 → ‖σ k‖ ≤ K * (‖k‖ ^ (a : ℝ) + 1) := by
  obtain ⟨C, hC⟩ := hσ.2
  have hcpt : IsCompact (Box ∩ {k | 1 ≤ ‖k‖}) :=
    (isCompact_closedBall 0 π).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : Box ∩ {k | 1 ≤ ‖k‖} ⊆ Om := fun k hk => by
    refine mem_Om_of_Box hk.1 ?_
    intro h; have := hk.2; simp only [h, Set.mem_setOf_eq, norm_zero] at this; norm_num at this
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn (hσ.1.mono hsub)
  refine ⟨max (max C M) 0, le_max_right _ _, fun k hkB hk0 => ?_⟩
  have h1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hp : 0 ≤ ‖k‖ ^ (a : ℝ) := Real.rpow_nonneg h1.le _
  have hK0 : 0 ≤ max (max C M) 0 := le_max_right _ _
  rcases le_or_gt ‖k‖ 1 with hk1 | hk1
  · calc ‖σ k‖ ≤ C * ‖k‖ ^ (a : ℝ) := hC k hk0 hk1
      _ ≤ max (max C M) 0 * ‖k‖ ^ (a : ℝ) := by gcongr; exact (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ _ := by nlinarith
  · calc ‖σ k‖ ≤ M := hM k ⟨hkB, hk1.le⟩
      _ ≤ max (max C M) 0 * 1 := by rw [mul_one]; exact (le_max_right _ _).trans (le_max_left _ _)
      _ ≤ _ := by gcongr; linarith

lemma continuousOn_Box_diff {σ : (Dir → ℝ) → ℂ} (hσ : ContinuousOn σ Om) : ContinuousOn σ (Box \ {0}) :=
  hσ.mono fun _ hk => mem_Om_of_Box hk.1 hk.2

/-- `‖k‖^b ≤ π^b` on the box for `b ≥ 0`. -/
lemma pow_le_pi_pow {k : Dir → ℝ} (hk : k ∈ Box) (b : ℕ) : ‖k‖ ^ b ≤ π ^ b :=
  pow_le_pow_left₀ (norm_nonneg _) (mem_Box.1 hk) b

/-- The integrand of `ext` is integrable for `a + n + 4 > 0`. -/
lemma integrableOn_ext {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {n : ℕ} (han : 0 < a + n + 4) (d : Dir → ℝ) : IntegrableOn (fun k => σ k * bk χ n k d) Box := by
  obtain ⟨K, hK, hb⟩ := hσ.bound_box
  set M := Lib.Taylor.cB n * max 1 ‖d‖ ^ n
  have hM : 0 ≤ M := by have := Lib.Taylor.one_le_cB n; positivity
  refine integrableOn_of_bound ((continuousOn_Box_diff hσ.1).mul
    (continuous_bk hχ.1.continuous n d).continuousOn) (s := (a : ℝ) + n) (K := K * M * (1 + π ^ n))
    (by have : (-4 : ℤ) < a + n := by omega
        exact_mod_cast this) fun k hkB hk0 => ?_
  have h1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hbk : ‖bk χ n k d‖ ≤ M * ‖k‖ ^ n := by
    refine (norm_bk_le hχ n k d).trans (le_of_eq ?_); rw [mul_pow]; ring
  have hpi := pow_le_pi_pow hkB n
  have e : ‖k‖ ^ ((a : ℝ) + n) = ‖k‖ ^ (a : ℝ) * ‖k‖ ^ n := by
    rw [Real.rpow_add h1, Real.rpow_natCast]
  have hp : 0 ≤ ‖k‖ ^ (a : ℝ) := Real.rpow_nonneg h1.le _
  have hpn : 0 ≤ ‖k‖ ^ n := pow_nonneg h1.le n
  rw [norm_mul, e]
  calc ‖σ k‖ * ‖bk χ n k d‖ ≤ K * (‖k‖ ^ (a : ℝ) + 1) * (M * ‖k‖ ^ n) :=
        mul_le_mul (hb k hkB hk0) hbk (norm_nonneg _) (by positivity)
    _ = K * M * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + ‖k‖ ^ n) := by ring
    _ ≤ K * M * (1 + π ^ n) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + 1) := by
        have hKM : 0 ≤ K * M := mul_nonneg hK hM
        have h2 : ‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + ‖k‖ ^ n ≤
            (1 + π ^ n) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + 1) := by
          have : 0 ≤ ‖k‖ ^ (a : ℝ) * ‖k‖ ^ n := mul_nonneg hp hpn
          have : 0 ≤ π ^ n := pow_nonneg Real.pi_pos.le n
          nlinarith
        calc K * M * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + ‖k‖ ^ n)
            ≤ K * M * ((1 + π ^ n) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ n + 1)) := by gcongr
          _ = _ := by ring

/-! ## The moments `∫ σχ̃(ik·d)^j` are polynomials in `d` -/

/-- `χ̃(k) = χ(4|k|²)`. -/
def chiT (χ : ℝ → ℝ) (k : Dir → ℝ) : ℝ := χ (4 * esq k)

lemma norm_chiT_le {χ : ℝ → ℝ} (hχ : IsCutoff χ) (k : Dir → ℝ) : ‖(chiT χ k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  have := hχ.2.1 (4 * esq k) (by unfold esq; positivity)
  rw [chiT, abs_le]; constructor <;> linarith

lemma isPolyD_kdot (k : Dir → ℝ) : IsPolyD 1 fun d => I * (M3.Extension.kdot k d : ℂ) := by
  have : (fun d : Dir → ℝ => I * (M3.Extension.kdot k d : ℂ)) =
      fun d => ∑ a : Dir, (I * (k a : ℂ)) * (d a : ℂ) := by
    funext d; simp [M3.Extension.kdot, Finset.mul_sum, mul_assoc]
  rw [this]
  exact isPolyD_sum _ fun a _ => (isPolyD_coord a).const_mul _

lemma isPolyD_kdot_pow (k : Dir → ℝ) (j : ℕ) : IsPolyD j fun d => (I * (M3.Extension.kdot k d : ℂ)) ^ j := by
  have := (isPolyD_kdot k).pow j
  simpa using this

lemma isPolyD_texp (k : Dir → ℝ) (n : ℕ) : IsPolyD n fun d => Lib.Taylor.texp n (I * (M3.Extension.kdot k d : ℂ)) := by
  unfold Lib.Taylor.texp
  refine isPolyD_sum _ fun j hj => ?_
  have h := (isPolyD_kdot_pow k j).const_mul ((j.factorial : ℂ)⁻¹)
  have hj' : j ≤ n := (Finset.mem_range.1 hj).le
  simpa [div_eq_inv_mul] using h.mono hj'

/-- Integrability of `σ g` for `‖g‖ ≤ M‖k‖^j` on the box and `a + j + 4 > 0`. -/
lemma integrableOn_sym_mul {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {g : (Dir → ℝ) → ℂ}
    (hg : ContinuousOn g (Box \ {0})) {j : ℕ} {M : ℝ} (hM : 0 ≤ M) (hgb : ∀ k ∈ Box, ‖g k‖ ≤ M * ‖k‖ ^ j)
    (haj : 0 < a + j + 4) : IntegrableOn (fun k => σ k * g k) Box := by
  obtain ⟨K, hK, hb⟩ := hσ.bound_box
  refine integrableOn_of_bound ((continuousOn_Box_diff hσ.1).mul hg) (s := (a : ℝ) + j)
    (K := K * M * (1 + π ^ j))
    (by have : (-4 : ℤ) < a + j := by omega
        exact_mod_cast this) fun k hkB hk0 => ?_
  have h1 : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have hpi := pow_le_pi_pow hkB j
  have e : ‖k‖ ^ ((a : ℝ) + j) = ‖k‖ ^ (a : ℝ) * ‖k‖ ^ j := by
    rw [Real.rpow_add h1, Real.rpow_natCast]
  have hp : 0 ≤ ‖k‖ ^ (a : ℝ) := Real.rpow_nonneg h1.le _
  have hpn : 0 ≤ ‖k‖ ^ j := pow_nonneg h1.le j
  rw [norm_mul, e]
  calc ‖σ k‖ * ‖g k‖ ≤ K * (‖k‖ ^ (a : ℝ) + 1) * (M * ‖k‖ ^ j) :=
        mul_le_mul (hb k hkB hk0) (hgb k hkB) (norm_nonneg _) (by positivity)
    _ = K * M * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + ‖k‖ ^ j) := by ring
    _ ≤ K * M * (1 + π ^ j) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + 1) := by
        have hKM : 0 ≤ K * M := mul_nonneg hK hM
        have h2 : ‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + ‖k‖ ^ j ≤
            (1 + π ^ j) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + 1) := by
          have : 0 ≤ ‖k‖ ^ (a : ℝ) * ‖k‖ ^ j := mul_nonneg hp hpn
          have : 0 ≤ π ^ j := pow_nonneg Real.pi_pos.le j
          nlinarith
        calc K * M * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + ‖k‖ ^ j)
            ≤ K * M * ((1 + π ^ j) * (‖k‖ ^ (a : ℝ) * ‖k‖ ^ j + 1)) := by gcongr
          _ = _ := by ring

lemma norm_I_kdot_pow_le (k d : Dir → ℝ) (j : ℕ) :
    ‖(I * (M3.Extension.kdot k d : ℂ)) ^ j‖ ≤ (4 * ‖d‖) ^ j * ‖k‖ ^ j := by
  rw [norm_pow, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Lib.Taylor.abs_kdot_le k d).trans (le_of_eq (by ring))) j

/-- The moment `∫_B σ χ̃ (ik·d)^j` is integrable and a polynomial of degree `j` in `d`. -/
lemma integrableOn_mom {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {j : ℕ} (haj : 0 < a + j + 4) (d : Dir → ℝ) :
    IntegrableOn (fun k => σ k * ((chiT χ k : ℂ) * (I * (M3.Extension.kdot k d : ℂ)) ^ j)) Box := by
  refine integrableOn_sym_mul hσ ?_ (M := (4 * ‖d‖) ^ j) (by positivity) (fun k _ => ?_) haj
  · refine Continuous.continuousOn ?_
    have := hχ.1.continuous
    simp only [chiT, M3.Extension.kdot, esq]
    fun_prop
  · rw [norm_mul]
    calc ‖(chiT χ k : ℂ)‖ * ‖(I * (M3.Extension.kdot k d : ℂ)) ^ j‖ ≤ 1 * ((4 * ‖d‖) ^ j * ‖k‖ ^ j) :=
          mul_le_mul (norm_chiT_le hχ k) (norm_I_kdot_pow_le k d j) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

lemma isPolyD_mom {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {j : ℕ} (haj : 0 < a + j + 4) :
    IsPolyD j fun d => ∫ k in Box, σ k * ((chiT χ k : ℂ) * (I * (M3.Extension.kdot k d : ℂ)) ^ j) :=
  isPolyD_integral (fun k => by
      have := (isPolyD_kdot_pow k j).const_mul (σ k * (chiT χ k : ℂ))
      simpa [mul_assoc] using this) (integrableOn_mom hχ hσ haj)

/-- **Changing the number of subtracted terms** changes `ext` by a polynomial. -/
lemma isPolyD_ext_sub {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {n n' : ℕ} (hnn : n ≤ n') (han : 0 < a + n + 4) :
    IsPolyD n' fun d => ext χ n σ d - ext χ n' σ d := by
  have e : ∀ d, ext χ n σ d - ext χ n' σ d = ∑ j ∈ Finset.Ico n n', ((j.factorial : ℂ)⁻¹ *
      ∫ k in Box, σ k * ((chiT χ k : ℂ) * (I * (M3.Extension.kdot k d : ℂ)) ^ j)) := fun d => by
    have hJ : ∀ j ∈ Finset.Ico n n', 0 < a + j + 4 := fun j hj => by
      have := (Finset.mem_Ico.1 hj).1; omega
    unfold ext
    rw [← integral_sub (integrableOn_ext hχ hσ han d)
      (integrableOn_ext hχ hσ (show 0 < a + (n' : ℤ) + 4 by omega) d)]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun j hj => (integrableOn_mom hχ hσ (hJ j hj) d).const_mul _]
    refine setIntegral_congr_fun measurableSet_Box fun k _ => ?_
    simp only [bk_eq, Lib.Taylor.texp]
    rw [← Finset.sum_range_add_sum_Ico _ hnn]
    generalize Complex.exp (I * (M3.Extension.kdot k d : ℂ)) = E
    rw [show ∀ (X Y c : ℂ), σ k * (E - c * X) - σ k * (E - c * (X + Y)) = σ k * c * Y from
      fun X Y c => by ring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [chiT]; ring
  simp_rw [e]
  refine isPolyD_sum _ fun j hj => ?_
  have hj' : 0 < a + j + 4 := by have := (Finset.mem_Ico.1 hj).1; omega
  exact ((isPolyD_mom hχ hσ hj').const_mul _).mono (Finset.mem_Ico.1 hj).2.le

end YMFlow.M3.Proofs.Kernels
