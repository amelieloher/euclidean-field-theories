module

public import YMFlow.M3.Proofs.Kernels.ExtA

/-!
# l.kernels, helper: convolution of the lattice extension with a summable kernel (E2)

For lattice coefficients `p_z` at the displacements `u_z` with all moments and the symbol
`p̂(k) = Σ_z p_z e^{-ik·u_z}`: `Σ_z p_z ext_n(σ)(d - u_z) = ext_n(p̂σ)(d) + (polynomial of degree n in d)`.
The defect is `∫_B σχ̃(Σ_z p_z T_n(ik·(d - u_z)) - p̂T_n(ik·d))`, a polynomial since `T_n` is.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real Complex

namespace YMFlow.M3.Proofs.Kernels

/-- All moments: `Σ_z |p_z|(1+‖u_z‖)^M < ∞`. -/
def Mom (p : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) : Prop := ∀ M : ℕ, Summable fun z => ‖p z‖ * (1 + ‖u z‖) ^ M

/-- The symbol `p̂(k) = Σ_z p_z e^{-ik·u_z}`. -/
def symb (p : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (k : Dir → ℝ) : ℂ :=
  ∑' z, p z * Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ)))

/-- `T_n(ik·d)`. -/
def tT (n : ℕ) (k d : Dir → ℝ) : ℂ := Lib.Taylor.texp n (I * (M3.Extension.kdot k d : ℂ))

lemma norm_exp_sub_texp_le' (n : ℕ) (t : ℝ) :
    ‖Complex.exp (I * t) - Lib.Taylor.texp n (I * t)‖ ≤ (n + 2) * |t| ^ n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Lib.Taylor.texp, norm_exp_I_mul_ofReal]
  · exact Lib.Taylor.norm_exp_sub_texp_le n h t

lemma kdot_sub (k d u : Dir → ℝ) :
    M3.Extension.kdot k (d - u) = M3.Extension.kdot k d - M3.Extension.kdot k u := by
  simp [M3.Extension.kdot, mul_sub, Finset.sum_sub_distrib]

lemma norm_exp_neg_I_kdot (k d : Dir → ℝ) : ‖Complex.exp (-(I * (M3.Extension.kdot k d : ℂ)))‖ = 1 := by
  rw [show -(I * (M3.Extension.kdot k d : ℂ)) = I * ((-M3.Extension.kdot k d : ℝ) : ℂ) by push_cast; ring]
  exact norm_exp_I_mul_ofReal _

/-- `‖T_n(ik·(d-u)) - e^{-ik·u}T_n(ik·d)‖ ≤ (n+2)4ⁿ‖k‖ⁿ(‖d-u‖ⁿ + ‖d‖ⁿ)`. -/
lemma norm_tT_shift_le (n : ℕ) (k d u : Dir → ℝ) :
    ‖tT n k (d - u) - Complex.exp (-(I * (M3.Extension.kdot k u : ℂ))) * tT n k d‖ ≤
      (n + 2) * 4 ^ n * ‖k‖ ^ n * (‖d - u‖ ^ n + ‖d‖ ^ n) := by
  have e : tT n k (d - u) - Complex.exp (-(I * (M3.Extension.kdot k u : ℂ))) * tT n k d =
      -(Complex.exp (I * (M3.Extension.kdot k (d - u) : ℂ)) - tT n k (d - u)) +
        Complex.exp (-(I * (M3.Extension.kdot k u : ℂ))) *
          (Complex.exp (I * (M3.Extension.kdot k d : ℂ)) - tT n k d) := by
    rw [kdot_sub]
    have : Complex.exp (I * ((M3.Extension.kdot k d - M3.Extension.kdot k u : ℝ) : ℂ)) =
        Complex.exp (-(I * (M3.Extension.kdot k u : ℂ))) * Complex.exp (I * (M3.Extension.kdot k d : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_mul, norm_exp_neg_I_kdot, one_mul]
  have h1 := norm_exp_sub_texp_le' n (M3.Extension.kdot k (d - u))
  have h2 := norm_exp_sub_texp_le' n (M3.Extension.kdot k d)
  have b1 : |M3.Extension.kdot k (d - u)| ^ n ≤ 4 ^ n * ‖k‖ ^ n * ‖d - u‖ ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Lib.Taylor.abs_kdot_le k _).trans (le_of_eq (by ring))) n
  have b2 : |M3.Extension.kdot k d| ^ n ≤ 4 ^ n * ‖k‖ ^ n * ‖d‖ ^ n := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Lib.Taylor.abs_kdot_le k _).trans (le_of_eq (by ring))) n
  unfold tT
  have hn : (0 : ℝ) ≤ n + 2 := by positivity
  calc _ ≤ (n + 2) * |M3.Extension.kdot k (d - u)| ^ n + (n + 2) * |M3.Extension.kdot k d| ^ n :=
        add_le_add h1 h2
    _ ≤ (n + 2) * (4 ^ n * ‖k‖ ^ n * ‖d - u‖ ^ n) + (n + 2) * (4 ^ n * ‖k‖ ^ n * ‖d‖ ^ n) := by gcongr
    _ = _ := by ring

/-- `‖T_n(ik·d)‖ ≤ n(1 + 4‖k‖‖d‖)ⁿ`. -/
lemma norm_tT_le (n : ℕ) (k d : Dir → ℝ) : ‖tT n k d‖ ≤ n * (1 + 4 * (‖k‖ * ‖d‖)) ^ n :=
  Lib.Taylor.norm_texp_le n _ _ (by have : 0 ≤ ‖k‖ * ‖d‖ := by positivity
                                    linarith)
    ((Lib.Taylor.abs_kdot_le k d).trans (by linarith))

lemma continuous_tT (n : ℕ) (d : Dir → ℝ) : Continuous fun k => tT n k d := by
  unfold tT Lib.Taylor.texp M3.Extension.kdot; fun_prop

/-- Summability of `p_z F(u_z)` for `‖F(u)‖ ≤ A(1+‖u‖)^M`. -/
lemma Mom.summable {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) {F : Pt ℤ → ℂ} {A : ℝ} {M : ℕ}
    (hF : ∀ z, ‖F z‖ ≤ A * (1 + ‖u z‖) ^ M) : Summable fun z => p z * F z := by
  refine Summable.of_norm_bounded ((hp M).mul_left A) fun z => ?_
  rw [norm_mul]
  calc ‖p z‖ * ‖F z‖ ≤ ‖p z‖ * (A * (1 + ‖u z‖) ^ M) := mul_le_mul_of_nonneg_left (hF z) (norm_nonneg _)
    _ = A * (‖p z‖ * (1 + ‖u z‖) ^ M) := by ring

/-- `(1 + c(‖d‖+‖u‖))^n ≤ (1+c‖d‖)^n (1+c)^n (1+‖u‖)^n`. -/
lemma pow_shift_le (n : ℕ) {c : ℝ} (hc : 0 ≤ c) (d u : Dir → ℝ) :
    (1 + c * ‖d - u‖) ^ n ≤ ((1 + c * ‖d‖) * (1 + c)) ^ n * (1 + ‖u‖) ^ n := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ n
  have h1 : ‖d - u‖ ≤ ‖d‖ + ‖u‖ := norm_sub_le d u
  have h2 := norm_nonneg d
  have h3 := norm_nonneg u
  have : c * ‖d - u‖ ≤ c * ‖d‖ + c * ‖u‖ := by nlinarith
  nlinarith [mul_nonneg hc h2, mul_nonneg hc h3, mul_nonneg (mul_nonneg hc h2) h3,
    mul_nonneg (mul_nonneg hc hc) h2, mul_nonneg (mul_nonneg hc hc) h3,
    mul_nonneg (mul_nonneg (mul_nonneg hc hc) h2) h3]

lemma summable_tT {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (n : ℕ) (k d : Dir → ℝ) :
    Summable fun z => p z * tT n k (d - u z) := by
  refine hp.summable (A := n * ((1 + 4 * ‖k‖ * ‖d‖) * (1 + 4 * ‖k‖)) ^ n) (M := n) fun z => ?_
  refine (norm_tT_le n k (d - u z)).trans ?_
  rw [mul_assoc]
  gcongr
  have := pow_shift_le n (show 0 ≤ 4 * ‖k‖ by positivity) d (u z)
  calc (1 + 4 * (‖k‖ * ‖d - u z‖)) ^ n = (1 + 4 * ‖k‖ * ‖d - u z‖) ^ n := by ring_nf
    _ ≤ _ := this

lemma summable_symb {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (k : Dir → ℝ) :
    Summable fun z => p z * Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ))) :=
  hp.summable (A := 1) (M := 0) fun z => by simp [norm_exp_neg_I_kdot]

lemma Mom.summable_norm {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) : Summable fun z => ‖p z‖ :=
  (hp 0).congr fun z => by simp

lemma norm_symb_le {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (k : Dir → ℝ) :
    ‖symb p u k‖ ≤ ∑' z, ‖p z‖ := by
  refine (norm_tsum_le_tsum_norm (summable_symb hp k).norm).trans ?_
  refine Summable.tsum_le_tsum (fun z => ?_) (summable_symb hp k).norm hp.summable_norm
  rw [norm_mul, norm_exp_neg_I_kdot, mul_one]

lemma continuous_symb {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) : Continuous (symb p u) := by
  refine continuous_tsum (fun z => ?_) hp.summable_norm fun z k => ?_
  · unfold M3.Extension.kdot; fun_prop
  · rw [norm_mul, norm_exp_neg_I_kdot, mul_one]

lemma SymBd.mul_continuous_bdd {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {g : (Dir → ℝ) → ℂ}
    (hg : Continuous g) {S : ℝ} (hS : ∀ k, ‖g k‖ ≤ S) : SymBd a fun k => g k * σ k := by
  refine ⟨hg.continuousOn.mul hσ.1, ?_⟩
  obtain ⟨C, hC⟩ := hσ.2
  refine ⟨max S 0 * C, fun k hk0 hk1 => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul ((hS k).trans (le_max_left _ _)) (hC k hk0 hk1) (norm_nonneg _) (le_max_right _ _)

/-- The defect integrand. -/
def defE (χ : ℝ → ℝ) (n : ℕ) (σ : (Dir → ℝ) → ℂ) (p : Pt ℤ → ℂ) (u : Pt ℤ → Dir → ℝ) (k d : Dir → ℝ) : ℂ :=
  σ k * ((chiT χ k : ℂ) * ((∑' z, p z * tT n k (d - u z)) - symb p u k * tT n k d))

lemma integrableOn_defE {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {n : ℕ} (han : 0 < a + n + 4) {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) (d : Dir → ℝ) :
    IntegrableOn (fun k => defE χ n σ p u k d) Box := by
  set M : ℝ := ∑' z, ‖p z‖ * ((n + 2) * 4 ^ n * ((‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n + ‖d‖ ^ n))
  have hsM : Summable fun z => ‖p z‖ * ((n + 2) * 4 ^ n * ((‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n +
      ‖d‖ ^ n)) := by
    have h1 := (hp n).mul_left ((n + 2) * 4 ^ n * (‖d‖ + 1) ^ n)
    have h2 := (hp 0).mul_left ((n + 2) * 4 ^ n * ‖d‖ ^ n)
    refine (h1.add h2).congr fun z => ?_
    simp only [pow_zero, mul_one]; ring
  have hM : 0 ≤ M := tsum_nonneg fun z => by positivity
  refine integrableOn_sym_mul hσ ?_ hM (fun k hk => ?_) han
  · have hc1 : ContinuousOn (fun k => ∑' z, p z * tT n k (d - u z)) Box := by
      refine continuousOn_tsum (fun z => ((continuous_tT n _).const_mul _).continuousOn)
        ((hp n).mul_left (n * ((1 + 4 * π * ‖d‖) * (1 + 4 * π)) ^ n)) fun z k hk => ?_
      have hk' := mem_Box.1 hk
      have h3 := pow_shift_le n (show 0 ≤ 4 * π by positivity) d (u z)
      have h4 : (1 + 4 * (‖k‖ * ‖d - u z‖)) ^ n ≤ (1 + 4 * π * ‖d - u z‖) ^ n := by
        have : 4 * (‖k‖ * ‖d - u z‖) ≤ 4 * π * ‖d - u z‖ := by nlinarith [norm_nonneg (d - u z)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) n
      have h5 : ‖tT n k (d - u z)‖ ≤ n * (((1 + 4 * π * ‖d‖) * (1 + 4 * π)) ^ n * (1 + ‖u z‖) ^ n) :=
        (norm_tT_le n k (d - u z)).trans (by gcongr; exact h4.trans h3)
      rw [norm_mul]
      calc ‖p z‖ * ‖tT n k (d - u z)‖ ≤ ‖p z‖ * (n * (((1 + 4 * π * ‖d‖) * (1 + 4 * π)) ^ n *
            (1 + ‖u z‖) ^ n)) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
        _ = _ := by ring
    have hc : ContinuousOn (fun k => (chiT χ k : ℂ)) Box := by
      have := hχ.1.continuous
      refine Continuous.continuousOn ?_
      simp only [chiT, esq]; fun_prop
    exact (hc.mul (hc1.sub ((continuous_symb hp).continuousOn.mul (continuous_tT n d).continuousOn))).mono
      sdiff_subset
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_chiT_le hχ k)).trans ?_
    have e : (∑' z, p z * tT n k (d - u z)) - symb p u k * tT n k d =
        ∑' z, p z * (tT n k (d - u z) - Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ))) * tT n k d) := by
      rw [symb, ← Summable.tsum_mul_right, ← Summable.tsum_sub (summable_tT hp n k d)
        ((summable_symb hp k).mul_right _)]
      · exact tsum_congr fun z => by ring
      · exact summable_symb hp k
    rw [e]
    have hs2 : Summable fun z => ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * (‖d - u z‖ ^ n + ‖d‖ ^ n)) := by
      refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (hsM.mul_left (‖k‖ ^ n))
      have : ‖d - u z‖ ^ n ≤ (‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n := by
        rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
        have := norm_sub_le d (u z); nlinarith [norm_nonneg d, norm_nonneg (u z)]
      have hk0 : 0 ≤ ‖k‖ ^ n := by positivity
      calc ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * (‖d - u z‖ ^ n + ‖d‖ ^ n))
          ≤ ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * ((‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n + ‖d‖ ^ n)) := by gcongr
        _ = _ := by ring
    have hle : ∀ z, ‖p z * (tT n k (d - u z) - Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ))) *
        tT n k d)‖ ≤ ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * (‖d - u z‖ ^ n + ‖d‖ ^ n)) := fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_tT_shift_le n k d (u z)) (norm_nonneg _)
    have hs1 := Summable.of_nonneg_of_le (fun z => norm_nonneg _) hle hs2
    refine (norm_tsum_le_tsum_norm hs1).trans ?_
    refine (Summable.tsum_le_tsum hle hs1 hs2).trans ?_
    rw [show M * ‖k‖ ^ n = ‖k‖ ^ n * M by ring, ← hsM.tsum_mul_left]
    refine Summable.tsum_le_tsum (fun z => ?_) hs2 (hsM.mul_left _)
    have : ‖d - u z‖ ^ n ≤ (‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ n
      have := norm_sub_le d (u z); nlinarith [norm_nonneg d, norm_nonneg (u z)]
    have hk0 : 0 ≤ ‖k‖ ^ n := by positivity
    calc ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * (‖d - u z‖ ^ n + ‖d‖ ^ n))
        ≤ ‖p z‖ * ((n + 2) * 4 ^ n * ‖k‖ ^ n * ((‖d‖ + 1) ^ n * (1 + ‖u z‖) ^ n + ‖d‖ ^ n)) := by gcongr
      _ = _ := by ring

lemma isPolyD_defE (χ : ℝ → ℝ) (n : ℕ) (σ : (Dir → ℝ) → ℂ) {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ}
    (hp : Mom p u) (k : Dir → ℝ) : IsPolyD n fun d => defE χ n σ p u k d := by
  unfold defE
  refine IsPolyD.const_mul (IsPolyD.const_mul (IsPolyD.sub ?_ ((isPolyD_texp k n).const_mul _)) _) _
  exact isPolyD_tsum (fun z => ((isPolyD_texp k n).comp_sub (u z)).const_mul (p z))
    fun d => summable_tT hp n k d

lemma integrableOn_norm_pow {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ) {n : ℕ} (han : 0 < a + n + 4) :
    IntegrableOn (fun k => ‖σ k‖ * ‖k‖ ^ n) Box := by
  have h := integrableOn_sym_mul hσ (g := fun k => ((‖k‖ ^ n : ℝ) : ℂ))
    (by fun_prop) (M := 1) zero_le_one (fun k _ => by simp) han
  refine h.norm.congr (ae_of_all _ fun k => ?_)
  simp

/-- **(E2)**: the convolution of the lattice extension with a kernel with all moments. -/
theorem conv_ext {χ : ℝ → ℝ} (hχ : IsCutoff χ) {a : ℤ} {σ : (Dir → ℝ) → ℂ} (hσ : SymBd a σ)
    {n : ℕ} (han : 0 < a + n + 4) {p : Pt ℤ → ℂ} {u : Pt ℤ → Dir → ℝ} (hp : Mom p u) :
    (∀ d, Summable fun z => p z * ext χ n σ (d - u z)) ∧
    IsPolyD n fun d => ext χ n (fun k => symb p u k * σ k) d - ∑' z, p z * ext χ n σ (d - u z) := by
  have hsb : SymBd a fun k => symb p u k * σ k := hσ.mul_continuous_bdd (continuous_symb hp) (norm_symb_le hp)
  set J := ∫ k in Box, ‖σ k‖ * ‖k‖ ^ n
  have key : ∀ d, HasSum (fun z => p z * ext χ n σ (d - u z))
      (ext χ n (fun k => symb p u k * σ k) d - ∫ k in Box, defE χ n σ p u k d) := by
    intro d
    set F : Pt ℤ → (Dir → ℝ) → ℂ := fun z k => p z * (σ k * bk χ n k (d - u z))
    have hFi : ∀ z, Integrable (F z) (volume.restrict Box) := fun z =>
      (integrableOn_ext hχ hσ han (d - u z)).const_mul _
    have hFn : ∀ z, ∫ k in Box, ‖F z k‖ ≤ ‖p z‖ * (Lib.Taylor.cB n * ((1 + ‖d‖) * (1 + ‖u z‖)) ^ n) * J := by
      intro z
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun k => norm_nonneg _)
        ((integrableOn_norm_pow hσ han).const_mul _) (ae_of_all _ fun k => ?_)
      simp only [F, norm_mul]
      have h1 := norm_bk_le hχ n k (d - u z)
      have h2 : max 1 ‖d - u z‖ ≤ (1 + ‖d‖) * (1 + ‖u z‖) := by
        refine max_le (by nlinarith [norm_nonneg d, norm_nonneg (u z)]) ?_
        have := norm_sub_le d (u z); nlinarith [norm_nonneg d, norm_nonneg (u z)]
      have h3 : ‖bk χ n k (d - u z)‖ ≤ Lib.Taylor.cB n * ((1 + ‖d‖) * (1 + ‖u z‖)) ^ n * ‖k‖ ^ n := by
        refine h1.trans ?_
        rw [mul_pow, mul_assoc, mul_comm (‖k‖ ^ n)]
        have := Lib.Taylor.one_le_cB n
        gcongr
      calc ‖p z‖ * (‖σ k‖ * ‖bk χ n k (d - u z)‖)
          ≤ ‖p z‖ * (‖σ k‖ * (Lib.Taylor.cB n * ((1 + ‖d‖) * (1 + ‖u z‖)) ^ n * ‖k‖ ^ n)) := by gcongr
        _ = _ := by ring
    have hJ : 0 ≤ J := setIntegral_nonneg measurableSet_Box fun k _ => by positivity
    have hsum : Summable fun z => ∫ k in Box, ‖F z k‖ := by
      refine Summable.of_nonneg_of_le (fun z => integral_nonneg fun k => norm_nonneg _) hFn ?_
      have := (hp n).mul_left (Lib.Taylor.cB n * (1 + ‖d‖) ^ n * J)
      refine this.congr fun z => ?_
      rw [mul_pow]; ring
    have hS := hasSum_integral_of_summable_integral_norm hFi hsum
    have e1 : (fun z => ∫ k in Box, F z k) = fun z => p z * ext χ n σ (d - u z) := by
      funext z; simp only [F, ext]; rw [integral_const_mul]
    rw [e1] at hS
    suffices hv : (∫ k in Box, ∑' z, F z k) =
        ext χ n (fun k => symb p u k * σ k) d - ∫ k in Box, defE χ n σ p u k d by
      rw [hv] at hS; exact hS
    have e2 : ∀ k, ∑' z, F z k = symb p u k * σ k * bk χ n k d - defE χ n σ p u k d := by
      intro k
      simp only [F, defE, bk_eq]
      have hs1 := summable_tT hp n k d
      have hs2 := summable_symb hp k
      have e3 : ∀ z, p z * (σ k * (Complex.exp (I * (M3.Extension.kdot k (d - u z) : ℂ)) -
          (χ (4 * esq k) : ℂ) * Lib.Taylor.texp n (I * (M3.Extension.kdot k (d - u z) : ℂ)))) =
          σ k * Complex.exp (I * (M3.Extension.kdot k d : ℂ)) *
            (p z * Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ)))) -
          σ k * (χ (4 * esq k) : ℂ) * (p z * tT n k (d - u z)) := fun z => by
        have hx : Complex.exp (I * (M3.Extension.kdot k (d - u z) : ℂ)) =
            Complex.exp (I * (M3.Extension.kdot k d : ℂ)) *
              Complex.exp (-(I * (M3.Extension.kdot k (u z) : ℂ))) := by
          rw [← Complex.exp_add, kdot_sub]; congr 1; push_cast; ring
        rw [hx]; unfold tT; ring
      rw [tsum_congr e3, Summable.tsum_sub (hs2.mul_left _) (hs1.mul_left _), hs2.tsum_mul_left,
        hs1.tsum_mul_left]
      simp only [symb, chiT, tT]
      ring
    rw [integral_congr_ae (ae_of_all _ e2)]
    rw [integral_sub ((integrableOn_ext hχ hsb han d).congr_fun (fun k _ => by ring) measurableSet_Box)
      (integrableOn_defE hχ hσ han hp d)]
    unfold ext
    congr 1
  refine ⟨fun d => (key d).summable, ?_⟩
  have e : ∀ d, ext χ n (fun k => symb p u k * σ k) d - ∑' z, p z * ext χ n σ (d - u z) =
      ∫ k in Box, defE χ n σ p u k d := fun d => by rw [(key d).tsum_eq]; ring
  simp_rw [e]
  exact isPolyD_integral (isPolyD_defE χ n σ hp) (integrableOn_defE hχ hσ han hp)

end YMFlow.M3.Proofs.Kernels
