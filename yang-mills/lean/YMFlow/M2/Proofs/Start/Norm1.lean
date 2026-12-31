module

public import YMFlow.M2.Proofs.Start.Norm

/-!
# l.start: the first derivatives in (e.norm)

`Σ_i D r_i(A)(e₁)[X] = Σ_i Σ_{y ∈ Y_i} D² r_i(0)(y, e₁)[A_y, X] + O(ρ³ Σ_{i ∋ e₁} |Y_i|² B_i)` (second order
Taylor along `sA`, the first derivatives at `0` vanish); the double sum is exchanged (absolutely summable by
the finiteness of the sums of the second derivatives at `0`), and for each `y` the sum over `i` is at most
`dim · ρ` times the largest summed second derivative at `(e₁, y)`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Set
open scoped ENNReal NNReal

variable {N : ℕ} {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {Y : ι → Finset (Link ℤ)}

theorem tsum_cons_fin0 (F : (Fin 1 → Link ℤ) → ℝ≥0∞) (es : Fin 0 → Link ℤ) :
    ∑' y : Link ℤ, F (Fin.cons y es) = ∑' fs : Fin 1 → Link ℤ, F fs := by
  have h : ∀ y : Link ℤ, (Fin.cons y es : Fin 1 → Link ℤ) = (Equiv.funUnique (Fin 1) (Link ℤ)).symm y :=
    fun y => by funext k; rw [Fin.fin_one_eq_zero k]; rfl
  simp only [h]
  exact (Equiv.funUnique (Fin 1) (Link ℤ)).symm.tsum_eq F

/-- For a fixed `y`: `|Σ_i D²r_i(0)(y, e₁)[A_y, X]| ≤ dim · ρ · max |Σ_i D²r_i(0)(y, e₁)|`. -/
theorem enorm_tsum_g_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i))
    (hsumm : ∀ A (es : Fin 2 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    {ρ : ℝ} {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ) (e₁ y : Link ℤ) (es : Fin 0 → Link ℤ)
    (as : Fin 1 → LieIdx N) :
    ‖∑' i, dirDeriv (r i) 0 (Fin.cons y (Fin.cons e₁ es))
        (Fin.cons (A y) (fun k => lieBasis N (as k)))‖ₑ ≤
      ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons y (Fin.cons e₁ es)) Xs) := by
  set fs : Fin 2 → Link ℤ := Fin.cons y (Fin.cons e₁ es)
  set Xs : Fin 1 → Lie N := fun k => lieBasis N (as k)
  set c : LieIdx N → ℝ := fun a => inner ℝ (lieBasis N a) (A y)
  have hAy : A y = ∑ a ∈ (Finset.univ : Finset (LieIdx N)), c a • lieBasis N a :=
    ((lieBasis N).sum_repr' (A y)).symm
  have e1 : ∀ i, dirDeriv (r i) 0 fs (Fin.cons (A y) Xs) =
      ∑ a ∈ (Finset.univ : Finset (LieIdx N)), c a * dirDeriv (r i) 0 fs (Fin.cons (lieBasis N a) Xs) :=
    fun i => by rw [hAy, dirDeriv_cons_sum (hdep i) (hsm i) (by norm_num)]
  simp only [e1]
  rw [Summable.tsum_finsetSum fun a _ => (hsumm 0 fs _).mul_left (c a)]
  simp only [tsum_mul_left]
  have hT : ∀ a, ‖∑' i, dirDeriv (r i) 0 fs (Fin.cons (lieBasis N a) Xs)‖ₑ ≤
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 fs Xs) := by
    intro a
    have : (Fin.cons (lieBasis N a) Xs : Fin 2 → Lie N) =
        fun k => lieBasis N ((Fin.cons a as : Fin 2 → LieIdx N) k) := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    rw [this]
    exact YMFlow.Lib.Gaussian.le_coordDerivMax _ _
  have hc : ∀ a, ENNReal.ofReal |c a| ≤ ENNReal.ofReal ρ := fun a =>
    ENNReal.ofReal_le_ofReal ((abs_real_inner_le_norm _ _).trans (by rw [YMFlow.Lib.SUChart.norm_lieBasis, one_mul]; exact hA y))
  calc ‖∑ a, c a * ∑' i, dirDeriv (r i) 0 fs (Fin.cons (lieBasis N a) Xs)‖ₑ
      ≤ ∑ a, ‖c a * ∑' i, dirDeriv (r i) 0 fs (Fin.cons (lieBasis N a) Xs)‖ₑ := enorm_sum_le _ _
    _ = ∑ a, ENNReal.ofReal |c a| * ‖∑' i, dirDeriv (r i) 0 fs (Fin.cons (lieBasis N a) Xs)‖ₑ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← ofReal_norm, ← ofReal_norm, norm_mul, ENNReal.ofReal_mul (norm_nonneg _),
          Real.norm_eq_abs]
    _ ≤ ∑ _a : LieIdx N, ENNReal.ofReal ρ * coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 fs Xs) :=
        Finset.sum_le_sum fun a _ => mul_le_mul' (hc a) (hT a)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        by_cases hρ : 0 ≤ ρ
        · rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, ENNReal.ofReal_natCast]
        · have h0 : ENNReal.ofReal ρ = 0 := ENNReal.ofReal_eq_zero.2 (le_of_not_ge hρ)
          have h1 : ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) = 0 :=
            ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hρ))
          rw [h0, h1]; simp

/-- **The first derivatives** (`j = 0` in `normDOf`). -/
theorem case1_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) {B3 : ι → ℝ}
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    (hsumm : ∀ A (es : Fin 2 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    (hsumm1 : ∀ A (es : Fin 1 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    (hfirst : ∀ i (es : Fin 1 → Link ℤ) Xs, dirDeriv (r i) 0 es Xs = 0)
    (hS2 : ∀ e₁, ∑' i, ∑' fs : Fin 1 → Link ℤ, dirDerivSup (r i) 0 (Fin.cons e₁ fs) ≠ ⊤)
    {D : ℝ} (hD : 0 ≤ D) {ρ : ℝ} (hρ : 1 ≤ ρ) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ)
    (e₁ : Link ℤ) :
    ∑' es : Fin 0 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 1 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin 1 → Link ℤ) Xs) ≤
      ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) *
        (∑' fs : Fin 1 → Link ℤ,
          ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
            coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs)) +
      ∑' i, if e₁ ∈ Y i then ENNReal.ofReal ((Y i).card ^ 2 * B3 i * ρ ^ 3) else 0 := by
  classical
  rw [YMFlow.Lib.Taylor.tsum_fin0, tupleDiam_one]
  simp only [Nat.cast_zero, add_zero, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  set es0 : Fin 0 → Link ℤ := Fin.elim0
  have hρ0 : 0 < ρ := by linarith
  refine coordDerivMax_le fun as => ?_
  set X : Lie N := lieBasis N (as 0)
  set Xs : Fin 1 → Lie N := fun k => lieBasis N (as k)
  have hXs : Xs = Fin.cons X Fin.elim0 := by
    funext k; rw [Fin.fin_one_eq_zero k]; rfl
  set g : ι → Link ℤ → ℝ := fun i y =>
    dirDeriv (r i) 0 (Fin.cons y (Fin.cons e₁ es0)) (Fin.cons (A y) Xs)
  set f : ι → ℝ := fun i => dirDeriv (r i) A (Fin.cons e₁ es0) Xs
  -- the terms `g i y` vanish off `Y_i`
  have hg0 : ∀ i y, y ∉ Y i → g i y = 0 := fun i y hy =>
    dirDeriv_eq_zero_of_dep (hdep i) 0 _ _ 0 (by simpa using hy)
  have hgsum : ∀ i, ∑' y, g i y = ∑ y ∈ Y i, g i y := fun i => tsum_eq_sum fun y hy => hg0 i y hy
  -- absolute summability of `g`
  have hgle : ∀ i y, ‖g i y‖ₑ ≤
      ENNReal.ofReal ρ * dirDerivSup (r i) 0 (Fin.cons e₁ (Fin.cons y es0)) := fun i y => by
    simp only [g, hXs]
    exact enorm_g_le hdep hsm hρ0 hA i e₁ y es0 X (YMFlow.Lib.SUChart.norm_lieBasis _).le
  have hgs : Summable (Function.uncurry g) := by
    refine Summable.of_enorm (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun p : ι × Link ℤ =>
      hgle p.1 p.2))
    have hre : ∀ i, ∑' y, dirDerivSup (r i) 0 (Fin.cons e₁ (Fin.cons y es0)) =
        ∑' fs : Fin 1 → Link ℤ, dirDerivSup (r i) 0 (Fin.cons e₁ fs) := fun i =>
      tsum_cons_fin0 (fun fs => dirDerivSup (r i) 0 (Fin.cons e₁ fs)) es0
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
    simp only [hre]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS2 e₁)
  have hG : Summable fun i => ∑' y, g i y := hgs.prod
  -- the Taylor remainder of each term
  have hδ : ∀ i, ‖f i - ∑' y, g i y‖ₑ ≤
      if e₁ ∈ Y i then ENNReal.ofReal ((Y i).card ^ 2 * B3 i * ρ ^ 3) else 0 := by
    intro i
    rw [hgsum i]
    split_ifs with he
    · rw [← ofReal_norm, Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := abs_sub_sub_le_line (hdep i) (hsm i) (j := 1) (by norm_num) A (Fin.cons e₁ es0) Xs
        (M := (Y i).card ^ 2 * B3 i * ρ ^ 3) (fun s _ => ?_)
      · rwa [hfirst i, sub_zero] at h
      calc _ ≤ ∑ y ∈ Y i, |∑ z ∈ Y i, dirDeriv (r i) (s • A) (Fin.cons z (Fin.cons y (Fin.cons e₁ es0)))
            (Fin.cons (A z) (Fin.cons (A y) Xs))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ Y i, ∑ z ∈ Y i, |dirDeriv (r i) (s • A) (Fin.cons z (Fin.cons y (Fin.cons e₁ es0)))
            (Fin.cons (A z) (Fin.cons (A y) Xs))| :=
            Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Y i, ∑ _z ∈ Y i, B3 i * ρ ^ 3 :=
            Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ =>
              hB3 i _ _ _ ρ hρ0.le fun k => by
                refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k
                · simpa using hA z
                · simpa using hA y
                · simpa [Xs, YMFlow.Lib.SUChart.norm_lieBasis] using hρ
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    · have hf : f i = 0 := dirDeriv_eq_zero_of_dep (hdep i) A _ _ 0 (by simpa using he)
      have hg : ∀ y, g i y = 0 := fun y =>
        dirDeriv_eq_zero_of_dep (hdep i) 0 _ _ 1 (by simpa using he)
      simp [hf, hg]
  have hfs : Summable f := hsumm1 A _ _
  have e1 : ∑' i, f i = ∑' i, ∑' y, g i y + ∑' i, (f i - ∑' y, g i y) := by
    rw [hfs.tsum_sub hG]; ring
  change ‖∑' i, f i‖ₑ ≤ _
  rw [e1]
  refine (enorm_add_le _ _).trans (add_le_add ?_
    (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hδ)))
  rw [← hgs.tsum_comm]
  refine enorm_tsum_le_tsum_enorm.trans ?_
  calc ∑' y, ‖∑' i, g i y‖ₑ
      ≤ ∑' y, ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons y (Fin.cons e₁ es0)) Xs) :=
        ENNReal.tsum_le_tsum fun y => enorm_tsum_g_le hdep hsm hsumm hA e₁ y es0 as
    _ ≤ ∑' y, ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ (Fin.cons y es0)) Xs) :=
        ENNReal.tsum_le_tsum fun y => by gcongr; exact zc_swap_le hdep hsm y e₁ es0
    _ = ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) * ∑' fs : Fin 1 → Link ℤ,
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ fs) Xs) := by
        rw [ENNReal.tsum_mul_left,
          tsum_cons_fin0 (fun fs => coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ fs) Xs))]
    _ ≤ _ := by
        gcongr with fs
        exact le_mul_of_one_le_left bot_le (ofReal_one_add_rpow_ge_one (by positivity) hD)

theorem ofReal_term_le (n : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 2) {b ρ w : ℝ} (hb : 0 ≤ b) (hρ : 1 ≤ ρ)
    (hw : 1 ≤ ENNReal.ofReal w) :
    ENNReal.ofReal ((n : ℝ) ^ k * b * ρ ^ 3) ≤
      ENNReal.ofReal (ρ ^ 3) * (ENNReal.ofReal b * ENNReal.ofReal w * (n : ℝ≥0∞) ^ 2) := by
  have hρ0 : 0 ≤ ρ := by linarith
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc (n : ℝ≥0∞) ^ k * ENNReal.ofReal b * ENNReal.ofReal (ρ ^ 3)
      = ENNReal.ofReal (ρ ^ 3) * (ENNReal.ofReal b * 1 * (n : ℝ≥0∞) ^ k) := by ring
    _ ≤ _ := by
        have hn : (n : ℝ≥0∞) ^ k ≤ (n : ℝ≥0∞) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · subst h; simp [zero_pow (show k ≠ 0 by omega)]
          · exact pow_le_pow_right₀ (by exact_mod_cast h) hk
        gcongr

/-- **The norm (e.norm) of the family** at `β`, from the third derivatives (`B_i`, `SB`), the summed
second derivatives at `0` (`ZB`) and the vanishing first derivatives at `0`, for `ρ ≥ max(1, (log β)^D)`. -/
theorem normDOf_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) {B3 : ι → ℝ} (hB30 : ∀ i, 0 ≤ B3 i)
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    (hsumm : ∀ A (es : Fin 2 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    (hsumm1 : ∀ A (es : Fin 1 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    (hfirst : ∀ i (es : Fin 1 → Link ℤ) Xs, dirDeriv (r i) 0 es Xs = 0)
    (hS2 : ∀ e₁, ∑' i, ∑' fs : Fin 1 → Link ℤ, dirDerivSup (r i) 0 (Fin.cons e₁ fs) ≠ ⊤)
    {β D ρ ZB : ℝ} (hD : 0 ≤ D) (hρ : 1 ≤ ρ) (hρβ : Real.log β ^ D ≤ ρ) (hZB : 0 ≤ ZB)
    (hZ : ∀ e₁, ∑' fs : Fin 1 → Link ℤ,
      ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ fs : Fin 2 → Link ℤ) : ℝ)) ^ D) *
        coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ fs : Fin 2 → Link ℤ) Xs) ≤
          ENNReal.ofReal ZB)
    {SB : ℝ≥0∞} (hSB : ∀ e₁, ∑' i, (if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
      ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0) ≤ SB) :
    normDOf (fun _ A es => coordDerivMax fun Xs => ∑' i, dirDeriv (r i) A es Xs) β D ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) + 1) * ρ * ZB) + ENNReal.ofReal (ρ ^ 3) * SB := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hρ3 : 1 ≤ ENNReal.ofReal (ρ ^ 3) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hw : ∀ i, 1 ≤ ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) := fun i =>
    ofReal_one_add_rpow_ge_one (by positivity) hD
  have hSB' : ∀ e₁ (k : ℕ), 1 ≤ k → k ≤ 2 →
      ∑' i, (if e₁ ∈ Y i then ENNReal.ofReal (((Y i).card : ℝ) ^ k * B3 i * ρ ^ 3) else 0) ≤
        ENNReal.ofReal (ρ ^ 3) * SB := by
    intro e₁ k hk1 hk
    calc _ ≤ ∑' i, ENNReal.ofReal (ρ ^ 3) * (if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
          ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          split_ifs
          · exact ofReal_term_le _ hk1 hk (hB30 i) hρ (hw i)
          · simp
      _ = ENNReal.ofReal (ρ ^ 3) * ∑' i, (if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
          ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hSB e₁
  have hdim : ENNReal.ofReal (Fintype.card (LieIdx N) * ρ) * ENNReal.ofReal ZB ≤
      ENNReal.ofReal ((Fintype.card (LieIdx N) + 1) * ρ * ZB) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)
  have hZ1 : ENNReal.ofReal ZB ≤ ENNReal.ofReal ((Fintype.card (LieIdx N) + 1) * ρ * ZB) :=
    ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hZB (by nlinarith))
  unfold normDOf
  refine iSup₂_le fun j hj => iSup₂_le fun A hA => iSup_le fun e₁ => ?_
  have hA' : ∀ e, ‖A e‖ ≤ ρ := fun e => (hA e).trans hρβ
  have hj3 : j < 3 := Finset.mem_range.1 hj
  interval_cases j
  · refine (case1_le hdep hsm hB3 hsumm hsumm1 hfirst hS2 hD hρ hA' e₁).trans (add_le_add ?_ ?_)
    · exact le_trans (by gcongr; exact hZ e₁) hdim
    · simpa using hSB' e₁ 2 (by norm_num) le_rfl
  · refine (case2_le hdep hsm hB3 hsumm hD hρ hA' e₁).trans (add_le_add ((hZ e₁).trans hZ1) ?_)
    calc _ ≤ ∑' i, ENNReal.ofReal (ρ ^ 3) * (if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
          ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0) := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          split_ifs
          · have := hB30 i
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
            apply le_of_eq; ring
          · simp
      _ = ENNReal.ofReal (ρ ^ 3) * ∑' i, (if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
          ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0) :=
          ENNReal.tsum_mul_left
      _ ≤ _ := by gcongr; exact hSB e₁
  · refine (case3_le hdep hB3 hD A e₁).trans ((hSB e₁).trans ?_)
    exact le_add_left (le_mul_of_one_le_left bot_le hρ3)

end YMFlow.M2.Proofs.Start
