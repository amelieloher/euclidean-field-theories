module

public import YMFlow.M2.Proofs.Start.Line
public import YMFlow.M2.Proofs.Start.Fam
public import YMFlow.Lib.Taylor.Taylor01
public import YMFlow.Lib.Gaussian.Gaussian02

/-!
# l.start: the norm (e.norm) of a family from its third derivatives and its derivatives at `A = 0`

A family of terms `r_i`, each a function of the links of a finite set `Y_i` with six continuous derivatives
along the slices, whose third derivatives are at most `B_i R³` in directions of size `R`, whose first
derivatives vanish at `A = 0` and whose summed second derivatives at `A = 0` have weighted row sums at most
`Z`: then (Step 5 of the proof of l.start) for `|A| ≤ ρ`, `ρ ≥ (log β)^D`, `ρ ≥ 1`,
* the third derivatives: `Σ_{i ∋ e₁} B_i (1 + diam Y_i)^D |Y_i|²` (`case3_le`);
* the second derivatives: `Z` plus `ρ³ Σ_{i ∋ e₁} B_i (1 + diam Y_i)^D |Y_i|²` (Taylor along `sA`, `case2_le`);
* the first derivatives: `dim · ρ Z` plus the same (second order Taylor and the exchange of the sums over
  the terms and the links, `case1_le`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow Set
open scoped ENNReal NNReal

variable {N : ℕ}

theorem coordDerivMax_le {j : ℕ} {d : (Fin j → Lie N) → ℝ} {B : ℝ≥0∞}
    (h : ∀ as : Fin j → LieIdx N, ‖d (fun i => lieBasis N (as i))‖ₑ ≤ B) : coordDerivMax d ≤ B :=
  iSup_le fun as => h as

theorem tupleDiam_one (e : Link ℤ) (es : Fin 0 → Link ℤ) :
    tupleDiam (Fin.cons e es : Fin 1 → Link ℤ) = 0 := by
  unfold tupleDiam
  refine le_antisymm (Finset.sup_le fun st _ => ?_) (Nat.zero_le _)
  have h1 : st.1 = 0 := Fin.ext (Nat.lt_one_iff.1 st.1.2)
  have h2 : st.2 = 0 := Fin.ext (Nat.lt_one_iff.1 st.2.2)
  simp [h1, h2, ldist, pdist, CoordAbs.cabs]

theorem ofReal_one_add_rpow_ge_one {x D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D) :
    1 ≤ ENNReal.ofReal ((1 + x) ^ D) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by linarith) hD)

variable {ι : Type} {r : ι → Field ℤ (Lie N) → ℝ} {Y : ι → Finset (Link ℤ)}

/-- The third derivative of a term in basis directions: `B_i`, and `0` off `Y_i`. -/
theorem enorm_dirDeriv3_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ))) {B3 : ι → ℝ}
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    (i : ι) (A : Field ℤ (Lie N)) (es : Fin 3 → Link ℤ) (as : Fin 3 → LieIdx N) :
    ‖dirDeriv (r i) A es (fun k => lieBasis N (as k))‖ₑ ≤
      if ∀ k, es k ∈ Y i then ENNReal.ofReal (B3 i) else 0 := by
  split_ifs with h
  · rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal ((hB3 i A es _ 1 zero_le_one
      (fun k => (YMFlow.Lib.SUChart.norm_lieBasis _).le)).trans (by simp))
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [dirDeriv_eq_zero_of_dep (hdep i) A es _ k hk]
    simp

/-- **The third derivatives** (`j = 2` in `normDOf`). -/
theorem case3_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ))) {B3 : ι → ℝ}
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    {D : ℝ} (hD : 0 ≤ D) (A : Field ℤ (Lie N)) (e₁ : Link ℤ) :
    ∑' es : Fin 2 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 3 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin 3 → Link ℤ) Xs) ≤
      ∑' i, if e₁ ∈ Y i then ENNReal.ofReal (B3 i) *
        ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 2 else 0 := by
  classical
  set b : ι → (Fin 3 → Link ℤ) → ℝ≥0∞ := fun i fs =>
    if ∀ k, fs k ∈ Y i then ENNReal.ofReal (B3 i) else 0
  have h : ∀ es : Fin 2 → Link ℤ, coordDerivMax (fun Xs =>
      ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin 3 → Link ℤ) Xs) ≤
        ∑' i, b i (Fin.cons e₁ es) := fun es =>
    coordDerivMax_le fun as => enorm_tsum_le_tsum_enorm.trans
      (ENNReal.tsum_le_tsum fun i => enorm_dirDeriv3_le hdep hB3 i A _ as)
  refine le_trans (ENNReal.tsum_le_tsum fun es => by gcongr; exact h es)
    (famSum_le (j := 2) Y b (fun i => ENNReal.ofReal (B3 i)) (fun i fs => ?_) (fun i fs hfs => ?_) hD e₁)
  · simp only [b]; split_ifs <;> simp
  · obtain ⟨l, hl⟩ := hfs
    simp only [b]
    exact if_neg fun h => hl (h l)

/-- The first order Taylor remainder of a second derivative. -/
theorem enorm_sub2_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) {B3 : ι → ℝ}
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    {ρ : ℝ} (hρ : 1 ≤ ρ) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ) (i : ι)
    (es : Fin 2 → Link ℤ) (as : Fin 2 → LieIdx N) :
    ‖dirDeriv (r i) A es (fun k => lieBasis N (as k)) -
        dirDeriv (r i) 0 es (fun k => lieBasis N (as k))‖ₑ ≤
      if ∀ k, es k ∈ Y i then ENNReal.ofReal ((Y i).card * B3 i * ρ ^ 3) else 0 := by
  split_ifs with h
  · rw [← ofReal_norm, Real.norm_eq_abs]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_line (hdep i) (hsm i) (by norm_num) A es _ ?_)
    intro s _
    calc |∑ y ∈ Y i, dirDeriv (r i) (s • A) (Fin.cons y es) (Fin.cons (A y) fun k => lieBasis N (as k))|
        ≤ ∑ y ∈ Y i, |dirDeriv (r i) (s • A) (Fin.cons y es)
            (Fin.cons (A y) fun k => lieBasis N (as k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ Y i, B3 i * ρ ^ 3 := Finset.sum_le_sum fun y _ =>
          hB3 i _ _ _ ρ (by linarith) fun k => by
            refine Fin.cases ?_ (fun k => ?_) k
            · simpa using hA y
            · simpa [YMFlow.Lib.SUChart.norm_lieBasis] using hρ
      _ = (Y i).card * B3 i * ρ ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · obtain ⟨k, hk⟩ := not_forall.1 h
    rw [dirDeriv_eq_zero_of_dep (hdep i) A es _ k hk, dirDeriv_eq_zero_of_dep (hdep i) 0 es _ k hk]
    simp

/-- **The second derivatives** (`j = 1` in `normDOf`). -/
theorem case2_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) {B3 : ι → ℝ}
    (hB3 : ∀ i A (es : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) (R : ℝ), 0 ≤ R → (∀ k, ‖Xs k‖ ≤ R) →
      |dirDeriv (r i) A es Xs| ≤ B3 i * R ^ 3)
    (hsumm : ∀ A (es : Fin 2 → Link ℤ) Xs, Summable fun i => dirDeriv (r i) A es Xs)
    {D : ℝ} (hD : 0 ≤ D) {ρ : ℝ} (hρ : 1 ≤ ρ) {A : Field ℤ (Lie N)} (hA : ∀ e, ‖A e‖ ≤ ρ)
    (e₁ : Link ℤ) :
    ∑' es : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin 2 → Link ℤ) Xs) ≤
      (∑' es : Fin 1 → Link ℤ,
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ es : Fin 2 → Link ℤ) Xs)) +
      ∑' i, if e₁ ∈ Y i then ENNReal.ofReal ((Y i).card * B3 i * ρ ^ 3) *
        ENNReal.ofReal ((1 + (sdiam (Y i) : ℝ)) ^ D) * ((Y i).card : ℝ≥0∞) ^ 1 else 0 := by
  classical
  set b : ι → (Fin 2 → Link ℤ) → ℝ≥0∞ := fun i fs =>
    if ∀ k, fs k ∈ Y i then ENNReal.ofReal ((Y i).card * B3 i * ρ ^ 3) else 0
  have h : ∀ es : Fin 1 → Link ℤ, coordDerivMax (fun Xs =>
      ∑' i, dirDeriv (r i) A (Fin.cons e₁ es : Fin 2 → Link ℤ) Xs) ≤
        coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ es : Fin 2 → Link ℤ) Xs) +
          ∑' i, b i (Fin.cons e₁ es) := by
    intro es
    refine coordDerivMax_le fun as => ?_
    set fs : Fin 2 → Link ℤ := Fin.cons e₁ es
    set Xs : Fin 2 → Lie N := fun k => lieBasis N (as k)
    have hf := hsumm A fs Xs
    have hf0 := hsumm 0 fs Xs
    have e1 : ∑' i, dirDeriv (r i) A fs Xs =
        ∑' i, dirDeriv (r i) 0 fs Xs + ∑' i, (dirDeriv (r i) A fs Xs - dirDeriv (r i) 0 fs Xs) := by
      rw [hf.tsum_sub hf0]; ring
    rw [e1]
    refine (enorm_add_le _ _).trans (add_le_add (YMFlow.Lib.Gaussian.le_coordDerivMax _ as) ?_)
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i =>
      enorm_sub2_le hdep hsm hB3 hρ hA i fs as)
  calc _ ≤ ∑' es : Fin 1 → Link ℤ,
        (ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons e₁ es : Fin 2 → Link ℤ) Xs) +
        ENNReal.ofReal ((1 + (tupleDiam (Fin.cons e₁ es : Fin 2 → Link ℤ) : ℝ)) ^ D) *
          ∑' i, b i (Fin.cons e₁ es)) :=
        ENNReal.tsum_le_tsum fun es => by rw [← mul_add]; gcongr; exact h es
    _ = _ := ENNReal.tsum_add
    _ ≤ _ := add_le_add le_rfl (famSum_le (j := 1) Y b
          (fun i => ENNReal.ofReal ((Y i).card * B3 i * ρ ^ 3))
          (fun i fs => by simp only [b]; split_ifs <;> simp)
          (fun i fs hfs => by
            obtain ⟨l, hl⟩ := hfs
            simp only [b]
            exact if_neg fun h => hl (h l)) hD e₁)

/-- The second derivatives at `0`, summed over the terms, with the two links exchanged. -/
theorem zc_swap_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) (a b : Link ℤ) (es : Fin 0 → Link ℤ) :
    coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons a (Fin.cons b es)) Xs) ≤
      coordDerivMax (fun Xs => ∑' i, dirDeriv (r i) 0 (Fin.cons b (Fin.cons a es)) Xs) := by
  refine coordDerivMax_le fun as => ?_
  set as' : Fin 2 → LieIdx N := Fin.cons (as 1) (Fin.cons (as 0) Fin.elim0)
  have hX : (fun k => lieBasis N (as k)) = Fin.cons (lieBasis N (as 0))
      (Fin.cons (lieBasis N (as 1)) (Fin.elim0 : Fin 0 → Lie N)) := by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => k.elim0) k) k <;> rfl
  have hX' : (fun k => lieBasis N (as' k)) = Fin.cons (lieBasis N (as 1))
      (Fin.cons (lieBasis N (as 0)) (Fin.elim0 : Fin 0 → Lie N)) := by
    funext k
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => k.elim0) k) k <;> rfl
  have e1 : ∑' i, dirDeriv (r i) 0 (Fin.cons a (Fin.cons b es)) (fun k => lieBasis N (as k)) =
      ∑' i, dirDeriv (r i) 0 (Fin.cons b (Fin.cons a es)) (fun k => lieBasis N (as' k)) := by
    refine tsum_congr fun i => ?_
    rw [hX, hX', dirDeriv_swap (hdep i) (hsm i) (by norm_num)]
  rw [e1]
  exact YMFlow.Lib.Gaussian.le_coordDerivMax _ as'

/-- The bound of `D²r(0)(y, e₁)[A_y, X]` by the largest derivative at `(e₁, y)`. -/
theorem enorm_g_le (hdep : ∀ i, DependsOn (r i) (Y i : Set (Link ℤ)))
    (hsm : ∀ i, SmoothSlices 6 (r i)) {ρ : ℝ} (hρ : 0 < ρ) {A : Field ℤ (Lie N)}
    (hA : ∀ e, ‖A e‖ ≤ ρ) (i : ι) (e₁ y : Link ℤ) (es : Fin 0 → Link ℤ) (X : Lie N) (hX : ‖X‖ ≤ 1) :
    ‖dirDeriv (r i) 0 (Fin.cons y (Fin.cons e₁ es)) (Fin.cons (A y) (Fin.cons X Fin.elim0))‖ₑ ≤
      ENNReal.ofReal ρ * dirDerivSup (r i) 0 (Fin.cons e₁ (Fin.cons y es)) := by
  have e1 : A y = ∑ _u ∈ (Finset.univ : Finset Unit), ρ • (ρ⁻¹ • A y) := by
    simp [smul_smul, hρ.ne']
  rw [e1, dirDeriv_cons_sum (hdep i) (hsm i) (by norm_num), Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_smul, dirDeriv_swap (hdep i) (hsm i) (by norm_num), ← ofReal_norm,
    Real.norm_eq_abs, abs_mul, abs_of_pos hρ, ENNReal.ofReal_mul hρ.le]
  gcongr
  rw [← Real.norm_eq_abs, ofReal_norm]
  unfold dirDerivSup
  refine le_iSup₂_of_le (Fin.cons X (Fin.cons (ρ⁻¹ • A y) Fin.elim0)) (fun k => ?_)
    (by rw [enorm_eq_nnnorm])
  refine Fin.cases hX (fun k => Fin.cases ?_ (fun k => k.elim0) k) k
  simp only [Fin.cons_succ, Fin.cons_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hρ]
  rw [inv_mul_le_iff₀ hρ, mul_one]
  exact hA y

end YMFlow.M2.Proofs.Start
