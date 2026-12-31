module

public import YMFlow.M3.Proofs.Compositions.Term
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Misc.Misc15
import YMFlow.Lib.Poly.Poly03
import YMFlow.Lib.SUChart.SUChart05
import YMFlow.Lib.Taylor.Taylor06
public import YMFlow.Lib.Taylor.Taylor08

/-!
# l.compositions, helper: the product as a series of terms

For `J` decaying exponentially in transport frames and `F` whose coefficients in transport frames are, at the sites
of the type of `r`, the values of functions `G_k(s',r)` with `DBound (e₀+2k)`, the coefficient of `t^j` of `JF` in
transport frames is `Ψ_j(s,r)(x-z)`, a finite sum of series `Σ_{s'} c(s,s') ℓ_{x-y}(w)^m G_k(s',r)(w-(x-y))`.
`Ψ_j` is smooth with `‖D^qΨ_j(w)‖ ≤ K_q W(w)^{e₀+2j-q} L_R(w)^C`, and `JF` converges absolutely.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

/-! ## Matrices -/

/-- The sum of the absolute values of the entries. -/
def mx {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := ∑ α, ∑ β, |A α β|

theorem mx_nonneg {ι : Type} [Fintype ι] (A : Matrix ι ι ℝ) : 0 ≤ mx A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_mul_apply_le {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ δ γ, |B δ γ| ≤ K) (α γ : ι) : |(A * B) α γ| ≤ mx A * K := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ δ, |A α δ * B δ γ| ≤ ∑ δ, |A α δ| * K := Finset.sum_le_sum fun δ _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB δ γ) (abs_nonneg _)
    _ = (∑ δ, |A α δ|) * K := by rw [Finset.sum_mul]
    _ ≤ mx A * K := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun α => ∑ δ, |A α δ|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ α)) hK

/-! ## Functions with bounded derivatives -/

theorem fsum_bound {ι : Type} (u : Finset ι) {f : ι → (Dir → ℝ) → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (B : ι → ℕ → (Dir → ℝ) → ℝ) (hB : ∀ i q w, ‖iteratedFDeriv ℝ q (f i) w‖ ≤ B i q w) :
    ContDiff ℝ ∞ (fun w => ∑ i ∈ u, f i w) ∧
      ∀ q w, ‖iteratedFDeriv ℝ q (fun w => ∑ i ∈ u, f i w) w‖ ≤ ∑ i ∈ u, B i q w := by
  refine ⟨ContDiff.sum fun i _ => hf i, fun q w => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i _ => (hf i).contDiffAt.of_le (by exact_mod_cast le_top)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hB i q w)

theorem ite_bound (c : Prop) [Decidable c] {f : (Dir → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (B : ℕ → (Dir → ℝ) → ℝ)
    (hB : ∀ q w, ‖iteratedFDeriv ℝ q f w‖ ≤ B q w) :
    ContDiff ℝ ∞ (fun w => if c then f w else 0) ∧
      ∀ q w, ‖iteratedFDeriv ℝ q (fun w => if c then f w else 0) w‖ ≤ B q w := by
  by_cases h : c
  · simp only [h, if_true]; exact ⟨hf, hB⟩
  · simp only [h, if_false]
    refine ⟨contDiff_const, fun q w => ?_⟩
    rw [Lib.Resolvent.iteratedFDeriv_eventually_zero (f := fun _ => (0 : ℝ)) Filter.EventuallyEq.rfl q, norm_zero]
    exact (norm_nonneg _).trans (hB q w)

variable {N : ℕ}

/-! ## The original coefficients from those in transport frames -/

theorem coef_eq (X : Lie N) {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (n : Fin 3)
    (s : S) (s' : S') : K n s s' = ∑ i ∈ Finset.range (n + 1),
      (Lib.Misc.kU (dS.pos s) (dS'.pos s') ^ i • Lib.Misc.Am X i) * Lib.Taylor.fc X dS dS' K (n - i) s s' := by
  have hn : (n : ℕ) ≤ 2 := by omega
  rw [← Lib.Taylor.tcM_eval_Scaling K s s' n]
  simp only [Lib.SUChart.eval_eq_frame X dS dS' K]
  rw [Lib.Taylor.tcM_mul_Scaling (Lib.Taylor.smM_Upsilon X _ _) (Lib.Taylor.smM_frame X dS dS' K s s') hn]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Lib.SUChart.Upsilon_eq, Lib.Misc.tcM_ex_mul, Lib.Taylor.fc]

/-- `Σ_{i ≤ 2} mx(A_i)`. -/
def AA (X : Lie N) : ℝ := ∑ i ∈ Finset.range 3, mx (Lib.Misc.Am X i)

theorem AA_nonneg (X : Lie N) : 0 ≤ AA X := Finset.sum_nonneg fun _ _ => mx_nonneg _

theorem coef_bound (X : Lie N) {S S' : Type} (dS : SiteData S) (dS' : SiteData S') (K : TKer N S S') (n : Fin 3)
    (s : S) (s' : S') {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ (k : ℕ), k ≤ 2 → ∀ α β, |Lib.Taylor.fc X dS dS' K k s s' α β| ≤ B)
    (α β : LieIdx N) : |K n s s' α β| ≤ (1 + |Lib.Misc.kU (dS.pos s) (dS'.pos s')|) ^ 2 * AA X * B := by
  rw [coef_eq X dS dS' K n s s', Matrix.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set κ := Lib.Misc.kU (dS.pos s) (dS'.pos s')
  have hk : ∀ i ∈ Finset.range 3, |κ| ^ i ≤ (1 + |κ|) ^ 2 := fun i hi => by
    have hi' : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc |κ| ^ i ≤ (1 + |κ|) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
      _ ≤ (1 + |κ|) ^ 2 := pow_le_pow_right₀ (by linarith [abs_nonneg κ]) hi'
  have hsub : Finset.range (n + 1) ⊆ Finset.range 3 := Finset.range_subset_range.mpr (by omega)
  calc ∑ i ∈ Finset.range (n + 1), |((κ ^ i • Lib.Misc.Am X i) * Lib.Taylor.fc X dS dS' K (n - i) s s') α β|
      ≤ ∑ i ∈ Finset.range (n + 1), (1 + |κ|) ^ 2 * mx (Lib.Misc.Am X i) * B := Finset.sum_le_sum fun i hi => by
        rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow]
        have h1 := abs_mul_apply_le (Lib.Misc.Am X i) (Lib.Taylor.fc X dS dS' K (n - i) s s') hB0 (hB _ (by omega)) α β
        calc |κ| ^ i * |(Lib.Misc.Am X i * Lib.Taylor.fc X dS dS' K (n - i) s s') α β| ≤ (1 + |κ|) ^ 2 * (mx (Lib.Misc.Am X i) * B) :=
              mul_le_mul (hk i (hsub hi)) h1 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ ≤ ∑ i ∈ Finset.range 3, (1 + |κ|) ^ 2 * mx (Lib.Misc.Am X i) * B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by have := mx_nonneg (Lib.Misc.Am X i); positivity
    _ = _ := by simp only [AA, Finset.mul_sum, Finset.sum_mul]

theorem abs_kU_le (x y : Dir → ℝ) : |Lib.Misc.kU x y| ≤ 2 * Lib.Series.Wt x * Lib.Series.Wt (x - y) ^ 2 := by
  simp only [Lib.Misc.kU]
  have h0 := Lib.Taylor.abs_coord_le_Compositions x 0
  have h1 := Lib.Taylor.abs_coord_le_Compositions (x - y) 0
  have h2 := Lib.Taylor.abs_coord_le_Compositions (x - y) 1
  simp only [Pi.sub_apply] at h1 h2
  have hW := norm_le_Wt (x - y)
  have hx := norm_le_Wt x
  have hW1 := Lib.Series.one_le_Wt (x - y)
  have hx1 := Lib.Series.one_le_Wt x
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have e1 : |x 0 + y 0| ≤ 4 * Lib.Series.Wt x * Lib.Series.Wt (x - y) := by
    have : x 0 + y 0 = 2 * x 0 - (x 0 - y 0) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    nlinarith [norm_nonneg x, norm_nonneg (x - y)]
  have e2 : |y 1 - x 1| ≤ Lib.Series.Wt (x - y) := by rw [abs_sub_comm]; linarith
  calc 1 / 2 * |x 0 + y 0| * |y 1 - x 1| ≤ 1 / 2 * (4 * Lib.Series.Wt x * Lib.Series.Wt (x - y)) * Lib.Series.Wt (x - y) := by
        gcongr
    _ = _ := by ring

/-! ## The terms of the product -/

section Terms

variable (X : Lie N) (b : ℕ) (κ κ₀ κ' : JSpace) (J : TKer N κ.Ty κ₀.Ty)
  (G : Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)

/-- The coefficient `(A_m Ĵ_i(s,s'))_{αγ}`. -/
def cfJ (m i : Fin 3) (s : κ.Ty) (s' : κ₀.Ty) (α γ : LieIdx N) : ℝ :=
  (Lib.Misc.Am X m * Lib.Taylor.fc X (κ.sites b) (κ₀.sites b) J i s s') α γ

/-- The series of the terms `(m,i,k)`, colour `γ` in the middle. -/
def trm (m i k : Fin 3) (γ : LieIdx N) (s : κ.Ty) (r : κ'.Ty) (α β : LieIdx N) (w : Dir → ℝ) : ℝ :=
  ∑' s' : κ₀.Ty, termFn (cfJ X b κ κ₀ J m i s s' α γ) ((κ.sites b).pos s - (κ₀.sites b).pos s') m
    (G k s' r γ β) w

/-- **`Ψ_j`.** -/
def Psi (j : Fin 3) (s : κ.Ty) (r : κ'.Ty) (α β : LieIdx N) (w : Dir → ℝ) : ℝ :=
  ∑ m : Fin 3, ∑ i : Fin 3, ∑ k : Fin 3, if (m : ℕ) + i + k = j then ∑ γ, trm X b κ κ₀ κ' J G m i k γ s r α β w
    else 0

end Terms

/-- The weighted counts. -/
def KcW (κ₀ : JSpace) {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) (M : ℝ) : ℝ :=
  Classical.choose (Lib.Series.count_weight κ₀ hb hc M)

theorem KcW_spec (κ₀ : JSpace) {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) (M : ℝ) (x : Dir → ℝ) :
    Summable (fun s => Lib.Series.Wt (x - (κ₀.sites b).pos s) ^ M * Real.exp (-(c * ‖x - (κ₀.sites b).pos s‖))) ∧
      ∑' s, Lib.Series.Wt (x - (κ₀.sites b).pos s) ^ M * Real.exp (-(c * ‖x - (κ₀.sites b).pos s‖)) ≤ KcW κ₀ hb hc M :=
  Classical.choose_spec (Lib.Series.count_weight κ₀ hb hc M) x

/-- The decay of `J` in transport frames, with the sup norm. -/
def JDecay (X : Lie N) (b : ℕ) (κ κ₀ : JSpace) (J : TKer N κ.Ty κ₀.Ty) (CJ cJ : ℝ) : Prop :=
  ∀ (k : ℕ), k ≤ 2 → ∀ s s' α β, |Lib.Taylor.fc X (κ.sites b) (κ₀.sites b) J k s s' α β| ≤
    CJ * Real.exp (-(cJ * ‖(κ.sites b).pos s - (κ₀.sites b).pos s'‖))

theorem jDecay_of {X : Lie N} {b : ℕ} {κ κ₀ : JSpace} {J : TKer N κ.Ty κ₀.Ty}
    (h : J.ExpDecay X (κ.sites b) (κ₀.sites b)) : ∃ CJ cJ, 0 ≤ CJ ∧ 0 < cJ ∧ JDecay X b κ κ₀ J CJ cJ := by
  obtain ⟨C, c, hc, hC⟩ := h
  refine ⟨max C 0, c, le_max_right _ _, hc, fun k hk s s' α β => ?_⟩
  have := hC ⟨k, by omega⟩ s s' α β
  refine this.trans ?_
  calc C * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ₀.sites b).pos s')))
      ≤ max C 0 * Real.exp (-(c * enorm4 ((κ.sites b).pos s - (κ₀.sites b).pos s'))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left (Lib.Poly.norm_le_enorm4 _) hc.le))) (le_max_right _ _)

theorem abs_cJ_le {X : Lie N} {b : ℕ} {κ κ₀ : JSpace} {J : TKer N κ.Ty κ₀.Ty} {CJ cJ : ℝ} (hCJ : 0 ≤ CJ)
    (hJ : JDecay X b κ κ₀ J CJ cJ) (m i : Fin 3) (s : κ.Ty) (s' : κ₀.Ty) (α γ : LieIdx N) :
    |cfJ X b κ κ₀ J m i s s' α γ| ≤
      mx (Lib.Misc.Am X m) * CJ * Real.exp (-(cJ * ‖(κ.sites b).pos s - (κ₀.sites b).pos s'‖)) := by
  rw [mul_assoc]
  exact abs_mul_apply_le _ _ (by positivity) (fun δ γ => hJ i (by omega) s s' δ γ) α γ

/-- **The series of one term.** -/
theorem trm_spec (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (J : TKer N κ.Ty κ₀.Ty)
    (G : Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) {R C e0 CJ cJ : ℝ} {Kp : Fin 3 → ℕ → ℝ}
    (hR : 2 ≤ R) (hC : 0 ≤ C) (hG : ∀ (k : Fin 3) s' r γ β, Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (G k s' r γ β))
    (hKp : ∀ k p, 0 ≤ Kp k p) (hCJ : 0 ≤ CJ) (hcJ : 0 < cJ) (hJ : JDecay X b κ κ₀ J CJ cJ)
    (m i k : Fin 3) (γ : LieIdx N) (s : κ.Ty) (r : κ'.Ty) (α β : LieIdx N) :
    ContDiff ℝ ∞ (trm X b κ κ₀ κ' J G m i k γ s r α β) ∧
    (∀ q w, Summable fun s' => ‖iteratedFDeriv ℝ q (termFn (cfJ X b κ κ₀ J m i s s' α γ)
      ((κ.sites b).pos s - (κ₀.sites b).pos s') m (G k s' r γ β)) w‖) ∧
    (∀ q w, iteratedFDeriv ℝ q (trm X b κ κ₀ κ' J G m i k γ s r α β) w =
      ∑' s', iteratedFDeriv ℝ q (termFn (cfJ X b κ κ₀ J m i s s' α γ)
        ((κ.sites b).pos s - (κ₀.sites b).pos s') m (G k s' r γ β)) w) ∧
    ∀ q w, ‖iteratedFDeriv ℝ q (trm X b κ κ₀ κ' J G m i k γ s r α β) w‖ ≤
      mx (Lib.Misc.Am X m) * CJ * tA (Kp k) q * KcW κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C) *
        Lib.Series.Wt w ^ (m + (e0 + 2 * (k : ℕ)) - q) * Lib.Series.LRw R w ^ C := by
  have hm : (m : ℕ) ≤ 2 := by omega
  exact tsum_termFn hR hC hm _ _ _ (fun s' => hG k s' r γ β) (hKp k)
    (mul_nonneg (mx_nonneg _) hCJ) (fun s' => abs_cJ_le hCJ hJ m i s s' α γ) _
    (fun M => KcW_spec κ₀ hb hcJ M ((κ.sites b).pos s))

/-- The constants of `Ψ`. -/
def PK (X : Lie N) (κ₀ : JSpace) {b : ℕ} (hb : 1 ≤ b) {cJ : ℝ} (hcJ : 0 < cJ) (CJ e0 C : ℝ) (Kp : Fin 3 → ℕ → ℝ)
    (q : ℕ) : ℝ :=
  ∑ m : Fin 3, ∑ _i : Fin 3, ∑ k : Fin 3, ∑ _γ : LieIdx N, mx (Lib.Misc.Am X m) * CJ * tA (Kp k) q *
    KcW κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)

theorem KcW_nonneg (κ₀ : JSpace) {b : ℕ} (hb : 1 ≤ b) {c : ℝ} (hc : 0 < c) (M : ℝ) : 0 ≤ KcW κ₀ hb hc M := by
  have h := KcW_spec κ₀ hb hc M 0
  exact (tsum_nonneg fun s => mul_nonneg (Lib.Series.Wt_rpow_pos _ _).le (Real.exp_nonneg _)).trans h.2

/-- **`Ψ_j` is smooth, with the bounds of the class.** -/
theorem psi_spec (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (J : TKer N κ.Ty κ₀.Ty)
    (G : Fin 3 → κ₀.Ty → κ'.Ty → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ) {R C e0 CJ cJ : ℝ} {Kp : Fin 3 → ℕ → ℝ}
    (hR : 2 ≤ R) (hC : 0 ≤ C) (hG : ∀ (k : Fin 3) s' r γ β, Lib.Resolvent.DBound (e0 + 2 * (k : ℕ)) C R (Kp k) (G k s' r γ β))
    (hKp : ∀ k p, 0 ≤ Kp k p) (hCJ : 0 ≤ CJ) (hcJ : 0 < cJ) (hJ : JDecay X b κ κ₀ J CJ cJ)
    (j : Fin 3) (s : κ.Ty) (r : κ'.Ty) (α β : LieIdx N) :
    ContDiff ℝ ∞ (Psi X b κ κ₀ κ' J G j s r α β) ∧ ∀ q w,
      ‖iteratedFDeriv ℝ q (Psi X b κ κ₀ κ' J G j s r α β) w‖ ≤
        PK X κ₀ hb hcJ CJ e0 C Kp q * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - q) * Lib.Series.LRw R w ^ C := by
  have hT := fun m i k γ => trm_spec X hb κ κ₀ κ' J G hR hC hG hKp hCJ hcJ hJ m i k γ s r α β
  set B : Fin 3 → Fin 3 → Fin 3 → ℕ → (Dir → ℝ) → ℝ := fun m _ k q w => mx (Lib.Misc.Am X m) * CJ * tA (Kp k) q *
    KcW κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C) * Lib.Series.Wt w ^ (e0 + 2 * (j : ℕ) - q) * Lib.Series.LRw R w ^ C
  have hB : ∀ (m i k : Fin 3) q w, (m : ℕ) + i + k = j → ‖iteratedFDeriv ℝ q
      (fun w => ∑ γ, trm X b κ κ₀ κ' J G m i k γ s r α β w) w‖ ≤ ∑ _γ : LieIdx N, B m i k q w := by
    intro m i k q w hj
    refine ((fsum_bound Finset.univ (fun γ => (hT m i k γ).1) _ fun γ => (hT m i k γ).2.2.2).2 q w).trans ?_
    refine Finset.sum_le_sum fun γ _ => ?_
    simp only [B]
    have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := hKp k (q - i); positivity
    have := KcW_nonneg κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)
    have := mx_nonneg (Lib.Misc.Am X m)
    have hL := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR w) C
    have hexp : ((m : ℕ) : ℝ) + (e0 + 2 * ((k : ℕ) : ℝ)) - q ≤ e0 + 2 * ((j : ℕ) : ℝ) - q := by
      have h' : ((m : ℕ) : ℝ) + (i : ℕ) + (k : ℕ) = (j : ℕ) := by exact_mod_cast hj
      have hi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hm : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Wt_rpow_mono hexp w) (by positivity)) hL.le
  have hS : ∀ (m i k : Fin 3), ContDiff ℝ ∞ (fun w => if (m : ℕ) + i + k = j then
      ∑ γ, trm X b κ κ₀ κ' J G m i k γ s r α β w else 0) ∧ ∀ q w, ‖iteratedFDeriv ℝ q (fun w =>
        if (m : ℕ) + i + k = j then ∑ γ, trm X b κ κ₀ κ' J G m i k γ s r α β w else 0) w‖ ≤
          ∑ _γ : LieIdx N, B m i k q w := by
    intro m i k
    by_cases hj : (m : ℕ) + i + k = j
    · exact ite_bound _ (ContDiff.sum fun γ _ => (hT m i k γ).1) _ fun q w => hB m i k q w hj
    · simp only [hj, if_false]
      refine ⟨contDiff_const, fun q w => ?_⟩
      rw [Lib.Resolvent.iteratedFDeriv_eventually_zero (f := fun _ => (0 : ℝ)) Filter.EventuallyEq.rfl q, norm_zero]
      refine Finset.sum_nonneg fun γ _ => ?_
      simp only [B]
      have htA : 0 ≤ tA (Kp k) q := Finset.sum_nonneg fun i _ => by have := hKp k (q - i); positivity
      have := KcW_nonneg κ₀ hb hcJ ((2 : ℝ) + |m + (e0 + 2 * (k : ℕ)) - q| + C)
      have := mx_nonneg (Lib.Misc.Am X m)
      have := Real.rpow_pos_of_pos (Lib.Series.LRw_pos hR w) C
      have := Lib.Series.Wt_rpow_pos (e0 + 2 * (j : ℕ) - q) w
      positivity
  have h3 := fun m i => fsum_bound Finset.univ (fun k => (hS m i k).1) _ fun k => (hS m i k).2
  have h2 := fun m => fsum_bound Finset.univ (fun i => (h3 m i).1) _ fun i => (h3 m i).2
  have h1 := fsum_bound Finset.univ (fun m => (h2 m).1) _ fun m => (h2 m).2
  refine ⟨h1.1, fun q w => (h1.2 q w).trans (le_of_eq ?_)⟩
  simp only [B, PK, Finset.sum_mul]

end YMFlow.M3.Proofs.Compositions
