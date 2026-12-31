module

public import YMFlow.M2.Proofs.OnEvent.QuadT
public import YMFlow.M2.Proofs.OnEvent.RemT
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.OneStep.OneStep09
public import YMFlow.Lib.Gaussian.Gaussian06
public import YMFlow.Lib.Misc.Misc04
public import YMFlow.Lib.Taylor.Taylor35
public import YMFlow.Lib.OneStep.XM2
import YMFlow.Lib.Gaussian.Gaussian05

/-!
# OnEvent: the polynomial part on the torus and on `ℤ⁴` (09:322-334)

* `side_big`: the sides of the tori are larger than every power of `log β_m`, for `U_{m+1}` is defined;
* `tform_main`: the polynomial part on the torus is that on `ℤ⁴`, up to any power of `β_m`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.OnEvent

open Finset YMFlow YMFlow.M2 MvPolynomial Filter
open YMFlow.Lib.Poly
open scoped ENNReal

variable {N : ℕ} {ε : ℝ}

/-- The side of the coarse torus against `β_m`. -/
theorem side_exp {K : Construction N ε} (F : Flow K) {m : ℕ} (hm1 : F.Def (m + 1)) :
    Real.exp (-((K.βstar / (kappa N + 1)) + Real.log K.b)) * Real.exp (1 / (2 * (kappa N + 1)) * F.βs m) ≤
      (F.side (m + 1) : ℕ) := by
  have hb : (0 : ℝ) < K.b := by exact_mod_cast K.b_pos
  have hb1 : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_pos
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  have hl : 0 ≤ Real.log K.b := Real.log_nonneg hb1
  have h1 := (hm1.2 m (Nat.lt_succ_self m)).2
  have hn : m + 1 ≤ F.n := hm1.1
  have hn' : ((F.n - (m + 1) : ℕ) : ℝ) = (F.n : ℝ) - m - 1 := by rw [Nat.cast_sub hn]; push_cast; ring
  have hnm : (0 : ℝ) ≤ (F.n : ℝ) - m := by
    have : (m : ℝ) + 1 ≤ F.n := by exact_mod_cast hn
    linarith
  have h2 : 1 / (2 * (kappa N + 1)) * F.βs m - K.βstar / (kappa N + 1) ≤ ((F.n : ℝ) - m) * Real.log K.b := by
    have e : 1 / (2 * (kappa N + 1)) * F.βs m - K.βstar / (kappa N + 1) =
        (F.βs m / 2 - K.βstar) / (kappa N + 1) := by field_simp
    rw [e, div_le_iff₀ (by linarith)]
    unfold hseq at h1
    have := mul_nonneg hnm hl
    nlinarith
  have h3 : ((K.b : ℝ) ^ (F.n - (m + 1))) = Real.exp (((F.n : ℝ) - m - 1) * Real.log K.b) := by
    rw [← hn', mul_comm, ← Real.rpow_natCast, Real.rpow_def_of_pos hb]
  have h4 : ((K.b : ℝ) ^ (F.n - (m + 1))) ≤ (F.side (m + 1) : ℕ) := by
    have : K.b ^ (F.n - (m + 1)) * 1 ≤ K.b ^ (F.n - (m + 1)) * (F.L' : ℕ) := Nat.mul_le_mul_left _ F.L'.pos
    rw [mul_one] at this
    exact_mod_cast this
  refine le_trans ?_ h4
  rw [h3, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The sides are larger than every power of `log β_m`.** -/
theorem side_big (K : Construction N ε) (A : ℝ) {D : ℝ} (hD : 0 ≤ D) : ∃ β₀ : ℝ, 3 ≤ β₀ ∧
    ∀ (F : Flow K) (m : ℕ), F.Def (m + 1) → β₀ ≤ F.βs m →
      A * Real.log (F.βs m) ^ D < (F.side (m + 1) : ℕ) := by
  have hκ : 0 ≤ kappa N := by unfold kappa; positivity
  set a := (K.βstar / (kappa N + 1)) + Real.log K.b
  obtain ⟨x₀, hx⟩ := eventually_atTop.1 (YMFlow.Lib.Misc.ev_side (A * Real.exp a) (1 / (2 * (kappa N + 1))) D
    (by positivity) hD)
  refine ⟨max 3 (Real.exp x₀), le_max_left _ _, fun F m hm1 hβ => ?_⟩
  have hβ3 : 3 ≤ F.βs m := (le_max_left _ _).trans hβ
  have h0 : 0 < F.βs m := by linarith
  have h1 := hx (Real.log (F.βs m)) ((Real.le_log_iff_exp_le h0).2 ((le_max_right _ _).trans hβ))
  rw [Real.exp_log h0] at h1
  refine lt_of_lt_of_le ?_ (side_exp F hm1)
  have h2 := mul_lt_mul_of_pos_left h1 (Real.exp_pos (-a))
  refine lt_of_eq_of_lt ?_ h2
  rw [show Real.exp (-a) * (A * Real.exp a * Real.log (F.βs m) ^ D) =
    (Real.exp (-a) * Real.exp a) * (A * Real.log (F.βs m) ^ D) by ring, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_mul]

/-- The bound of the errors of `tform_main`. -/
def tfErr (n : ℕ) (k D C C' a β : ℝ) : ℝ :=
  ((1 + (Real.log β ^ D) ^ 4 * 4 * Real.log β ^ D) * C +
    n * ((n + 2) * ((1 + (Real.log β ^ D) ^ 4 * 4 * k * Real.log β ^ D) ^ (n + 2) * C'))) *
      Real.exp (-(a * Real.log β ^ (5 : ℕ)))

theorem sm_tfErr (n : ℕ) (k : ℝ) {D : ℝ} (hD : 0 ≤ D) (C C' : ℝ) {a : ℝ} (ha : 0 < a) : Sm (tfErr n k D C C' a) := by
  have hl := Pb.logr D hD
  have h4 : Pb fun β => (Real.log β ^ D) ^ 4 * 4 := (hl.pow 4).mul (Pb.const 4)
  refine (sm_exp' ha).pb_mul (((Pb.const 1).add (h4.mul hl)).mul (Pb.const C) |>.add
    ((Pb.const n).mul ((Pb.const ((n : ℝ) + 2)).mul ((((Pb.const 1).add ((h4.mul (Pb.const k)).mul hl)).pow (n + 2)).mul
      (Pb.const C')))))

theorem s_pow {K : Construction N ε} {F : Flow K} {m : ℕ} {hm1 : F.Def (m + 1)} {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ}
    (S : EventSetting F m hm1 c₁ χ₀ D) (k : ℕ) : S.s ^ k = F.βs m ^ (-(k : ℝ) / 2) := by
  have hβ : 0 ≤ F.βs m := by linarith [YMFlow.Lib.Misc.three_le_beta hm1.prev]
  show (F.βs m ^ (-(1 / 2 : ℝ))) ^ k = _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hβ]
  congr 1; ring

/-- The sum of the errors in `tform_main`. -/
theorem tform_err {n : ℕ} {s t a b : ℝ} {x y : ℕ → ℝ} {e e' : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h : |a - b| ≤ e) (h' : ∀ k ∈ Icc 1 n, |x k - y k| ≤ e') (ht : t = a + ∑ k ∈ Icc 1 n, s ^ k * x k) :
    |t - (b + ∑ k ∈ Icc 1 n, s ^ k * y k)| ≤ e + n * e' := by
  have e1 : t - (b + ∑ k ∈ Icc 1 n, s ^ k * y k) = (a - b) + ∑ k ∈ Icc 1 n, s ^ k * (x k - y k) := by
    simp only [ht, mul_sub, Finset.sum_sub_distrib]; ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add h ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
  refine (Finset.sum_le_card_nsmul _ _ e' fun k hk => ?_).trans_eq (by simp)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hs k)]
  exact (mul_le_mul (pow_le_one₀ hs hs1) (h' k hk) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- **The polynomial part**: the torus against `ℤ⁴`, up to any power of `β_m`. -/
theorem tform_main {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) (hGT : GraphsTorus.Stmt N ε K)
    (hHG : HeatGauss.PartP K) (H : HaarChart N) {c : ℝ} (hc : 0 < c) (Cj : ℕ → ℝ) (q n : ℕ) {u : ℝ} (CW : ℝ)
    (CR : ℝ → ℝ → ℝ) {c₁ : ℝ} {χ₀ : ℝ → ℝ} {D : ℝ} (hD6 : 6 ≤ D) (M : ℝ) : ∃ β₀ A : ℝ, 0 ≤ A ∧
    ∀ W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj,
    OneStepDataWith K q W u CW CR → ∀ (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) (S : EventSetting F m hm1 c₁ χ₀ D),
    β₀ ≤ F.βs m → ∀ (hM : (stepMatT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel).PosDef)
      (y : ℕ → MvPolynomial (Sl (F.side (m + 1)) (F.side m) N) ℝ), IsY K (W F m hm1.prev) H y →
    ∀ o : Pt ℤ, proj (F.side (m + 1)) o = S.o → ∀ j < 3, ∀ es : Fin (j + 1) → Link ℤ,
    (∀ i, es i ∈ cubeL o S.RY) → ∀ (V : F.Coarse m) (as : Fin (j + 1) → LieIdx N),
    |Tform (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel hM) y S.s n
        (wL (fun i => projLink (F.side (m + 1)) (es i)) as) (S.Bfld V) -
      ((1 / 2) * quadDeriv ((W F m hm1.prev 0).kernel.prime K.params) (cubeLift o S.RY (S.Bfld V)) (j + 1) es
          (fun i => lieBasis N (as i)) +
        ∑ k ∈ Icc 1 n, F.βs m ^ (-(k : ℝ) / 2) * PjDerivZ K H q (W F m hm1.prev 0).kernel
          (actionForms (W F m hm1.prev)) k (cubeLift o S.RY (S.Bfld V)) es (fun i => lieBasis N (as i)))| ≤
      A * F.βs m ^ (-M) := by
  obtain ⟨η, hη, hη1, hin⟩ := YMFlow.Lib.OneStep.inputs_unif (N := N) hc Cj q n CW
  obtain ⟨a, C, ha, hB⟩ := hFl η (c / 2) hη hη1 (half_pos hc)
  obtain ⟨a', C', ha', hG⟩ := hGT n η (c / 2) hη hη1 (half_pos hc)
  have hD0 : 0 ≤ D := by linarith
  have ham : 0 < min (a / 2) a' := lt_min (half_pos ha) ha'
  obtain ⟨A, hA0, hA⟩ := sm_tfErr n (Fintype.card (LieIdx N)) hD0 |C| |C'| ham M
  obtain ⟨β₀, hβ₀, hside⟩ := side_big K 2 hD0
  refine ⟨β₀, A, hA0, ?_⟩
  intro W hW F m hm1 S hβ hM y hy o ho j hj es hes V as
  have hβ3 : 3 ≤ F.βs m := hβ₀.trans hβ
  have hl1 := Lib.Gaussian.one_le_log hβ3
  obtain ⟨hcls, hinp⟩ := hin (W F m hm1.prev) (hW.2.2.1 F m hm1.prev)
  have hbody := hB _ hcls
  have hL4 : 4 * S.RY + 1 < (F.side (m + 1) : ℕ) := by
    have h1 := hside F m hm1 hβ
    have h2 := S.RY_hi
    have : (4 * (S.RY : ℝ) + 1) < (F.side (m + 1) : ℕ) := by linarith
    exact_mod_cast this
  have hL5 : Real.log (F.βs m) ^ (5 : ℕ) ≤ (F.side (m + 1) : ℕ) := by
    have h1 : Real.log (F.βs m) ^ (6 : ℕ) ≤ 2 * (S.RY : ℝ) + 1 := S.RY_lo
    have h2 : ((2 * S.RY + 1 : ℕ) : ℝ) < (F.side (m + 1) : ℕ) := by exact_mod_cast S.RY_side
    have h3 := pow_le_pow_right₀ hl1 (show 5 ≤ 6 by norm_num)
    push_cast at h2
    linarith
  set P := Real.log (F.βs m) ^ D with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg (by linarith) D
  set E := Real.exp (-(min (a / 2) a' * Real.log (F.βs m) ^ (5 : ℕ))) with hE
  have hBz : ∀ g, ¬ LinkOfCubeT (proj (F.side (m + 1)) o) S.RY g → S.Bfld V g = 0 := fun g hg => by
    rw [ho] at hg
    exact if_neg fun h => hg h.2
  have hBP := YMFlow.Lib.Graphs.norm_Bfld_le S V
  have hcard : ((cubeL o S.RY).card : ℝ) ≤ P ^ 4 * 4 := by
    have h1 : ((cubeL o S.RY).card : ℝ) ≤ (2 * (S.RY : ℝ) + 1) ^ 4 * 4 := by exact_mod_cast card_cubeL o S.RY
    have h2 := pow_le_pow_left₀ (by positivity) S.RY_hi 4
    linarith
  have hE1 : Real.exp (-(a * (F.side (m + 1) : ℕ) / 2)) * |C| ≤ |C| * E := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (abs_nonneg _)
    calc _ ≤ a / 2 * (F.side (m + 1) : ℕ) := mul_le_mul (min_le_left _ _) hL5 (by positivity) (half_pos ha).le
      _ = _ := by ring
  have hLf : ((F.side (m + 1) : ℕ) : ℝ) ≤ (F.side m : ℕ) := by
    have h1 := F.side_succ hm1
    have h2 := Nat.le_mul_of_pos_left (F.side (m + 1) : ℕ) K.b_pos
    exact_mod_cast h1 ▸ h2
  have hE2 : C' * Real.exp (-(a' * (F.side m : ℕ))) ≤ |C'| * E := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (abs_nonneg _))
    exact mul_le_mul (min_le_right _ _) (hL5.trans hLf) (by positivity) ha'.le
  have hquad := quad_sub_le (N := N) (o := o) (R := S.RY) S.RY_side hbody.2.1.2.1.isSymm
    (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le) hP0 (fun e he f hf =>
      (prime_near ha hbody.2.1.2.1.transInv (YMFlow.Lib.OneStep.wrow_of_wnorm (abs_nonneg C)
        (hbody.1.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal (le_abs_self C))))
        (hbody.2.2.2.2.2 _ _ (F.side_succ hm1)).2.2.2.2.2.2.1 hL4 e he f hf).trans hE1) hBz hBP hj hes as
  have hpj := fun k (hk : k ∈ Icc 1 n) => pj_sub_le (n := n) (hHG c Cj q (W F m hm1.prev) H _ _
    ⟨η, c / 2, hη, hη1, half_pos hc, hcls⟩ (F.side_succ hm1))
    (fun h l h1 h2 h3 s hs => ((hG H q _ _ _ _ hcls hinp (F.side_succ hm1)).2.1 h l h1 h2 h3 s hs).trans hE2)
    hM (stepRel_torus K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel hM) hy (mem_Icc.1 hk).1
    (mem_Icc.1 hk).2 hL4 (mul_nonneg (abs_nonneg C') (Real.exp_pos _).le) hBz hP0 hBP (Nat.succ_ne_zero j) hes as
  have hkey := tform_err (YMFlow.Lib.Graphs.s_pos S).le (s_le_one S) hquad hpj rfl
  simp only [s_pow S] at hkey
  refine (le_trans ?_ (le_abs_self _)).trans (hA (F.βs m) hβ3)
  refine le_trans (by simpa only [Tform, s_pow S] using hkey) ?_
  have hk0 : (0 : ℝ) ≤ Fintype.card (LieIdx N) := Nat.cast_nonneg _
  have h1 : (1 + ((cubeL o S.RY).card : ℝ) * P) * (|C| * E) ≤ (1 + P ^ 4 * 4 * P) * (|C| * E) := by gcongr
  have h2 : (n : ℝ) * ((n + 2) * ((1 + (cubeL o S.RY).card * Fintype.card (LieIdx N) * P) ^ (n + 2) * (|C'| * E))) ≤
      n * ((n + 2) * ((1 + P ^ 4 * 4 * Fintype.card (LieIdx N) * P) ^ (n + 2) * (|C'| * E))) := by gcongr
  refine (add_le_add h1 h2).trans_eq ?_
  simp only [tfErr, ← hP, ← hE]
  ring

end YMFlow.M2.Proofs.OnEvent
