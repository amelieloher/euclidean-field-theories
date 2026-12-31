module

public import YMFlow.M3.Proofs.Annulus.NchiFar

/-!
# l.annulus, helper: polynomial growth of the frames of `𝒩_R` (B:974)

`𝒩_R = 𝒮_R𝒟*` with `𝒟*` supported at the two ends of a link (entries bounded by `(1 + |θ_e|K_A)²`), and `𝒮_R` affine
in `log(R/2)` (`Lib.Ward.mk_aff`, between `R = 2` and `R = 4`), of polynomial growth at `R = 2, 4`: the frames of `𝒩_R`
grow polynomially, uniformly in `R` up to `1 + log R` (`growth_N`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Annulus

open YMFlow YMFlow.Lib.Ward
open scoped ContDiff

variable {N : ℕ}

/-- The entries of `𝒟`. -/
lemma abs_Dker0_le {X : Lie N} (hX : ‖X‖ ≤ 1) (n : Fin 3) (e : Link ℤ) (x : Pt ℤ) (α β : LieIdx N) :
    |Dker0 X n e x α β| ≤
      YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Taylor.theta e| * YMFlow.Lib.Taylor.KA N) ^ 2 := by
  have hn : (n : ℕ) ≤ 2 := by omega
  have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hb : ∀ r : ℝ, |r| = |YMFlow.Lib.Taylor.theta e| →
      |YMFlow.Lib.Taylor.tcM n (fun t => YMFlow.Lib.SUChart.Ex X (r * t)) α β| ≤
        YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + |YMFlow.Lib.Taylor.theta e| * YMFlow.Lib.Taylor.KA N) ^ 2 :=
    fun r hr => by
      refine (YMFlow.Lib.Taylor.abs_le_mx _ α β).trans ((YMFlow.Lib.Taylor.mx_tcM_Ex_le hX r n).trans ?_)
      rw [hr]
      exact mul_le_mul_of_nonneg_left (YMFlow.Lib.Taylor.pow_le_one_add_sq (by positivity) hn)
        (YMFlow.Lib.Taylor.mx_nonneg _)
  rw [YMFlow.Lib.Taylor.Dker0_eq]
  by_cases h1 : x = e.tgt
  · subst h1
    rw [show (fun t => YMFlow.Lib.Taylor.Dm X t e e.tgt) =
        fun t => YMFlow.Lib.SUChart.Ex X (YMFlow.Lib.Taylor.theta e * t) from
      funext fun t => YMFlow.Lib.Critical.Dm_tgt X t e]
    exact hb _ rfl
  · by_cases h2 : x = e.1
    · subst h2
      rw [show (fun t => YMFlow.Lib.Taylor.Dm X t e e.1) =
          fun t => -YMFlow.Lib.SUChart.Ex X (-YMFlow.Lib.Taylor.theta e * t) from
        funext fun t => YMFlow.Lib.Critical.Dm_src X t e,
        YMFlow.Lib.Critical.tcM_neg (YMFlow.Lib.Taylor.smoothM_Ex X _) hn, Matrix.neg_apply, abs_neg]
      exact hb _ (abs_neg _)
    · rw [show (fun t => YMFlow.Lib.Taylor.Dm X t e x) = fun _ => (0 : LieEnd N) from
        funext fun t => YMFlow.Lib.Taylor.Dm_eq_zero' X t (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h2, h1⟩),
        YMFlow.Lib.Taylor.tcM_zero_fun, Matrix.zero_apply, abs_zero]
      exact mul_nonneg (YMFlow.Lib.Taylor.mx_nonneg _) (sq_nonneg _)

lemma ends_close (e : Link ℤ) : enorm4 (ptR e.1) ≤ enorm4 (midpt e) + 1 / 2 ∧
    enorm4 (ptR e.tgt) ≤ enorm4 (midpt e) + 1 / 2 := by
  have h1 : ptR e.1 = midpt e + (-(1 / 2) : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
    funext k; simp [midpt, ptR]
  have h2 : ptR e.tgt = midpt e + (1 / 2 : ℝ) • (Pi.single e.2 1 : Dir → ℝ) := by
    funext k; simp [midpt, ptR, Link.tgt, YMFlow.unit, Pi.single_apply]; split_ifs <;> ring
  constructor
  · rw [h1]; refine (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans ?_; rw [enorm4_half]; norm_num
  · rw [h2]; refine (YMFlow.Lib.Taylor.enorm4_add_le _ _).trans ?_; rw [enorm4_half]; norm_num

lemma abs_theta_le (e : Link ℤ) : |YMFlow.Lib.Taylor.theta e| ≤ enorm4 (midpt e) + 1 := by
  rw [YMFlow.Lib.Critical.theta_eq]
  have hm := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  split_ifs
  · have h0 : |((e.1 0 : ℤ) : ℝ)| ≤ enorm4 (ptR e.1) :=
      ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (ptR e.1) 0)).trans (Lib.Poly.norm_le_enorm4 _)
    rw [abs_div, abs_two]
    have := (ends_close e).1
    have := abs_nonneg ((e.1 0 : ℤ) : ℝ)
    linarith
  · rw [abs_zero]; linarith

/-- **`𝒮𝒟*` from a bound of `𝒮`.** -/
lemma raw_nOf {X : Lie N} (hX : ‖X‖ ≤ 1) {S : TKer N (Pt ℤ) (Pt ℤ)} {B : ℝ} (hB : 0 ≤ B) {k : ℕ}
    (hS : ∀ n x x' α β, |S n x x' α β| ≤ B * (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k)
    (n : Fin 3) (x : Pt ℤ) (e : Link ℤ) (α β : LieIdx N) :
    |M3.nOf X S n x e α β| ≤ 72 * 2 ^ k * Fintype.card (LieIdx N) * B * YMFlow.Lib.Taylor.mx (1 : LieEnd N) *
      (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ (k + 2) := by
  set P := 1 + enorm4 (ptR x) + enorm4 (midpt e) with hP
  have hx0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR x)
  have hm0 := YMFlow.Lib.Misc.enorm4_nonneg (midpt e)
  have hP1 : 1 ≤ P := by linarith
  have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hmx := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  obtain ⟨c1, c2⟩ := ends_close e
  -- the entries of `𝒟*`
  have hD : ∀ (b : Fin 3) (x' : Pt ℤ) (δ : LieIdx N), |(Dker0 X).adj b x' e δ β| ≤
      YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (4 * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * P ^ 2) := fun b x' δ => by
    refine (abs_Dker0_le hX b e x' β δ).trans (mul_le_mul_of_nonneg_left ?_ hmx)
    have ht := abs_theta_le e
    have h1 : 1 + |YMFlow.Lib.Taylor.theta e| * YMFlow.Lib.Taylor.KA N ≤ 2 * (1 + YMFlow.Lib.Taylor.KA N) * P := by
      nlinarith [abs_nonneg (YMFlow.Lib.Taylor.theta e)]
    calc _ ≤ (2 * (1 + YMFlow.Lib.Taylor.KA N) * P) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = _ := by ring
  have hSe : ∀ (a : Fin 3) (x' : Pt ℤ), enorm4 (ptR x') ≤ enorm4 (midpt e) + 1 / 2 → ∀ δ,
      |S a x x' α δ| ≤ B * (2 * P) ^ k := fun a x' hx' δ => by
    have hx'0 := YMFlow.Lib.Misc.enorm4_nonneg (ptR x')
    refine (hS a x x' α δ).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ k) hB)
    linarith
  have hprod : ∀ (a b : Fin 3) (x' : Pt ℤ), enorm4 (ptR x') ≤ enorm4 (midpt e) + 1 / 2 →
      |(S a x x' * (Dker0 X).adj b x' e) α β| ≤ Fintype.card (LieIdx N) * (B * (2 * P) ^ k) *
        (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (4 * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * P ^ 2)) := fun a b x' hx' => by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ δ, |S a x x' α δ * (Dker0 X).adj b x' e δ β| ≤ ∑ _δ : LieIdx N, (B * (2 * P) ^ k) *
          (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (4 * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * P ^ 2)) :=
          Finset.sum_le_sum fun δ _ => by
            rw [abs_mul]; exact mul_le_mul (hSe a x' hx' δ) (hD b x' δ) (abs_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  unfold M3.nOf
  rw [mul_end (YMFlow.Lib.SUChart.endSupp_adj X), Matrix.sum_apply]
  set T := Fintype.card (LieIdx N) * (B * (2 * P) ^ k) *
    (YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (4 * (1 + YMFlow.Lib.Taylor.KA N) ^ 2 * P ^ 2)) with hT
  have hT0 : 0 ≤ T := by positivity
  calc |∑ a : Fin 3, (∑ b : Fin 3, if (a : ℕ) + b = n then S a x e.1 * (Dker0 X).adj b e.1 e +
        S a x e.tgt * (Dker0 X).adj b e.tgt e else 0) α β|
      ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 2 * T := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [Matrix.sum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        split_ifs
        · rw [Matrix.add_apply]
          refine (abs_add_le _ _).trans ?_
          linarith [hprod a b e.1 c1, hprod a b e.tgt c2]
        · rw [Matrix.zero_apply, abs_zero]; positivity
    _ = 18 * T := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = _ := by simp only [T, mul_pow]; ring

/-- **The frames of `𝒩_R` grow polynomially**, uniformly in `R` up to `1 + log R`. -/
theorem growth_N {c' : ℝ} {Cj' : ℕ → ℝ} {W0 : LocalTerms N c' Cj'} {X : Lie N} (hX : ‖X‖ ≤ 1)
    {G : ℝ → TKer N (Link ℤ) (Link ℤ)} {S : ℝ → TKer N (Pt ℤ) (Pt ℤ)} (hF : IsFundSol W0 X G S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ m : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ (x : Pt ℤ) (e : Link ℤ) (γ β : LieIdx N),
      n3 (tT fun t => (M3.nOf X (S R)).frame X ptSites linkSites t x e γ β) ≤
        K * (1 + Real.log R) * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ m := by
  obtain ⟨C₂, hC₂, k₂, hk₂⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (hF.1 2 le_rfl).2.2.2.2.2.1
  obtain ⟨C₄, hC₄, k₄, hk₄⟩ := YMFlow.Lib.Majorant.polyGrowth_nat (hF.1 4 (by norm_num)).2.2.2.2.2.1
  have haff : ∀ R, 2 ≤ R → ∀ n x x' α β,
      S R n x x' α β = S 2 n x x' α β + Real.log (R / 2) * SdK X n x x' α β := fun R hR n x x' α β => by
    have := YMFlow.Lib.Ward.mk_aff X ptSites ptSites S (fun t x x' => Sdot X t (ptR x - ptR x'))
      (fun _ _ _ _ => ((cd_Sdot_t X _ _ _).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt)
      (fun R hR j s s' α β => (hF.2.2 R hR j).2 s s' α β) hR x x' α β
    exact congrFun this n
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hcA := YMFlow.Lib.Taylor.cA_nonneg (adMat X)
  have hKA := YMFlow.Lib.Taylor.KA_nonneg (N := N)
  have hmx := YMFlow.Lib.Taylor.mx_nonneg (1 : LieEnd N)
  set C := C₂ + C₄ with hC
  set k := k₂ + k₄ with hk
  have hpk : ∀ (x x' : Pt ℤ) (C' : ℝ) (j : ℕ), C' ≤ C → 0 ≤ C' → j ≤ k →
      C' * (1 + enorm4 (ptSites.pos x) + enorm4 (ptSites.pos x')) ^ j ≤
        C * (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k := fun x x' C' j h1 h0 hj => by
    have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x)
    have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x')
    exact mul_le_mul h1 (pow_le_pow_right₀ (by show 1 ≤ 1 + enorm4 (ptR x) + enorm4 (ptR x'); linarith) hj)
      (by positivity) (by linarith)
  have hSR : ∀ R, 2 ≤ R → ∀ n x x' α β, |S R n x x' α β| ≤
      (3 / Real.log 2 * C * (1 + Real.log R)) * (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k := by
    intro R hR n x x' α β
    have hl : 0 ≤ Real.log (R / 2) := Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have hlR : Real.log (R / 2) ≤ Real.log R := Real.log_le_log (by positivity) (by linarith)
    have e4 := haff 4 (by norm_num) n x x' α β
    rw [show (4 : ℝ) / 2 = 2 by norm_num] at e4
    have hd : SdK X n x x' α β = (S 4 n x x' α β - S 2 n x x' α β) / Real.log 2 := by
      rw [e4, add_sub_cancel_left]; exact (mul_div_cancel_left₀ _ l2.ne').symm
    rw [haff R hR, hd]
    set Q := (1 + enorm4 (ptR x) + enorm4 (ptR x')) ^ k with hQ
    have hQ0 : 0 ≤ Q := by
      have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x); have := YMFlow.Lib.Misc.enorm4_nonneg (ptR x'); positivity
    have b2 : |S 2 n x x' α β| ≤ C * Q :=
      (hk₂ n x x' α β).trans (hpk x x' C₂ k₂ (by linarith) hC₂ (by omega))
    have b4 : |S 4 n x x' α β| ≤ C * Q :=
      (hk₄ n x x' α β).trans (hpk x x' C₄ k₄ (by linarith) hC₄ (by omega))
    have hCQ : 0 ≤ C * Q := by positivity
    have h1 : |S 2 n x x' α β + Real.log (R / 2) * ((S 4 n x x' α β - S 2 n x x' α β) / Real.log 2)| ≤
        C * Q + Real.log R * (2 * (C * Q)) / Real.log 2 := by
      refine (abs_add_le _ _).trans (add_le_add b2 ?_)
      rw [abs_mul, abs_div, abs_of_pos l2, abs_of_nonneg hl]
      have : |S 4 n x x' α β - S 2 n x x' α β| ≤ 2 * (C * Q) := by
        have := abs_sub (S 4 n x x' α β) (S 2 n x x' α β); linarith
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul hlR this (abs_nonneg _) (Real.log_nonneg (by linarith))) l2.le
    refine h1.trans ?_
    have h2 : C * Q ≤ C * Q / Real.log 2 := by
      rw [le_div_iff₀ l2]; nlinarith
    have h3 : C * Q + Real.log R * (2 * (C * Q)) / Real.log 2 ≤
        C * Q / Real.log 2 + Real.log R * (2 * (C * Q)) / Real.log 2 := by linarith
    refine h3.trans ?_
    rw [show C * Q / Real.log 2 + Real.log R * (2 * (C * Q)) / Real.log 2 =
        (C * Q + Real.log R * (2 * (C * Q))) / Real.log 2 by ring,
      show 3 / Real.log 2 * C * (1 + Real.log R) * Q = (3 * (C * Q) * (1 + Real.log R)) / Real.log 2 by ring]
    have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    exact div_le_div_of_nonneg_right (by nlinarith) l2.le
  refine ⟨Fintype.card (LieIdx N) * (9 * YMFlow.Lib.Taylor.cA (adMat X) * (72 * 2 ^ k * Fintype.card (LieIdx N) *
      (3 / Real.log 2 * C) * YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2)), by positivity,
    k + 2 + 8, fun R hR x e γ β => ?_⟩
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hB : 0 ≤ 3 / Real.log 2 * C * (1 + Real.log R) := by positivity
  have h := n3_frame_le X ptSites linkSites (M3.nOf X (S R)) (K := k + 2)
    (C := 72 * 2 ^ k * Fintype.card (LieIdx N) * (3 / Real.log 2 * C * (1 + Real.log R)) *
      YMFlow.Lib.Taylor.mx (1 : LieEnd N) * (1 + YMFlow.Lib.Taylor.KA N) ^ 2)
    (fun n s s' α β => raw_nOf hX hB (hSR R hR) n s s' α β) x e γ β
  refine h.trans (le_of_eq ?_)
  show _ * (1 + enorm4 (ptR x) + enorm4 (midpt e)) ^ (k + 2 + 8) = _
  ring

end YMFlow.M3.Proofs.Annulus
