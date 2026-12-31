module

public import YMFlow.M2.Proofs.ThirdStep.Step2
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian05
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.LatticeSym.LatticeSym01
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Series.Series03

/-!
# l.thirdstep, Step 3 (10:171-181): the second claim of (i), `Order`

For `|B|_{e,D} ≤ L^D` (`L = log β_m`) let `B' = B` on the links `f` with `|e - f| ≤ L⁵` and `0` elsewhere,
`B'' = B - B'`. Then `|B'| ≤ L^D(1+L⁵)^D ≤ L^{D₂}` and Step 2 applies to `B'`;
`Ξ(B) - Ξ(B') = (D³𝓡_{m+1}(B) - D³𝓡_{m+1}(B')) - J^*(E[D³𝓡_m(JB+Z)] - E[D³𝓡_m(JB'+Z)])`. The first
difference is of every order by l.localisation (`Local`, level `m+1`), the second is bounded by
(e.pullback): the links `f` far from `be` by the tails of the columns of `J` and l.localisation (i), the
others by l.smoothing (`Lipschitz`) and the smallness of `JB''` near `be` (`far_act_le`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- The localised field `B'` of Step 3. -/
@[expose] def cut (B : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) : Field ℤ (Lie N) :=
  fun f => if (ldist e f : ℝ) ≤ R then B f else 0

theorem cut_bound {B : Field ℤ (Lie N)} {e : Link ℤ} {L D : ℝ} (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hB : ∀ f, ‖B f‖ ≤ L ^ D * (1 + (ldist e f : ℝ)) ^ D) (f : Link ℤ) :
    ‖cut B e (L ^ 5) f‖ ≤ 2 ^ D * L ^ (6 * D) := by
  unfold cut
  split_ifs with h
  · have hL0 : 0 < L := by linarith
    have h1 : 1 + (ldist e f : ℝ) ≤ 2 * L ^ 5 := by
      have : 1 ≤ L ^ 5 := one_le_pow₀ hL
      linarith
    calc ‖B f‖ ≤ L ^ D * (1 + (ldist e f : ℝ)) ^ D := hB f
      _ ≤ L ^ D * (2 * L ^ 5) ^ D := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) h1 hD) (Real.rpow_nonneg hL0.le _)
      _ = 2 ^ D * L ^ (6 * D) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast L 5,
            ← Real.rpow_mul hL0.le, ← mul_assoc, mul_comm (L ^ D), mul_assoc, ← Real.rpow_add hL0]
          congr 2
          push_cast
          ring
  · simp only [norm_zero]
    positivity

/-- `B'' = B - B'` vanishes near `e` and is bounded as `B`. -/
theorem rest_facts (B : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) :
    (∀ h, (B - cut B e R) h ≠ 0 → R < (ldist e h : ℝ)) ∧
      (∀ h, ‖(B - cut B e R) h‖ ≤ ‖B h‖) := by
  refine ⟨fun h hne => ?_, fun h => ?_⟩
  · by_contra hle
    exact hne (by simp [cut, not_lt.1 hle])
  · simp only [Pi.sub_apply, cut]
    split_ifs <;> simp

/-- Splitting a weighted sum into the far part (`R < d`) and the rest. -/
theorem split_sum (a a' x : Link ℤ → ℝ≥0∞) (far : Link ℤ → Prop) [DecidablePred far] {K1 K2 : ℝ≥0∞}
    (ha : ∀ f, a f ≤ a' f) (hx : ∀ f, x f ≤ (if far f then K1 else 0) + K2) :
    ∑' f, a f * x f ≤ K1 * ∑' f, (if far f then a' f else 0) + K2 * ∑' f, a' f := by
  calc ∑' f, a f * x f ≤ ∑' f, ((if far f then a' f else 0) * K1 + a' f * K2) :=
        ENNReal.tsum_le_tsum fun f => by
          refine (mul_le_mul' (ha f) (hx f)).trans_eq ?_
          split_ifs <;> simp [mul_add]
    _ = _ := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, mul_comm K1,
          mul_comm K2]

/-- `β^k e^{-(c/2)L^n} ≤ e^{(k+w)²/(2c)} β^{-w}` for `n ≥ 2`, `L = log β ≥ 1`. -/
theorem every_order' {c : ℝ} (hc : 0 < c) (k w : ℝ) {β : ℝ} (hβ : 3 ≤ β) {n : ℕ} (hn : 2 ≤ n) :
    β ^ k * Real.exp (-(c / 2 * Real.log β ^ n)) ≤
      Real.exp ((k + w) ^ 2 / (4 * (c / 2))) * β ^ (-w) := by
  have hL := Lib.Gaussian.one_le_log hβ
  have h2 : Real.log β ^ 2 ≤ Real.log β ^ n := pow_le_pow_right₀ hL hn
  refine le_trans ?_ (Lib.Misc.every_order (a := c / 2) (by positivity) k w (by linarith : (0 : ℝ) < β))
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by linarith) _)
  have : 0 ≤ c / 2 := by positivity
  nlinarith

theorem norm_cut_le (B : Field ℤ (Lie N)) (e : Link ℤ) (R : ℝ) (h : Link ℤ) :
    ‖cut B e R h‖ ≤ ‖B h‖ := by
  unfold cut
  split_ifs <;> simp

/-- `‖d₁ - d₂‖_{f,D} ≤ ‖d₁‖_{f,D} + ‖d₂‖_{f,D}`. -/
theorem coefRowNorm_sub_le (d1 d2 : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (f : Link ℤ) (D : ℝ) :
    coefRowNorm (l' := 2) (fun es Xs => d1 es Xs - d2 es Xs) f D ≤
      coefRowNorm (l' := 2) d1 f D + coefRowNorm (l' := 2) d2 f D := by
  have h := Lib.Gaussian.coefRowNorm_le_add (d := fun es Xs => d1 es Xs - d2 es Xs) (d1 := d1) (d2 := d2)
    (a1 := 1) (a2 := 1) f D fun es as => by
      simp only [one_mul]
      exact enorm_sub_le
  simpa using h

/-- Near `be` (`|f - be| ≤ L⁴`): `sup_{g ∈ Y(f)} |J(B - B')_g| ≤ L^D e^{-cL⁵/2} B` (10:177). -/
theorem near_sup {J : Kern} {b : ℕ} {c CJ : ℝ} (hJ : Lib.Resolvent.KDecay J b c CJ) (hb : 3 ≤ b) (hc : 0 < c)
    (hCJ : 0 ≤ CJ) {β D : ℝ} (hL : 1 ≤ Real.log β) (hD : 0 ≤ D) {e f : Link ℤ}
    (hf : (pdist f.1 (coarseZ b e.1) : ℝ) ≤ Real.log β ^ 4) {B : Field ℤ (Lie N)}
    (hB : ∀ h, ‖B h‖ ≤ Real.log β ^ D * (1 + (ldist e h : ℝ)) ^ D) :
    fieldSup (J.act B - J.act (cut B e (Real.log β ^ 5))) (nearLinks β f) ≤
      ENNReal.ofReal (Real.log β ^ D) *
        (ENNReal.ofReal (Real.exp (-(c / 2 * Real.log β ^ 5))) * Lib.Series.bigB (c / 2) CJ D) := by
  have hb1 : 1 ≤ b := by omega
  have hM : 0 ≤ Real.log β ^ D := Real.rpow_nonneg (by linarith) _
  have hB' : ∀ h, ‖cut B e (Real.log β ^ 5) h‖ ≤ Real.log β ^ D * (1 + (ldist e h : ℝ)) ^ D :=
    fun h => (norm_cut_le B e _ h).trans (hB h)
  rw [act_sub J (Lib.Resolvent.summable_row_poly hJ hb1 hc hCJ hM hD hB) (Lib.Resolvent.summable_row_poly hJ hb1 hc hCJ hM hD hB')]
  refine iSup₂_le fun g hg => ?_
  refine Lib.Resolvent.far_act_le hJ hb hc hCJ hL hD ?_ (rest_facts B e _).1
    (fun h => ((rest_facts B e _).2 h).trans (hB h))
  have h1 := Lib.LatticeSym.pdist_triangle g.1 f.1 (coarseZ b e.1)
  have h2 : (ldist f g : ℝ) ≤ Real.log β ^ 4 := hg
  have h3 := Lib.LatticeSym.pdist_comm' g.1 f.1
  have h4 : (pdist g.1 (coarseZ b e.1) : ℝ) ≤ (pdist g.1 f.1 : ℝ) + pdist f.1 (coarseZ b e.1) := by
    exact_mod_cast h1
  simp only [ldist] at h2
  rw [h3] at h4
  linarith

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
  {Z : Ω₀ → Field ℤ (Lie N)}

/-- `Ξ(B) = Ξ(B') + (D³𝓡_{m+1}(B) - D³𝓡_{m+1}(B')) - J^*(E[D³𝓡_m(JB+Z)] - E[D³𝓡_m(JB'+Z)])`. -/
theorem xi_split (p : BlockParams) (m : ℕ) {βm βm1 : ℝ} (R0 : WeaklyLocal N βm)
    (R1 : WeaklyLocal N βm1) (hZ : IsCentredGaussianField P Z (scalarCov (Gseq p m))) {c C : ℝ}
    (hdec : HasDecayOf R0.a βm c C) {SC : ℝ≥0∞} (hSC : SC ≠ ⊤)
    (hcol : ∀ e, ∑' f, ENNReal.ofReal |Jseq p m f e| ≤ SC) (B B' : Field ℤ (Lie N))
    (E : Fin 3 → Link ℤ) (Xs : Fin 3 → Lie N) :
    XiDeriv p m R0 R1 B E Xs = XiDeriv p m R0 R1 B' E Xs + (R1.deriv B E Xs - R1.deriv B' E Xs) -
      Lib.OneStep.pullC (Jseq p m) (fun es Xs' =>
        R0.gaussDeriv (Gseq p m) Kern.idK ((Jseq p m).act B) es Xs' -
          R0.gaussDeriv (Gseq p m) Kern.idK ((Jseq p m).act B') es Xs') E Xs := by
  have hs : ∀ B' : Field ℤ (Lie N), GaussDerivSummable R0 (Gseq p m) (Jseq p m) B' E Xs := fun B' =>
    Lib.Gaussian.gaussDerivSummable_of R0 hZ hdec hSC hcol B' E Xs
  rw [← pullC_sub _ E Xs (Lib.Gaussian.summable_pullC_gauss R0 (hs B)) (Lib.Gaussian.summable_pullC_gauss R0 (hs B')),
    ← Lib.Gaussian.gaussDeriv_eq_pullC R0 (hs B), ← Lib.Gaussian.gaussDeriv_eq_pullC R0 (hs B')]
  unfold XiDeriv
  ring

/-- The difference `D³𝓡_{m+1}(B) - D³𝓡_{m+1}(B')` is of every order (l.localisation, `Local`). -/
theorem local_term (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K) (u cdec Cdec : ℝ)
    (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) (w : ℝ) (hw : 0 ≤ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ m < Dt.M,
      ∀ (e : Link ℤ) (B : Field ℤ (Lie N)),
        coefRowNorm (l' := 2) (fun es Xs => (Dt.R (m + 1)).deriv B es Xs -
          (Dt.R (m + 1)).deriv (cut B e (Real.log (Dt.βs m) ^ 5)) es Xs) e D ≤
          ENNReal.ofReal (C * Dt.βs m ^ (-w)) := by
  obtain ⟨CL, hCL⟩ := hloc.2.2.1 u cdec Cdec C2 C3 D hD w hw
  refine ⟨max CL 0 * max 1 (Lib.Laplace.Kβ K ^ w), by positivity, fun Dt m hm e B => ?_⟩
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ3' := Dt.hyp.three_le (m + 1) (Nat.succ_le_of_lt hm)
  have hagree : ∀ f ∈ nearLinks (Dt.βs (m + 1)) e, B f = cut B e (Real.log (Dt.βs m) ^ 5) f := by
    intro f hf
    have hf' : (ldist e f : ℝ) ≤ Real.log (Dt.βs (m + 1)) ^ 4 := hf
    unfold cut
    rw [if_pos]
    have h0 : 0 ≤ Real.log (Dt.βs (m + 1)) := Real.log_nonneg (by linarith)
    calc (ldist e f : ℝ) ≤ Real.log (Dt.βs (m + 1)) ^ 4 := hf'
      _ ≤ Real.log (Dt.βs m) ^ 4 := pow_le_pow_left₀ h0 (Lib.Misc.log_succ_le Dt hm) 4
      _ ≤ Real.log (Dt.βs m) ^ 5 := pow_le_pow_right₀ (Lib.Gaussian.one_le_log hβ3) (by norm_num)
  refine (hCL Dt (m + 1) (Nat.succ_le_of_lt hm) 2 (by norm_num) B _ e hagree).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hcmp := (Lib.Laplace.beta_rpow_cmp Dt hm (-w)).2
  rw [neg_neg] at hcmp
  have hx : 0 ≤ Dt.βs (m + 1) ^ (-w) := Real.rpow_nonneg (by linarith) _
  calc CL * Dt.βs (m + 1) ^ (-w) ≤ max CL 0 * Dt.βs (m + 1) ^ (-w) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hx
    _ ≤ max CL 0 * (max 1 (Lib.Laplace.Kβ K ^ w) * Dt.βs m ^ (-w)) :=
        mul_le_mul_of_nonneg_left hcmp (le_max_right _ _)
    _ = _ := by ring

theorem mul_rpow_le_max {β C : ℝ} (hβ : 1 ≤ β) : C * β ^ C ≤ max C 0 * β ^ max C 0 :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ (le_max_left _ _))
      (le_max_right _ _))

/-- The row norm at `f` of `E[D³𝓡_m(JB+Z)] - E[D³𝓡_m(JB'+Z)]`: at most `2Cβ^C` if `|f - be| > L⁴`
(l.localisation (i)), and `Cβ^C L^D e^{-cL⁵/2} B + C(w)β^{-w}` always (l.smoothing, `near_sup`). -/
theorem diff_row {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} {Dt : ContractionData K u cdec Cdec C2 C3}
    {m : ℕ} (hm : m < Dt.M) {c CU Cg CS Cw D : ℝ} (hc : 0 < c) (hCU : 0 ≤ CU)
    (hJ : Lib.Resolvent.KDecay (Jseq K.params m) K.b c CU) (hCg0 : 0 ≤ Cg) (hD : 0 ≤ D)
    (hCg : ∀ (f : Link ℤ) (A : Field ℤ (Lie N)), coefRowNorm (l' := 2) (fun es Xs =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs) f D ≤ ENNReal.ofReal (Cg * Dt.βs m ^ Cg))
    (hCw : ∀ (f : Link ℤ) (A A' : Field ℤ (Lie N)), (∀ g, inTree K.b g → A g = A' g) →
      coefRowNorm (l' := 2) (fun es Xs =>
        (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A es Xs -
          (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK A' es Xs) f D ≤
        ENNReal.ofReal (CS * Dt.βs m ^ CS) * fieldSup (A - A') (nearLinks (Dt.βs m) f) +
          ENNReal.ofReal (Cw * Dt.βs m ^ (-(u + 1 / 2))))
    {e : Link ℤ} {B : Field ℤ (Lie N)}
    (hB : ∀ h, ‖B h‖ ≤ Real.log (Dt.βs m) ^ D * (1 + (ldist e h : ℝ)) ^ D) (f : Link ℤ) :
    coefRowNorm (l' := 2) (fun es Xs =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es Xs -
        (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK
          ((Jseq K.params m).act (cut B e (Real.log (Dt.βs m) ^ 5))) es Xs) f D ≤
      (if Real.log (Dt.βs m) ^ 4 < (pdist f.1 (coarseZ K.b e.1) : ℝ) then
        ENNReal.ofReal (2 * Cg * Dt.βs m ^ Cg) else 0) +
      ENNReal.ofReal (max CS 0 * Dt.βs m ^ max CS 0 * (Real.log (Dt.βs m) ^ D *
        (Real.exp (-(c / 2 * Real.log (Dt.βs m) ^ 5)) * (Lib.Series.bigB (c / 2) CU D).toReal)) +
          max Cw 0 * Dt.βs m ^ (-(u + 1 / 2))) := by
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hL := Lib.Gaussian.one_le_log hβ3
  split_ifs with hfar
  · refine le_add_right ((coefRowNorm_sub_le _ _ f D).trans ?_)
    refine (add_le_add (hCg f _) (hCg f _)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [zero_add]
  have hT : ∀ g, inTree K.b g → (Jseq K.params m).act B g =
      (Jseq K.params m).act (cut B e (Real.log (Dt.βs m) ^ 5)) g := fun g hg => by
    rw [Lib.Resolvent.act_jseq_tree K.params m _ hg, Lib.Resolvent.act_jseq_tree K.params m _ hg]
  refine (hCw f _ _ hT).trans ?_
  have hs := near_sup hJ K.three_le_b hc hCU hL hD (not_lt.1 hfar) hB
  have hM : 0 ≤ Real.log (Dt.βs m) ^ D := Real.rpow_nonneg (by linarith) _
  have hX : 0 ≤ Real.log (Dt.βs m) ^ D *
      (Real.exp (-(c / 2 * Real.log (Dt.βs m) ^ 5)) * (Lib.Series.bigB (c / 2) CU D).toReal) := by positivity
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (ENNReal.ofReal_le_ofReal ?_)
  · rw [ENNReal.ofReal_mul (p := max CS 0 * Dt.βs m ^ max CS 0) (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_rpow_le_max hβ1)) (hs.trans_eq ?_)
    rw [ENNReal.ofReal_mul hM, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (Lib.Series.bigB_ne_top (half_pos hc) CU D)]
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)

theorem arith3 {CP Cg CS' Cw' B0 B1 E1 E2 x1 y1 x2 bD ℓ y2 P : ℝ}
    (hCP : 0 ≤ CP) (hCg : 0 ≤ Cg) (hCS : 0 ≤ CS') (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1) (hx2 : 0 ≤ x2)
    (hy2 : 0 ≤ y2) (h1 : x1 * y1 ≤ E1 * P) (h2 : x2 * bD * y2 ≤ E2 * P) (hℓ : ℓ ≤ bD) :
    CP * (2 * Cg * x1 * (y1 * B1) + (CS' * x2 * (ℓ * (y2 * B1)) + Cw' * P) * B0) ≤
      CP * (2 * Cg * E1 * B1 + (CS' * E2 * B1 + Cw') * B0) * P := by
  have h2' : x2 * ℓ * y2 ≤ E2 * P :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ hx2) hy2).trans h2
  have a1 : 2 * Cg * B1 * (x1 * y1) ≤ 2 * Cg * B1 * (E1 * P) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have a2 : CS' * B1 * B0 * (x2 * ℓ * y2) ≤ CS' * B1 * B0 * (E2 * P) :=
    mul_le_mul_of_nonneg_left h2' (by positivity)
  calc _ = CP * (2 * Cg * B1 * (x1 * y1) + CS' * B1 * B0 * (x2 * ℓ * y2) + Cw' * B0 * P) := by ring
    _ ≤ CP * (2 * Cg * B1 * (E1 * P) + CS' * B1 * B0 * (E2 * P) + Cw' * B0 * P) :=
        mul_le_mul_of_nonneg_left (by linarith) hCP
    _ = _ := by ring

end YMFlow.M2.Proofs.ThirdStep
