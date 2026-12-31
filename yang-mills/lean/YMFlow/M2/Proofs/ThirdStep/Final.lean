module

public import YMFlow.M2.Proofs.ThirdStep.Order
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Gaussian.Gaussian06
import YMFlow.Lib.Laplace.Laplace02
import YMFlow.Lib.Misc.Misc05
public import YMFlow.Lib.Misc.Misc12
import YMFlow.Lib.Misc.Misc26
public import YMFlow.Lib.OneStep.OneStep02
public import YMFlow.Lib.Resolvent.Resolvent03
import YMFlow.Lib.Resolvent.Resolvent08
public import YMFlow.Lib.Series.Series03
import YMFlow.Lib.Taylor.Taylor16

/-!
# l.thirdstep (i), first claim (`Bound`), and (ii) (`Lipschitz`)

(i): the domain of the expectations is that of `E[D³𝓡_m(JB + Z)]` (l.smoothing's proof, `Expect`), and
`Ξ_{m+1}(B) = D³𝓡_{m+1}(B) - J^*E[D³𝓡_m(JB+Z)]` is bounded by l.localisation (i) and x.pullback.
(ii): `𝓡_0 = 0`; for `m = k + 1`, `D³𝓡_{k+1}(B) = Ξ_{k+1}(B) + J_k^*E[D³𝓡_k(J_kB+Z)]`, the first term by
(i) (`Order`, level `k`), the difference of the second by x.pullback and l.smoothing.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.ThirdStep

open YMFlow YMFlow.M2

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

private theorem arith_bound {CB CP Cg x y1 y : ℝ} (hCP : 0 ≤ CP) (hCg : 0 ≤ Cg) (hx : 0 ≤ x)
    (hy : y ≤ x) (hy1 : y1 ≤ x) :
    max CB 0 * y1 + CP * (Cg * y) ≤ (max CB 0 + CP * Cg + Cg) * x := by
  have h1 := mul_le_mul_of_nonneg_left hy (mul_nonneg hCP hCg)
  have h2 := mul_le_mul_of_nonneg_left hy1 (le_max_right CB 0)
  nlinarith [mul_nonneg hCg hx]

/-- **l.thirdstep (i), first claim**. -/
theorem bound (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K) (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ}
    (hset : Lib.Misc.Setup K CF) : _root_.YMFlow.M2.ThirdStep.Bound N ε K := by
  intro u cdec Cdec C2 C3 D hD
  obtain ⟨c, CU, hc, hCU, hJ, hJ0⟩ := Lib.Resolvent.unif hU
  obtain ⟨CB, hCB⟩ := hloc.1 u cdec Cdec C2 C3 D hD
  obtain ⟨CP, hCP0, hCP⟩ := Lib.Misc.pull_le_sup hP (D := D) (by linarith) hc hCU.le hJ hJ0
  obtain ⟨Cg, hCg0, hCg⟩ := gauss_bound hloc hset u cdec Cdec C2 C3 hD
  refine ⟨max CB 0 + CP * Cg + Cg, fun Dt m hm e B hB => ?_⟩
  obtain ⟨Ω₀, _, P, Z, hPr, hZ, -⟩ := hset m
  have hdec := Dt.hyp.decay m hm.le
  have hs : ∀ es Xs, GaussDerivSummable (Dt.R m) (Gseq K.params m) (Jseq K.params m) B es Xs :=
    fun es Xs => Lib.Gaussian.gaussDerivSummable_of (Dt.R m) hZ hdec (Lib.Series.bigB_ne_top hc CU 0)
      (fun e => Lib.Resolvent.col_sum_le (hJ m) hc hCU.le e) B es Xs
  obtain ⟨e0, M, D0, hM, hD0, hBp⟩ := Lib.Resolvent.polyBd_of hB
  refine ⟨fun es Xs => ⟨(Lib.Taylor.gaussDerivDomain_idK (Dt.R m) hZ hdec B es Xs).1,
    Lib.Resolvent.summable_norm_row_poly (hJ m) one_le_b hc hCU.le hM hD0 hBp, fun t fs => ?_, hs es Xs⟩, ?_⟩
  · have := (Lib.Taylor.gaussDerivDomain_idK (Dt.R m) hZ hdec ((Jseq K.params m).act B) es Xs).2.2.1 t fs
    rwa [Lib.Taylor.idK_act] at this
  have hβ3 := Dt.hyp.three_le m hm.le
  have hβ1 : (1 : ℝ) ≤ Dt.βs m := by linarith
  have hβ3' := Dt.hyp.three_le (m + 1) (Nat.succ_le_of_lt hm)
  refine (Lib.Gaussian.coefRowNorm_le_add (d1 := fun es Xs => (Dt.R (m + 1)).deriv B es Xs)
    (d2 := Lib.OneStep.pullC (Jseq K.params m) (fun es Xs =>
      (Dt.R m).gaussDeriv (Gseq K.params m) Kern.idK ((Jseq K.params m).act B) es Xs))
    (a1 := 1) (a2 := 1) e D fun es as => ?_).trans ?_
  · simp only [one_mul]
    unfold XiDeriv
    rw [Lib.Gaussian.gaussDeriv_eq_pullC (Dt.R m) (hs _ _)]
    exact enorm_sub_le
  simp only [one_mul]
  have h1 := (hCB Dt (m + 1) (Nat.succ_le_of_lt hm) 2 (by norm_num) B e).1
  have h2 := (hCP m _ e).trans (mul_le_mul_right (iSup_le fun f =>
    hCg Dt m hm f ((Jseq K.params m).act B)) _)
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_mul hCP0]
  have hC : 0 ≤ max CB 0 + CP * Cg + Cg := by positivity
  have hx : 0 ≤ Dt.βs m ^ (max CB 0 + CP * Cg + Cg) := Real.rpow_nonneg (by linarith) _
  have hb1 : Dt.βs (m + 1) ^ max CB 0 ≤ Dt.βs m ^ (max CB 0 + CP * Cg + Cg) :=
    (Real.rpow_le_rpow (by linarith) (Lib.Laplace.beta_succ_le Dt hm) (le_max_right _ _)).trans
      (Real.rpow_le_rpow_of_exponent_le hβ1 (by nlinarith [mul_nonneg hCP0 hCg0]))
  have hb2 : Dt.βs m ^ Cg ≤ Dt.βs m ^ (max CB 0 + CP * Cg + Cg) :=
    Real.rpow_le_rpow_of_exponent_le hβ1 (by nlinarith [mul_nonneg hCP0 hCg0, le_max_right CB 0])
  calc _ ≤ ENNReal.ofReal (max CB 0 * Dt.βs (m + 1) ^ max CB 0) +
        ENNReal.ofReal (CP * (Cg * Dt.βs m ^ Cg)) :=
        add_le_add (ENNReal.ofReal_le_ofReal (mul_rpow_le_max (by linarith))) le_rfl
    _ = ENNReal.ofReal (max CB 0 * Dt.βs (m + 1) ^ max CB 0 + CP * (Cg * Dt.βs m ^ Cg)) :=
        (ENNReal.ofReal_add (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _))
          (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (arith_bound hCP0 hCg0 hx hb2 hb1)

/-- `sup_{f ∈ S} |J(B - B')_f| ≤ S_J |B - B'|` for bounded `B`, `B'`. -/
theorem fieldSup_act_le {J : Kern} {b : ℕ} {c CJ : ℝ} (hJ : Lib.Resolvent.KDecay J b c CJ) (hb : 1 ≤ b)
    (hc : 0 < c) (hCJ : 0 ≤ CJ) {B B' : Field ℤ (Lie N)} {M : ℝ} (hB : ∀ g, ‖B g‖ ≤ M)
    (hB' : ∀ g, ‖B' g‖ ≤ M) (S : Set (Link ℤ)) :
    fieldSup (J.act B - J.act B') S ≤
      ENNReal.ofReal (Lib.Series.bigB c CJ 0).toReal * fieldSup (B - B') Set.univ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hB (default : Link ℤ))
  have hrow : ∀ {A : Field ℤ (Lie N)}, (∀ g, ‖A g‖ ≤ M) → ∀ f, Summable fun g => J f g • A g :=
    fun {A} hA f => Lib.Resolvent.summable_row_poly (e0 := f) (D0 := 0) hJ hb hc hCJ hM le_rfl
      (fun g => by rw [Real.rpow_zero, mul_one]; exact hA g) f
  have hfin : fieldSup (B - B') Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fieldSup_le_ofReal (x := M + M) Set.univ fun g => (norm_sub_le (B g) (B' g)).trans
      (add_le_add (hB g) (hB' g)))
  have hpt : ∀ g, ‖(B - B') g‖ ≤ (fieldSup (B - B') Set.univ).toReal := fun g => by
    have h : ‖(B - B') g‖ₑ ≤ fieldSup (B - B') Set.univ :=
      le_iSup₂ (f := fun g (_ : g ∈ Set.univ) => (‖(B - B') g‖₊ : ℝ≥0∞)) g (Set.mem_univ g)
    rw [← toReal_enorm]
    exact ENNReal.toReal_mono hfin h
  rw [act_sub J (hrow hB) (hrow hB')]
  refine (fieldSup_le_ofReal S fun g => Lib.Resolvent.norm_act_le hJ hb hc hCJ hpt g).trans_eq ?_
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

theorem arith4 {CO Ka Kb Kc CP CL SJ Cw sR xa xb xc ya yb : ℝ} (hCO : 0 ≤ CO) (hKa : 0 ≤ Ka)
    (hKb : 0 ≤ Kb) (hKc : 0 ≤ Kc) (hCP : 0 ≤ CP) (hCL : 0 ≤ CL) (hSJ : 0 ≤ SJ) (hCw : 0 ≤ Cw)
    (hsR : 0 ≤ sR) (hya : 0 ≤ ya) (hyb : 0 ≤ yb) (hxa : xa ≤ Ka * ya) (hxb : xb ≤ Kb * yb)
    (hxc : xc ≤ Kc * ya) :
    2 * CO * xa + CP * (CL * xb * (SJ * sR) + Cw * xc) ≤
      (2 * CO * Ka + CP * CL * Kb * SJ + CP * Cw * Kc) * yb * sR +
        (2 * CO * Ka + CP * CL * Kb * SJ + CP * Cw * Kc) * ya := by
  have t1 := mul_le_mul_of_nonneg_left hxa (by positivity : (0 : ℝ) ≤ 2 * CO)
  have t2 := mul_le_mul_of_nonneg_left hxb (by positivity : (0 : ℝ) ≤ CP * CL * SJ * sR)
  have t3 := mul_le_mul_of_nonneg_left hxc (by positivity : (0 : ℝ) ≤ CP * Cw)
  have e1 : 0 ≤ (2 * CO * Ka + CP * Cw * Kc) * yb * sR := by positivity
  have e2 : 0 ≤ CP * CL * Kb * SJ * ya := by positivity
  nlinarith

/-- The pulled back difference of the expectations at level `k` (x.pullback, l.smoothing). -/
theorem pull_lip {u cdec Cdec : ℝ} {C2 C3 : ℝ → ℝ → ℝ} {Dt : ContractionData K u cdec Cdec C2 C3}
    {k : ℕ} (hk : k < Dt.M) {c CU CL Cw CP D ε₁ : ℝ} (hc : 0 < c) (hCU : 0 ≤ CU)
    (hJ : Lib.Resolvent.KDecay (Jseq K.params k) K.b c CU) (hCL0 : 0 ≤ CL) (hCw0 : 0 ≤ Cw) (hCP0 : 0 ≤ CP)
    (hCP : ∀ (d : (Fin 3 → Link ℤ) → (Fin 3 → Lie N) → ℝ) (e : Link ℤ),
      coefRowNorm (l' := 2) (Lib.OneStep.pullC (Jseq K.params k) d) e D ≤
        ENNReal.ofReal CP * ⨆ f : Link ℤ, coefRowNorm (l' := 2) d f D)
    (hCw : ∀ (f : Link ℤ) (A A' : Field ℤ (Lie N)), (∀ g, inTree K.b g → A g = A' g) →
      (∀ g, ‖A g‖ ≤ (Lib.Series.bigB c CU 0).toReal * Real.log (Dt.βs k) ^ D) →
      (∀ g, ‖A' g‖ ≤ (Lib.Series.bigB c CU 0).toReal * Real.log (Dt.βs k) ^ D) →
      coefRowNorm (l' := 2) (fun es Xs =>
          (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK A es Xs -
            (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK A' es Xs) f D ≤
        ENNReal.ofReal (CL * Dt.βs k ^ (-u + ε₁)) * fieldSup (A - A') (nearLinks (Dt.βs k) f) +
          ENNReal.ofReal (Cw * Dt.βs k ^ (-(u + 1 / 2))))
    {B B' : Field ℤ (Lie N)} (hB : ∀ f, ‖B f‖ ≤ Real.log (Dt.βs k) ^ D)
    (hB' : ∀ f, ‖B' f‖ ≤ Real.log (Dt.βs k) ^ D) (e : Link ℤ)
    (hfin : fieldSup (B - B') Set.univ ≠ ⊤) :
    coefRowNorm (l' := 2) (Lib.OneStep.pullC (Jseq K.params k) (fun es Xs =>
      (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B) es Xs -
        (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B') es Xs)) e D ≤
      ENNReal.ofReal (CP * (CL * Dt.βs k ^ (-u + ε₁) *
        ((Lib.Series.bigB c CU 0).toReal * (fieldSup (B - B') Set.univ).toReal) +
          Cw * Dt.βs k ^ (-(u + 1 / 2)))) := by
  have hβ0 : (0 : ℝ) ≤ Dt.βs k := by linarith [Dt.hyp.three_le k hk.le]
  refine (hCP _ e).trans ?_
  rw [ENNReal.ofReal_mul hCP0]
  refine mul_le_mul_right (iSup_le fun f => ?_) _
  have hT : ∀ g, inTree K.b g → (Jseq K.params k).act B g = (Jseq K.params k).act B' g :=
    fun g hg => by rw [Lib.Resolvent.act_jseq_tree K.params k _ hg, Lib.Resolvent.act_jseq_tree K.params k _ hg]
  refine (hCw f _ _ hT (Lib.Resolvent.norm_act_le hJ one_le_b hc hCU hB) (Lib.Resolvent.norm_act_le hJ one_le_b hc hCU hB')).trans ?_
  have hfs := fieldSup_act_le hJ one_le_b hc hCU hB hB' (nearLinks (Dt.βs k) f)
  have h1 : 0 ≤ CL * Dt.βs k ^ (-u + ε₁) := mul_nonneg hCL0 (Real.rpow_nonneg hβ0 _)
  rw [ENNReal.ofReal_add (mul_nonneg h1 (by positivity)) (mul_nonneg hCw0 (Real.rpow_nonneg hβ0 _)),
    ENNReal.ofReal_mul h1, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  exact add_le_add (mul_le_mul_right hfs _) le_rfl

/-- (ii) at a level `k + 1 ≤ M`. -/
theorem lip_succ (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF)
    (u cdec Cdec : ℝ) (C2 C3 : ℝ → ℝ → ℝ) {D : ℝ} (hD : 1 ≤ D) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hu : 0 ≤ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Dt : ContractionData K u cdec Cdec C2 C3), ∀ k < Dt.M,
      ∀ (e : Link ℤ) (B B' : Field ℤ (Lie N)), (∀ f, ‖B f‖ ≤ Real.log (Dt.βs (k + 1)) ^ D) →
        (∀ f, ‖B' f‖ ≤ Real.log (Dt.βs (k + 1)) ^ D) →
          coefRowNorm (l' := 2) (fun es Xs => (Dt.R (k + 1)).deriv B es Xs -
            (Dt.R (k + 1)).deriv B' es Xs) e D ≤
            ENNReal.ofReal (C * Dt.βs (k + 1) ^ (-u + ε₁)) * fieldSup (B - B') Set.univ +
              ENNReal.ofReal (C * Dt.βs (k + 1) ^ (-(u + 1 / 2) + ε₁)) := by
  obtain ⟨c, CU, hc, hCU, hJ, hJ0⟩ := Lib.Resolvent.unif hU
  obtain ⟨CO, hCO⟩ := order hloc hsm hP hU hset u cdec Cdec C2 C3 D hD ε₁ hε₁
  obtain ⟨CP, hCP0, hCP⟩ := Lib.Misc.pull_le_sup hP (D := D) (by linarith) hc hCU.le hJ hJ0
  obtain ⟨CL, hCL0, hCLw⟩ := gauss_lip hsm u cdec Cdec C2 C3 hD hε₁ (Lib.Series.bigB c CU 0).toReal
  obtain ⟨Cw, hCw0, hCw⟩ := hCLw (u + 1 / 2) (by linarith)
  refine ⟨2 * max CO 0 * max 1 (Lib.Laplace.Kβ K ^ (-(u + 1 / 2) + ε₁)) + CP * CL * max 1 (Lib.Laplace.Kβ K ^ (-u + ε₁)) * (Lib.Series.bigB c CU 0).toReal +
    CP * Cw * max 1 (Lib.Laplace.Kβ K ^ (-(u + 1 / 2))), by positivity, fun Dt k hk e B B' hB hB' => ?_⟩
  have hβ3 := Dt.hyp.three_le k hk.le
  have hβ3' := Dt.hyp.three_le (k + 1) (Nat.succ_le_of_lt hk)
  have hβ1 : (1 : ℝ) ≤ Dt.βs (k + 1) := by linarith
  have hlog : Real.log (Dt.βs (k + 1)) ^ D ≤ Real.log (Dt.βs k) ^ D :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith)) (Lib.Misc.log_succ_le Dt hk) (by linarith)
  have hBk : ∀ f, ‖B f‖ ≤ Real.log (Dt.βs k) ^ D := fun f => (hB f).trans hlog
  have hBk' : ∀ f, ‖B' f‖ ≤ Real.log (Dt.βs k) ^ D := fun f => (hB' f).trans hlog
  have hX1 := hCO Dt k hk e B (Lib.Resolvent.weightedSup_le_of_bdd hBk e (by linarith))
  have hX2 := hCO Dt k hk e B' (Lib.Resolvent.weightedSup_le_of_bdd hBk' e (by linarith))
  obtain ⟨Ω₀, _, P, Z, hPr, hZ, -⟩ := hset k
  have hsplit := xi_split K.params k (Dt.R k) (Dt.R (k + 1)) hZ (Dt.hyp.decay k hk.le)
    (Lib.Series.bigB_ne_top hc CU 0) (fun e => Lib.Resolvent.col_sum_le (hJ k) hc hCU.le e) B B'
  have hfin : fieldSup (B - B') Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fieldSup_le_ofReal (x := Real.log (Dt.βs k) ^ D + Real.log (Dt.βs k) ^ D) Set.univ fun g =>
      (norm_sub_le (B g) (B' g)).trans (add_le_add (hBk g) (hBk' g)))
  have hpull := pull_lip hk hc hCU.le (hJ k) hCL0 hCw0 hCP0 (hCP k) (hCw Dt k hk) hBk hBk' e hfin
  refine (Lib.Gaussian.coefRowNorm_le_add3 (d1 := XiDeriv K.params k (Dt.R k) (Dt.R (k + 1)) B)
    (d2 := XiDeriv K.params k (Dt.R k) (Dt.R (k + 1)) B')
    (d3 := Lib.OneStep.pullC (Jseq K.params k) (fun es Xs =>
      (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B) es Xs -
        (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B') es Xs))
    (a1 := 1) (a2 := 1) (a3 := 1) e D fun es as => ?_).trans ?_
  · have h := hsplit (Fin.cons e es) (Lib.Gaussian.bas as)
    have h' : (Dt.R (k + 1)).deriv B (Fin.cons e es) (Lib.Gaussian.bas as) -
        (Dt.R (k + 1)).deriv B' (Fin.cons e es) (Lib.Gaussian.bas as) =
        XiDeriv K.params k (Dt.R k) (Dt.R (k + 1)) B (Fin.cons e es) (Lib.Gaussian.bas as) -
          XiDeriv K.params k (Dt.R k) (Dt.R (k + 1)) B' (Fin.cons e es) (Lib.Gaussian.bas as) +
          Lib.OneStep.pullC (Jseq K.params k) (fun es Xs =>
            (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B) es Xs -
              (Dt.R k).gaussDeriv (Gseq K.params k) Kern.idK ((Jseq K.params k).act B') es Xs)
            (Fin.cons e es) (Lib.Gaussian.bas as) := by linarith
    simp only [one_mul]
    rw [h']
    exact (enorm_add_le _ _).trans (add_le_add enorm_sub_le le_rfl)
  simp only [one_mul]
  have hβk : (0 : ℝ) ≤ Dt.βs k := by linarith
  have hxa : 0 ≤ max CO 0 * Dt.βs k ^ (-(u + 1 / 2) + ε₁) :=
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hβk _)
  have hX : ∀ x, x ≤ ENNReal.ofReal (CO * Dt.βs k ^ (-(u + 1 / 2) + ε₁)) →
      x ≤ ENNReal.ofReal (max CO 0 * Dt.βs k ^ (-(u + 1 / 2) + ε₁)) := fun x hx =>
    hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hβk _)))
  have hpR : 0 ≤ CP * (CL * Dt.βs k ^ (-u + ε₁) *
      ((Lib.Series.bigB c CU 0).toReal * (fieldSup (B - B') Set.univ).toReal) +
        Cw * Dt.βs k ^ (-(u + 1 / 2))) := by positivity
  have hC : 0 ≤ 2 * max CO 0 * max 1 (Lib.Laplace.Kβ K ^ (-(u + 1 / 2) + ε₁)) +
      CP * CL * max 1 (Lib.Laplace.Kβ K ^ (-u + ε₁)) * (Lib.Series.bigB c CU 0).toReal +
        CP * Cw * max 1 (Lib.Laplace.Kβ K ^ (-(u + 1 / 2))) := by positivity
  have hya : 0 ≤ Dt.βs (k + 1) ^ (-(u + 1 / 2) + ε₁) := Real.rpow_nonneg (by linarith) _
  have hyb : 0 ≤ Dt.βs (k + 1) ^ (-u + ε₁) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ ENNReal.ofReal (max CO 0 * Dt.βs k ^ (-(u + 1 / 2) + ε₁)) +
        ENNReal.ofReal (max CO 0 * Dt.βs k ^ (-(u + 1 / 2) + ε₁)) +
        ENNReal.ofReal (CP * (CL * Dt.βs k ^ (-u + ε₁) *
          ((Lib.Series.bigB c CU 0).toReal * (fieldSup (B - B') Set.univ).toReal) +
            Cw * Dt.βs k ^ (-(u + 1 / 2)))) := add_le_add (add_le_add (hX _ hX1) (hX _ hX2)) hpull
    _ = ENNReal.ofReal (2 * max CO 0 * Dt.βs k ^ (-(u + 1 / 2) + ε₁) +
        CP * (CL * Dt.βs k ^ (-u + ε₁) *
          ((Lib.Series.bigB c CU 0).toReal * (fieldSup (B - B') Set.univ).toReal) +
            Cw * Dt.βs k ^ (-(u + 1 / 2)))) := by
        rw [← ENNReal.ofReal_add hxa hxa, ← ENNReal.ofReal_add (add_nonneg hxa hxa) hpR]
        congr 1
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (arith4 (le_max_right _ _) (by positivity) (by positivity)
        (by positivity) hCP0 hCL0 ENNReal.toReal_nonneg hCw0 ENNReal.toReal_nonneg hya hyb
        (Lib.Laplace.beta_rpow_cmp Dt hk _).1 (Lib.Laplace.beta_rpow_cmp Dt hk _).1 ((Lib.Laplace.beta_rpow_cmp Dt hk _).1.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith))
            (by positivity))))
    _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC hyb) ENNReal.toReal_nonneg) (mul_nonneg hC hya),
          ENNReal.ofReal_mul (mul_nonneg hC hyb), ENNReal.ofReal_toReal hfin]

/-- **l.thirdstep (ii)**. -/
theorem lipschitz (hloc : _root_.YMFlow.M2.Localisation.Stmt N ε K)
    (hsm : _root_.YMFlow.M2.Smoothing.Stmt N ε K) (hP : _root_.YMFlow.M2.Pullback.Stmt N ε K)
    (hU : _root_.YMFlow.Uniform.Stmt N ε K) {CF : ℝ} (hset : Lib.Misc.Setup K CF) :
    _root_.YMFlow.M2.ThirdStep.Lipschitz N ε K := by
  intro u cdec Cdec C2 C3 D hD ε₁ hε₁
  by_cases hu : 0 ≤ u
  swap
  · exact ⟨0, fun Dt => absurd Dt.hyp.u_nonneg hu⟩
  obtain ⟨C, -, hC⟩ := lip_succ hloc hsm hP hU hset u cdec Cdec C2 C3 hD hε₁ hu
  refine ⟨C, fun Dt m hm e B B' hB hB' => ?_⟩
  rcases m with _ | k
  · refine (Lib.Gaussian.coefRowNorm_le_smul (d1 := fun es Xs => (Dt.R 0).deriv B es Xs) (a := 0) e D
      fun es as => ?_).trans ?_
    · rw [Dt.hyp.zero 2 B _ _ (by norm_num), Dt.hyp.zero 2 B' _ _ (by norm_num), sub_zero, enorm_zero]
      exact zero_le
    · rw [zero_mul]
      exact zero_le
  · exact hC Dt k hm e B B' hB hB'

end YMFlow.M2.Proofs.ThirdStep
