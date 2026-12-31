module

public import YMFlow.M2.Proofs.ScalingAll.Pullback
public import YMFlow.M2.Proofs.ScalingAll.JFam
import YMFlow.Lib.Misc.Misc12
public import YMFlow.Lib.Resolvent.Resolvent02

/-!
# l.scaling (iv)

Fluctuation (v) on the class of KmAll and the rate `‖K_m - K_∞‖_ν ≤ Cb^{-m}` give the kernel bound; the form
`J_m^*F - J_∞^*F` is majorised by the telescoping sum of pullbacks with `J_m - J_∞` in one slot
(`prod_sub_le`), and `wnorm_le_of_major` at the scale `b` bounds its norm.
-/

public section

noncomputable section

open scoped ENNReal

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

attribute [local instance] Lib.Resolvent.normSMulCML

/-- The fibres of a form are bounded by its norm. -/
theorem fiber_le_wnorm {N l : ℕ} (F : Form N l) {ν : ℝ} (hν : 0 ≤ ν) (i : Fin l) (e : Link ℤ) :
    ∑' x : {es : Fin l → Link ℤ // es i = e}, (‖F x.1‖₊ : ℝ≥0∞) ≤ F.wnorm ν := by
  refine le_trans ?_ (le_trans (le_iSup (fun i => ∑' es : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) i)
      (le_iSup (fun e => ⨆ i : Fin l, ∑' es : {es : Fin l → Link ℤ // es i = e},
      ENNReal.ofReal (Real.exp (ν * tupleDiam es.1)) * (‖F es.1‖₊ : ℝ≥0∞)) e))
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc (‖F x.1‖₊ : ℝ≥0∞) = 1 * ‖F x.1‖₊ := (one_mul _).symm
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))

/-- The single steps and their differences, at the scale `b` in the form `C e^{-cρ}`. -/
theorem exp_pdist_eq_rho (b : ℕ) (hb : 1 ≤ b) (c : ℝ) (e f : Link ℤ) :
    Real.exp (-(c * (pdist e.1 (coarseZ b f.1) : ℝ))) = Real.exp (-((c * b) * rho b e f)) := by
  have hb0 : (b : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  unfold rho; congr 1; field_simp

/-- The bound of `wk_row_le`, `wk_col_le` is finite. -/
theorem Rb_ne_top (L : ℕ) {c C : ℝ} (hc : 0 < c) :
    ENNReal.ofReal C * (ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2)))) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (by simp) (Texp_ne_top (by positivity)))))

/-- AbsConv for a kernel `C e^{-cρ}` at the scale `L` and a form of finite norm. -/
theorem absConv_decay {N l : ℕ} (hl : 1 ≤ l) (L : ℕ) (hL : 1 ≤ L) {c C ν : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (hν : 0 ≤ ν) (J : Kern) (hK : ∀ e f, |J e f| ≤ C * Real.exp (-(c * rho L e f))) (F : Form N l)
    (hF : F.wnorm ν ≠ ⊤) : YMFlow.M2.ScalingAll.AbsConv J F := by
  refine absConv_of J F ⟨0, hl⟩ (ENNReal.ofReal C) (F.wnorm ν) (fun e f => ?_) ENNReal.ofReal_ne_top
    (fun f => ?_) (fun e => fiber_le_wnorm F hν _ e) hF
  · refine ENNReal.ofReal_le_ofReal ((hK e f).trans ?_)
    have : Real.exp (-(c * rho L e f)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hc.le (rho_nonneg _ _ _)
    nlinarith
  · have h := wk_col_le L hL (ν := 0) (by linarith) hc.le hC J hK f
    refine ne_top_of_le_ne_top (Rb_ne_top L hc) ((le_of_eq (tsum_congr fun e => ?_)).trans h)
    simp [wk]

/-- The kernels `J_m`, `J_∞` and their difference (Fluctuation (i), (v); KmAll (iv)). -/
theorem jdiff {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : YMFlow.M2.KmAll.Stmt N ε K)
    (hFl : YMFlow.Fluctuation.Stmt N ε K) :
    ∃ c C0 C1 : ℝ, 0 < c ∧ 0 < C0 ∧ 0 < C1 ∧ ∀ Kinf : Kern, IsKinf K.params Kinf → ∀ m : ℕ,
      (∀ e f, |Jseq K.params m e f| ≤ C0 * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ)))) ∧
      (∀ e f, |Jinf K.params Kinf e f| ≤ C0 * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ)))) ∧
      ∀ e f, |Jseq K.params m e f - Jinf K.params Kinf e f| ≤
        C1 * ((K.params.b : ℝ)⁻¹) ^ m * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) := by
  obtain ⟨-, -, ck, νk, Ck, hck, hck1, hνk, hCk, hm, -, ⟨G, hG⟩, hinf⟩ := hKm
  obtain ⟨c, C, hc, hB⟩ := hFl ck νk hck hck1 hνk
  set C0 : ℝ := max C 1 with hC0
  have hC01 : 1 ≤ C0 := le_max_right _ _
  refine ⟨c, C0, C0 * Ck, hc, by linarith, by positivity, fun Kinf hK m => ?_⟩
  have hcl : InClass ck νk (Kseq K.params m) := by simpa using ((hm m 0).1).2.1
  have hcli : InClass ck νk Kinf := ((hinf Kinf G hK hG).1).2.1
  have hrate := ((hinf Kinf G hK hG).2.2 m).1
  have dec : ∀ (Kf : Kern), InClass ck νk Kf → ∀ e f,
      |Kf.jmap K.params e f| ≤ C0 * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) :=
    fun Kf hKf e f => ((hB Kf hKf).1.2.2.2.2.1 e f).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine ⟨dec _ hcl, dec _ hcli, fun e f => ?_⟩
  have h5 := ((hB _ hcl).2.2.2.2.1 Kinf hcli).2.1 e f
  have h6 : ENNReal.ofReal |Jseq K.params m e f - Jinf K.params Kinf e f| ≤
      ENNReal.ofReal (C0 * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ)))) *
        ENNReal.ofReal (Ck * ((K.b : ℝ)⁻¹) ^ m) := by
    refine h5.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hrate)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  rw [← ENNReal.ofReal_mul (by positivity)] at h6
  have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
  calc |Jseq K.params m e f - Jinf K.params Kinf e f|
      ≤ C0 * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) * (Ck * ((K.b : ℝ)⁻¹) ^ m) := h7
    _ = C0 * Ck * ((K.params.b : ℝ)⁻¹) ^ m * Real.exp (-(c * (pdist e.1 (coarseZ K.params.b f.1) : ℝ))) := by
        simp only [Construction.params]; ring

/-- The majorant of `J^*F - J'^*F` by pullbacks with `J - J'` in one slot. -/
theorem pull_sub_major {N l : ℕ} {J J' : Kern} {F : Form N l} (hA : M2.ScalingAll.AbsConv J F)
    (hA' : M2.ScalingAll.AbsConv J' F) (fs : Fin l → Link ℤ) :
    (‖(formPullK J F - formPullK J' F) fs‖₊ : ℝ≥0∞) ≤
      ∑ s ∈ Finset.univ, ∑' es, (∏ t, ENNReal.ofReal |(if t = s then J - J' else
        (fun e f => max |J e f| |J' e f| : Kern)) (es t) (fs t)|) * ‖F es‖₊ := by
  classical
  have hs1 : Summable fun es : Fin l → Link ℤ => (∏ s, J (es s) (fs s)) • F es :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (hA fs)
  have hs2 : Summable fun es : Fin l → Link ℤ => (∏ s, J' (es s) (fs s)) • F es :=
    Summable.of_norm (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) (hA' fs)
  have e1 : (formPullK J F - formPullK J' F) fs =
      ∑' es, ((∏ s, J (es s) (fs s)) - ∏ s, J' (es s) (fs s)) • F es := by
    simp only [Pi.sub_apply, formPullK]
    rw [← hs1.tsum_sub hs2]
    exact tsum_congr fun es => (sub_smul _ _ _).symm
  rw [e1]
  refine (Lib.Resolvent.nnnorm_tsum_le (E := ContinuousMultilinearMap ℝ (fun _ : Fin l => Lie N) ℝ) _).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun es => ?_
  rw [nnnorm_smul_form, ← Finset.sum_mul]
  refine mul_le_mul_left ?_ _
  refine (ENNReal.ofReal_le_ofReal (prod_sub_le Finset.univ _ _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun s _ => Finset.prod_nonneg fun t _ => by
    split_ifs <;> positivity)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => by split_ifs <;> positivity)]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : t = s
  · simp [h]
  · simp only [h, if_false]
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]

/-- `‖J^*F - J'^*F‖_ν` for two kernels with the decay `C₀e^{-cρ}` and a difference `C₁e^{-cρ}`. -/
theorem wnorm_pull_sub_le {N l : ℕ} (hl : 1 ≤ l) (L : ℕ) (hL : 1 ≤ L) {ν c C0 C1 : ℝ} (hν0 : 0 ≤ ν)
    (hν : ν ≤ c / 2) (hc : 0 < c) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (J J' : Kern)
    (hJ : ∀ e f, |J e f| ≤ C0 * Real.exp (-(c * rho L e f)))
    (hJ' : ∀ e f, |J' e f| ≤ C0 * Real.exp (-(c * rho L e f)))
    (hD : ∀ e f, |J e f - J' e f| ≤ C1 * Real.exp (-(c * rho L e f)))
    (F : Form N l) (hF : F.wnorm ν ≠ ⊤) :
    (formPullK J F - formPullK J' F).wnorm ν ≤
      ((l : ℝ≥0∞) * ((ENNReal.ofReal C1 * (ENNReal.ofReal (Real.exp (c / 2)) *
        (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2))))) * (ENNReal.ofReal C0 * (ENNReal.ofReal (Real.exp (c / 2)) *
        (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2))))) ^ (l - 1))) * F.wnorm ν := by
  classical
  set R : ℝ≥0∞ := ENNReal.ofReal (Real.exp (c / 2)) * (4 * ((L ^ 4 : ℝ≥0∞) * Texp (c / 2))) with hR
  have hA := absConv_decay hl L hL hc hC0 hν0 J hJ F hF
  have hA' := absConv_decay hl L hL hc hC0 hν0 J' hJ' F hF
  set Jm : Kern := fun e f => max |J e f| |J' e f| with hJm
  have hJm' : ∀ e f, |Jm e f| ≤ C0 * Real.exp (-(c * rho L e f)) := fun e f => by
    simp only [hJm]
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
    exact max_le (hJ e f) (hJ' e f)
  set Ks : Fin l → Fin l → Kern := fun s t => if t = s then J - J' else Jm with hKs
  set B : Fin l → Fin l → ℝ≥0∞ := fun s t =>
    if t = s then ENNReal.ofReal C1 * R else ENNReal.ofReal C0 * R with hB
  have hdec : ∀ s t, ∃ C, 0 ≤ C ∧ (∀ e f, |Ks s t e f| ≤ C * Real.exp (-(c * rho L e f))) ∧
      B s t = ENNReal.ofReal C * R := by
    intro s t
    by_cases h : t = s
    · exact ⟨C1, hC1, fun e f => by simpa [hKs, h] using hD e f, by simp [hB, h]⟩
    · exact ⟨C0, hC0, fun e f => by simpa [hKs, h] using hJm' e f, by simp [hB, h]⟩
  have hrow : ∀ s t e, ∑' f, wk L ν (Ks s t) e f ≤ B s t := fun s t e => by
    obtain ⟨C, hC, hK, hBe⟩ := hdec s t
    rw [hBe]; exact wk_row_le L hL hν hc.le hC _ hK e
  have hcol : ∀ s t f, ∑' e, wk L ν (Ks s t) e f ≤ B s t := fun s t f => by
    obtain ⟨C, hC, hK, hBe⟩ := hdec s t
    rw [hBe]; exact wk_col_le L hL hν hc.le hC _ hK f
  have hG := pull_sub_major hA hA'
  refine (wnorm_le_of_major L hL hν0 Finset.univ Ks B hrow hcol F _ hG).trans (le_of_eq ?_)
  congr 1
  simp only [hB]
  simp_rw [Lib.Misc.prod_ite_slot]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The constant of `wnorm_pull_sub_le` as a real number. -/
theorem const_le {l : ℕ} (X C0 : ℝ) (hX : 0 ≤ X) (hC0 : 0 ≤ C0) (R : ℝ≥0∞) (hR : R ≠ ⊤) :
    (l : ℝ≥0∞) * ((ENNReal.ofReal X * R) * (ENNReal.ofReal C0 * R) ^ (l - 1)) ≤
      ENNReal.ofReal (l * (X * (R.toReal + 1) * (C0 * (R.toReal + 1)) ^ (l - 1))) := by
  have hR1 : R ≤ ENNReal.ofReal (R.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hR]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
  have h0 : 0 ≤ R.toReal + 1 := by positivity
  calc (l : ℝ≥0∞) * ((ENNReal.ofReal X * R) * (ENNReal.ofReal C0 * R) ^ (l - 1))
      ≤ (l : ℝ≥0∞) * ((ENNReal.ofReal X * ENNReal.ofReal (R.toReal + 1)) *
          (ENNReal.ofReal C0 * ENNReal.ofReal (R.toReal + 1)) ^ (l - 1)) := by gcongr
    _ = _ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hX, ENNReal.ofReal_pow (by positivity),
          ENNReal.ofReal_mul hC0]

/-- **l.scaling (iv)**. -/
theorem part4 {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : YMFlow.M2.KmAll.Stmt N ε K)
    (hFl : YMFlow.Fluctuation.Stmt N ε K) : YMFlow.M2.ScalingAll.PartIV N K.params := by
  intro l hl ν hν
  obtain ⟨c, C0, C1, hc, hC0, hC1, hJ⟩ := jdiff hKm hFl
  have hb : 1 ≤ K.params.b := by have := K.three_le_b; show 1 ≤ K.b; omega
  have hb0 : (0 : ℝ) < K.params.b := by exact_mod_cast hb
  set cρ : ℝ := c * K.params.b with hcρ
  have hcρ0 : 0 < cρ := by positivity
  set ν' : ℝ := min ν (cρ / 2) with hν'
  have hν'0 : 0 < ν' := lt_min hν (by positivity)
  set R : ℝ≥0∞ := ENNReal.ofReal (Real.exp (cρ / 2)) *
    (4 * (((K.params.b : ℕ) : ℝ≥0∞) ^ 4 * Texp (cρ / 2))) with hR
  have hRt : R ≠ ⊤ := by
    have := Rb_ne_top K.params.b (C := 1) hcρ0
    rw [ENNReal.ofReal_one, one_mul] at this
    exact this
  set C' : ℝ := l * (C1 * (R.toReal + 1) * (C0 * (R.toReal + 1)) ^ (l - 1)) with hC'
  set C : ℝ := max C1 C' with hC
  refine ⟨c, ν', C, hc, hν'0, lt_of_lt_of_le hC1 (le_max_left _ _), fun Kinf hK m =>
    ⟨fun e f => ((hJ Kinf hK m).2.2 e f).trans ?_, fun F hF => ?_⟩⟩
  · gcongr; exact le_max_left _ _
  obtain ⟨h1, h2, h3⟩ := hJ Kinf hK m
  have r1 : ∀ e f, |Jseq K.params m e f| ≤ C0 * Real.exp (-(cρ * rho K.params.b e f)) :=
    fun e f => by rw [← exp_pdist_eq_rho _ hb]; exact h1 e f
  have r2 : ∀ e f, |Jinf K.params Kinf e f| ≤ C0 * Real.exp (-(cρ * rho K.params.b e f)) :=
    fun e f => by rw [← exp_pdist_eq_rho _ hb]; exact h2 e f
  have r3 : ∀ e f, |Jseq K.params m e f - Jinf K.params Kinf e f| ≤
      (C1 * ((K.params.b : ℝ)⁻¹) ^ m) * Real.exp (-(cρ * rho K.params.b e f)) :=
    fun e f => by rw [← exp_pdist_eq_rho _ hb]; exact h3 e f
  refine ⟨absConv_decay hl K.params.b hb hcρ0 hC0.le hν.le _ r1 F hF,
    absConv_decay hl K.params.b hb hcρ0 hC0.le hν.le _ r2 F hF, ?_⟩
  have hF' : F.wnorm ν' ≠ ⊤ := ne_top_of_le_ne_top hF (wnorm_mono F (min_le_left _ _))
  refine (wnorm_pull_sub_le hl K.params.b hb hν'0.le (min_le_right _ _) hcρ0 hC0.le (by positivity) _ _
    r1 r2 r3 F hF').trans ?_
  refine mul_le_mul' ((const_le _ C0 (by positivity) hC0.le R hRt).trans
    (ENNReal.ofReal_le_ofReal ?_)) (wnorm_mono F (min_le_left _ _))
  calc (l : ℝ) * (C1 * ((K.params.b : ℝ)⁻¹) ^ m * (R.toReal + 1) * (C0 * (R.toReal + 1)) ^ (l - 1))
      = C' * ((K.params.b : ℝ)⁻¹) ^ m := by rw [hC']; ring
    _ ≤ C * ((K.params.b : ℝ)⁻¹) ^ m := by gcongr; exact le_max_right _ _

end YMFlow.M2.Proofs.ScalingAll
