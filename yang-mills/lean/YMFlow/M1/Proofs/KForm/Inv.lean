module

public import YMFlow.M1.Proofs.KForm.Scalar

/-!
# Invariances and norm of the scalar part (Statement 6.1)

Translation invariance, the symmetries of `ℤ⁴`, symmetry, and the weighted norm of `diagK F` come from
those of the form `F` (note:1310, "invariant under translations by the form of the sum, and under the
symmetries of `ℤ⁴` by Statement 2.16(b)").
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M1.KForm

variable {N : ℕ}

theorem diagK_transInv {F : Form N 2} (h : F.TransInv) : (diagK F).TransInv := by
  intro v e e'
  have : (fun i : Fin 2 => (((![e, e'] : Fin 2 → Link ℤ) i).1 + v, ((![e, e'] : Fin 2 → Link ℤ) i).2)) =
      ![(e.1 + v, e.2), (e'.1 + v, e'.2)] := by
    funext i; fin_cases i <;> rfl
  have h2 := h v ![e, e']
  rw [this] at h2
  simp only [diagK, h2]

theorem diagK_isSymm {F : Form N 2}
    (h : ∀ (e e' : Link ℤ) (X X' : Lie N), F ![e', e] ![X', X] = F ![e, e'] ![X, X']) :
    (diagK F).IsSymm := by
  intro e e'
  simp only [diagK, h e e']

theorem diagK_pull (σ : PointSym) (F : Form N 2) : diagK (F.pull σ) = Kern.pull σ (diagK F) := by
  funext e e'
  have : ∀ (e e' : Link ℤ) (X Y : Lie N), (F.pull σ) ![e, e'] ![X, Y] =
      (σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e' *
        F ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] ![X, Y] := by
    intro e e' X Y
    have h1 : (fun i : Fin 2 => ((σ.toSym : Sym ℤ).applyLink ((![e, e'] : Fin 2 → Link ℤ) i)).1) =
        ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] := by
      funext i; fin_cases i <;> rfl
    simp only [Form.pull, smul_apply, smul_eq_mul, Fin.prod_univ_two, h1]
    rfl
  simp only [diagK, Kern.pull, this, ← Finset.mul_sum]
  ring

theorem diagK_symInv {F : Form N 2} (h : F.SymInv) : (diagK F).SymInv := by
  intro σ
  rw [← diagK_pull, h σ]

theorem abs_diagK_le (F : Form N 2) (e e' : Link ℤ) : |diagK F e e'| ≤ ‖F ![e, e']‖ := by
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · simp only [diagK, h0, Nat.cast_zero, inv_zero, zero_mul, abs_zero]
    exact ContinuousMultilinearMap.opNorm_nonneg _
  · have hpos : (0 : ℝ) < Module.finrank ℝ (Lie N) := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
    have hb : ∀ a, |F ![e, e'] ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]| ≤
        ‖F ![e, e']‖ := by
      intro a
      have := (F ![e, e']).le_opNorm ![stdOrthonormalBasis ℝ (Lie N) a, stdOrthonormalBasis ℝ (Lie N) a]
      simpa [Fin.prod_univ_two, OrthonormalBasis.norm_eq_one] using this
    unfold diagK
    rw [abs_mul, abs_inv, abs_of_pos hpos]
    calc _ ≤ (Module.finrank ℝ (Lie N) : ℝ)⁻¹ * ∑ _a : Fin (Module.finrank ℝ (Lie N)), ‖F ![e, e']‖ := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => hb a)
      _ = ‖F ![e, e']‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

theorem coe_nnnorm_diagK_le (F : Form N 2) (e e' : Link ℤ) :
    (‖diagK F e e'‖₊ : ℝ≥0∞) ≤ ‖F ![e, e']‖₊ := by
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa using abs_diagK_le F e e'

theorem ldist_le_tupleDiam (es : Fin 2 → Link ℤ) : ldist (es 0) (es 1) ≤ tupleDiam es := by
  unfold tupleDiam
  exact Finset.le_sup (f := fun st : Fin 2 × Fin 2 => ldist (es st.1) (es st.2))
    (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))

/-- `Kern.wnorm` of the scalar part is at most `Form.wnorm` of the form. -/
theorem wnorm_diagK_le {ν : ℝ} (hν : 0 ≤ ν) (F : Form N 2) : (diagK F).wnorm ν ≤ F.wnorm ν := by
  unfold Kern.wnorm Form.wnorm
  refine iSup_le fun e => max_le ?_ ?_
  · refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le (0 : Fin 2) le_rfl))
    let φ : Link ℤ ≃ {es : Fin 2 → Link ℤ // es 0 = e} :=
      { toFun := fun e' => ⟨![e, e'], rfl⟩
        invFun := fun es => es.1 1
        left_inv := fun e' => rfl
        right_inv := fun es => by
          apply Subtype.ext
          funext i; fin_cases i
          · exact es.2.symm
          · rfl }
    rw [← φ.tsum_eq]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    show _ ≤ ENNReal.ofReal (Real.exp (ν * tupleDiam ![e, e'])) * ‖F ![e, e']‖₊
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (ldist_le_tupleDiam ![e, e'])) hν)))
      (coe_nnnorm_diagK_le F e e')
  · refine le_trans ?_ (le_iSup_of_le e (le_iSup_of_le (1 : Fin 2) le_rfl))
    let φ : Link ℤ ≃ {es : Fin 2 → Link ℤ // es 1 = e} :=
      { toFun := fun e' => ⟨![e', e], rfl⟩
        invFun := fun es => es.1 0
        left_inv := fun e' => rfl
        right_inv := fun es => by
          apply Subtype.ext
          funext i; fin_cases i
          · rfl
          · exact es.2.symm }
    rw [← φ.tsum_eq]
    refine ENNReal.tsum_le_tsum fun e' => ?_
    show _ ≤ ENNReal.ofReal (Real.exp (ν * tupleDiam ![e', e])) * ‖F ![e', e]‖₊
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (ldist_le_tupleDiam ![e', e])) hν)))
      (coe_nnnorm_diagK_le F e' e)

theorem norm_le_kEuc (k : Dir → ℝ) : ‖k‖ ≤ kEuc k := by
  refine (pi_norm_le_iff_of_nonneg (show 0 ≤ kEuc k from Real.sqrt_nonneg _)).2 fun a => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun a => k a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

/-- A kernel of finite weighted norm has summable rows. -/
theorem summable_rows {K : Kern} {ν : ℝ} (hν : 0 ≤ ν) (h : K.wnorm ν ≠ ⊤) (i i' : Dir) :
    Summable fun z : Pt ℤ => |K (0, i) (z, i')| := by
  set e : Link ℤ := (0, i)
  have h1 : (∑' e' : Link ℤ, ENNReal.ofReal (Real.exp (ν * ldist e e')) * (‖K e e'‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h ?_
    exact le_iSup_of_le e (le_max_left _ _)
  have h2 : (∑' e' : Link ℤ, (‖K e e'‖₊ : ℝ≥0∞)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top h1 (ENNReal.tsum_le_tsum fun e' => ?_)
    refine le_mul_of_one_le_left (by positivity) ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg hν (Nat.cast_nonneg _)))
  have h3 : Summable fun e' : Link ℤ => ‖K e e'‖₊ := ENNReal.tsum_coe_ne_top_iff_summable.1 h2
  have h4 : Summable fun e' : Link ℤ => ‖K e e'‖ := NNReal.summable_coe.2 h3
  have h5 := h4.comp_injective (i := fun z : Pt ℤ => ((z, i') : Link ℤ)) fun z z' hzz => by
    simpa using hzz
  exact h5.congr fun z => Real.norm_eq_abs _

theorem update_one_finsupp {α M : Type} [Zero M] (a b g : α →₀ M) :
    Function.update (![a, b] : Fin 2 → (α →₀ M)) 1 g = ![a, g] := by
  funext i; fin_cases i <;> simp

/-- A form of degree two which vanishes on gradients and is `diagK F ⟨·,·⟩` gives a kernel which
vanishes on gradients. -/
theorem diagK_vanishesOnGrad {F : Form N 2} (hF : F.VanishesOnGrad)
    (hF2 : ∀ (e e' : Link ℤ) (X X' : Lie N), F ![e, e'] ![X, X'] = diagK F e e' * inner ℝ X X') :
    (diagK F).VanishesOnGrad := by
  intro φ e
  by_cases h0 : Module.finrank ℝ (Lie N) = 0
  · have : ∀ e', diagK F e e' = 0 := fun e' => by simp [diagK, h0]
    simp [this]
  · set X0 : Lie N := stdOrthonormalBasis ℝ (Lie N) ⟨0, Nat.pos_of_ne_zero h0⟩ with hX0
    have hX1 : inner ℝ X0 X0 = (1 : ℝ) := by simp [hX0]
    have hXne : X0 ≠ 0 := fun h => by simp [h] at hX1
    set φL : Pt ℤ →₀ Lie N := Finsupp.mapRange (fun r : ℝ => r • X0) (zero_smul ℝ X0) φ with hφL
    have hg : ∀ e', gradFin φL e' = gradFin φ e' • X0 := by
      intro e'
      simp [gradFin_apply, grad, hφL, sub_smul]
    have h1 := hF ![Finsupp.single e X0, 0] 1 φL
    rw [update_one_finsupp] at h1
    unfold Form.evalFin at h1
    set S : Finset (Link ℤ) := (gradFin φL).support with hS
    have hmem : ∀ es ∈ Fintype.piFinset (fun j => ((![Finsupp.single e X0, gradFin φL] :
        Fin 2 → (Link ℤ →₀ Lie N)) j).support), es 0 = e ∧ es 1 ∈ S := by
      intro es hes
      rw [Fintype.mem_piFinset] at hes
      refine ⟨?_, hes 1⟩
      have := hes 0
      simpa using Finsupp.support_single_subset this
    have hsum1 : ∑ es ∈ Fintype.piFinset (fun j => ((![Finsupp.single e X0, gradFin φL] :
        Fin 2 → (Link ℤ →₀ Lie N)) j).support), F es
          (fun j => (![Finsupp.single e X0, gradFin φL] : Fin 2 → (Link ℤ →₀ Lie N)) j (es j)) =
        ∑ e' ∈ S, F ![e, e'] ![X0, gradFin φL e'] := by
      refine Finset.sum_nbij' (fun es => es 1) (fun e' => ![e, e']) ?_ ?_ ?_ ?_ ?_
      · exact fun es hes => (hmem es hes).2
      · intro e' he'
        rw [Fintype.mem_piFinset]
        intro j; fin_cases j
        · simpa using hXne
        · exact he'
      · intro es hes
        funext j; fin_cases j
        · exact (hmem es hes).1.symm
        · rfl
      · intro e' _; rfl
      · intro es hes
        have h0 := (hmem es hes).1
        have : es = ![e, es 1] := by
          funext j; fin_cases j
          · exact h0
          · rfl
        rw [this]
        congr 1
        funext j; fin_cases j <;> simp
    rw [hsum1] at h1
    have hz : ∀ e' ∉ S, diagK F e e' * gradFin φ e' = 0 := by
      intro e' he'
      have : gradFin φL e' = 0 := by simpa [hS] using he'
      rw [hg] at this
      rcases smul_eq_zero.1 this with h | h
      · rw [h, mul_zero]
      · exact absurd h hXne
    rw [tsum_eq_sum hz, ← h1]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [hF2, hg, inner_smul_right, hX1, mul_one, mul_comm]

end YMFlow.M1.KForm
