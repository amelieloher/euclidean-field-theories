module

public import YMFlow.M1.Statements.OneStep
public import YMFlow.M1.Statements.Laws
public import YMFlow.M1.Statements.Kernels
public import YMFlow.M1.Proofs.KForm.Cover
public import YMFlow.M1.Proofs.KForm.Inv

public section

namespace YMFlow.M1.KForm

open scoped ENNReal

variable {N : ℕ}

/-- The clauses of Statement 6.1 for the kernel of one family of local terms `W`, whose cover form of
order two is absolutely convergent, translation and symmetry invariant, with the weighted norm bound
(note:1310). -/
theorem level {c C Cw η : ℝ} {Cj : ℕ → ℝ} (hC : _root_.YMFlow.Commutant.Stmt N)
    (hL : _root_.YMFlow.Lowest.Stmt N) (W : LocalTerms N c Cj) (Kt : Kern) (hKt : Kt = W.kernel)
    (hhess : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm W.a 2 one_le_two ![e, e'] ![X, Y] = W.hessian e e' X Y)
    (hb : (∀ es, CoverFormSummable W.a 2 es) ∧ (coverForm W.a 2 one_le_two).TransInv ∧
      (coverForm W.a 2 one_le_two).SymInv)
    (hsec : SecondDerivBounds W C) (hw : (coverForm W.a 2 one_le_two).wnorm (c / 2) ≤ ENNReal.ofReal Cw)
    (hc : 0 < c) (hC0 : 0 ≤ C) (hηc : η ≤ c) (hηC : C ≤ η⁻¹) (hηw : Cw ≤ η⁻¹) :
    InClass η (c / 2) Kt ∧ Kt.SymInv ∧ Kt.HasMaxwell 1 ∧
      (∀ k : Dir → ℝ, mnorm (Kt.symbolK k - symbolK0 k) ≤ η⁻¹ * kEuc k ^ 3) ∧ Kt.VanishesOnGrad ∧
      ∀ (e e' : Link ℤ) (X X' : Lie N), coverForm W.a 2 (by norm_num) ![e, e'] ![X, X'] =
        Kt e e' * inner ℝ X X' := by
  obtain ⟨hsum, hTI, hSI⟩ := hb
  have hKd : Kt = diagK (coverForm W.a 2 one_le_two) :=
    hKt.trans (diagK_eq_scalarPart _ W.hessian fun e e' X Y => (hhess e e' X Y).symm)
  have hν : (0 : ℝ) ≤ c / 2 := by linarith
  have hwn : Kt.wnorm (c / 2) ≤ ENNReal.ofReal η⁻¹ := by
    rw [hKd]
    exact (wnorm_diagK_le hν _).trans (hw.trans (ENNReal.ofReal_le_ofReal hηw))
  have hcub : ∀ k : Dir → ℝ, mnorm (Kt.symbolK k - symbolK0 k) ≤ η⁻¹ * kEuc k ^ 3 := by
    intro k
    have h1 := hsec.2 k
    rw [hKt]
    refine h1.trans ?_
    have h2 : ‖k‖ ^ 3 ≤ kEuc k ^ 3 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_kEuc k) 3
    calc C * ‖k‖ ^ 3 ≤ C * kEuc k ^ 3 := mul_le_mul_of_nonneg_left h2 hC0
      _ ≤ η⁻¹ * kEuc k ^ 3 := mul_le_mul_of_nonneg_right hηC (pow_nonneg (show 0 ≤ kEuc k from Real.sqrt_nonneg _) 3)
  have hF2 : ∀ (e e' : Link ℤ) (X X' : Lie N), coverForm W.a 2 one_le_two ![e, e'] ![X, X'] =
      diagK (coverForm W.a 2 one_le_two) e e' * inner ℝ X X' := by
    intro e e'
    refine form_eq_diagK hC _ e e' fun V X Y => ?_
    have h := coverForm_adSU (a := W.a) W.gauge one_le_two (hsum ![e, e']) V ![X, Y]
    have e1 : (fun i => adSU V ((![X, Y] : Fin 2 → Lie N) i)) = ![adSU V X, adSU V Y] := by
      funext i; fin_cases i <;> rfl
    rw [e1] at h
    exact h
  refine ⟨⟨?_, ?_, hwn, ?_⟩, ?_, ⟨?_, ⟨η⁻¹, fun k => ?_⟩⟩, hcub, ?_, ?_⟩
  · rw [hKd]
    exact diagK_isSymm fun e e' X X' => coverForm_swap (a := W.a) W.smooth one_le_two (hsum _) (hsum _) X X'
  · rw [hKd]; exact diagK_transInv hTI
  · intro A
    have hcs : 0 ≤ curlSq A := Finset.sum_nonneg fun p _ => sq_nonneg _
    rw [hKt]
    exact ⟨(mul_le_mul_of_nonneg_right hηc hcs).trans (hsec.1 A).1,
      (hsec.1 A).2.trans (mul_le_mul_of_nonneg_right hηC hcs)⟩
  · rw [hKd]; exact diagK_symInv hSI
  · exact summable_rows hν (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hwn)
  · have := hcub k
    simpa using this
  · rw [hKd]
    exact diagK_vanishesOnGrad (coverForm_vanishesOnGrad hL W.dep W.smooth W.gauge hsum one_le_two) hF2
  · intro e e' X X'
    rw [hKd]
    exact hF2 e e' X X'

/-- **Statement 6.1** (note:1304-1313). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.Commutant.Stmt N) → (_root_.YMFlow.Normal.Stmt N ε K) →
    (_root_.YMFlow.DerivNorm.Stmt N) → (_root_.YMFlow.Lowest.Stmt N) →
    (_root_.YMFlow.Quadratic.Stmt) → _root_.YMFlow.KForm.Stmt N ε K := by
  intro N ε K hC hN hD hL _
  obtain ⟨_, _, Cj, _, hflow⟩ := hN
  obtain ⟨C2, hC2, hD2⟩ := hD.1 2 (by norm_num) K.c K.c_pos
  set M : ℝ := max (max 1 (1 / K.c)) (max K.C (C2 * Cj 2)) with hMdef
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le one_pos hM1
  refine ⟨M⁻¹, K.c / 2, inv_pos.2 hMpos, inv_le_one_of_one_le₀ hM1, by linarith [K.c_pos], ?_⟩
  intro F m hm
  obtain ⟨d, hda, -, -, -, hKt, hhess, -, hb, -⟩ := hflow F m hm
  have hweight : _root_.YMFlow.DerivNorm.weight d.W.a K.c 2 ≤ ENNReal.ofReal (Cj 2) := d.W.summable 2
  have hw : (coverForm d.W.a 2 one_le_two).wnorm (K.c / 2) ≤ ENNReal.ofReal (C2 * Cj 2) := by
    have h := (hD2 d.W.a d.W.dep (fun Y U => (d.W.smooth Y U).of_le (WithTop.coe_le_coe.2 le_top))
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hweight)).2
    refine h.trans ?_
    rw [ENNReal.ofReal_mul hC2.le]
    exact mul_le_mul' le_rfl hweight
  have hhess' : ∀ (e e' : Link ℤ) (X Y : Lie N),
      coverForm d.W.a 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y := by
    rw [hda]; exact hhess
  have hb' := hb 2 one_le_two
  rw [← hda] at hb'
  have hηc : M⁻¹ ≤ K.c := by
    have h1 : 1 / K.c ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have := inv_anti₀ (by have := K.c_pos; positivity) h1
    simpa using this
  have hηC : K.C ≤ M⁻¹⁻¹ := by
    rw [inv_inv]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hηw : C2 * Cj 2 ≤ M⁻¹⁻¹ := by
    rw [inv_inv]; exact (le_max_right _ _).trans (le_max_right _ _)
  have := level hC hL d.W (F.Kt m hm) hKt hhess' hb' d.W_second hw K.c_pos K.C_pos.le hηc hηC hηw
  rw [hda] at this
  exact this

end YMFlow.M1.KForm
