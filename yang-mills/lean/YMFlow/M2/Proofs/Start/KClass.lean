module

public import YMFlow.M1.Statements.Gauss
public import YMFlow.M1.Statements.Laws
public import YMFlow.Lib.Resolvent.Resolvent09
public import YMFlow.Lib.Resolvent.Resolvent10
public import YMFlow.Lib.Torus.Torus11

/-!
# l.start: the forms `K̃_m` and `(K̃_m)'` (Step 2 of the proof)

From M1 Normal (2.16): `K̃_m = F.Kt m hm` is the kernel of admissible data with the constants `K.c`, `K.C`,
`C'_j`, so with one `η`, `ν` for every flow and level it is in the class (e.class), invariant under the point
symmetries (the cover form `D²W̃_m(1)` is, and it is `K̃_m ⟨·,·⟩`, Lib `coverForm_scalar`), has the Maxwell
coefficient one and the cubic bound of its symbol (part (ii) of d.admissible). From M1 Fluctuation (4.9 (ii),
(iii)): `(K̃_m)'` is invariant and has the Maxwell coefficient one.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.Start

open YMFlow
open scoped ENNReal NNReal

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

/-- `U_i` is defined if `U_m` is and `i ≤ m`. -/
theorem def_of_le (F : Flow K) {i m : ℕ} (h : i ≤ m) (hm : F.Def m) : F.Def i :=
  ⟨h.trans hm.1, fun k hk => hm.2 k (lt_of_lt_of_le hk h)⟩

/-- `|k|³ ≤ kEuc(k)³`. -/
theorem norm_pow_le_kEuc (k : Dir → ℝ) : ‖k‖ ^ 3 ≤ kEuc k ^ 3 :=
  pow_le_pow_left₀ (norm_nonneg _) (YMFlow.Lib.Resolvent.norm_le_kEuc k) 3

/-- A kernel `K` with `K ⟨·,·⟩` a point-symmetric form is point symmetric. -/
theorem kern_symInv_of_form (hN : 2 ≤ N) {Kr : Kern} {Fm : Form N 2} (hF : Fm.SymInv)
    (hK : ∀ (e e' : Link ℤ) (X Y : Lie N), Fm ![e, e'] ![X, Y] = Kr e e' * inner ℝ X Y) :
    Kr.SymInv := by
  intro σ
  funext e e'
  set X : Lie N := YMFlow.Lib.Resolvent.diagI hN
  have hX : inner ℝ X X ≠ (0 : ℝ) := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (YMFlow.Lib.Resolvent.diagI_ne hN))
  have h := congrArg (fun G : Form N 2 => G ![e, e'] ![X, X]) (hF σ)
  have e1 : (fun i : Fin 2 => ((σ.toSym : Sym ℤ).applyLink ((![e, e'] : Fin 2 → Link ℤ) i)).1) =
      ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] := by
    funext i; fin_cases i <;> rfl
  simp only [Form.pull, e1, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have h3 : (((σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e') •
      Fm ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1]) ![X, X] =
      ((σ.toSym : Sym ℤ).linkSign e * (σ.toSym : Sym ℤ).linkSign e') *
        Fm ![((σ.toSym : Sym ℤ).applyLink e).1, ((σ.toSym : Sym ℤ).applyLink e').1] ![X, X] := rfl
  rw [h3, hK, hK] at h
  have h2 : Kern.pull σ Kr e e' * inner ℝ X X = Kr e e' * inner ℝ X X := by
    simp only [Kern.pull]; rw [← h]; ring
  exact mul_right_cancel₀ hX h2

/-- **The class of `K̃_m`** with one `η`, `ν` for every flow and level, its invariance, its Maxwell
coefficient and the cubic bound of its symbol. -/
theorem kclass (hNo : Normal.Stmt N ε K) :
    ∃ η ν : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ν ∧ ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      InClass η ν (F.Kt m hm) ∧ (F.Kt m hm).SymInv ∧ (F.Kt m hm).HasMaxwell 1 ∧
      ∀ k, mnorm ((F.Kt m hm).symbolK k - symbolK0 k) ≤ η⁻¹ * kEuc k ^ 3 := by
  obtain ⟨-, hC1, C'j, -, hflow⟩ := hNo
  have hc := K.c_pos
  set Cw : ℝ := (Module.finrank ℝ (Lie N) : ℝ) * (16 * (1 + 32 / K.c) ^ 8) * C'j 2 with hCw
  set M : ℝ := max (max 1 (1 / K.c)) (max K.C Cw) with hM
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hMc : M⁻¹ ≤ K.c := by
    have h1 : 1 / K.c ≤ M := (le_max_right _ _).trans (le_max_left _ _)
    have := inv_anti₀ (by positivity) h1
    simpa using this
  have hMC : K.C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMw : Cw ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M⁻¹, K.c / 2, inv_pos.2 hM0, inv_le_one_of_one_le₀ hM1, by positivity, ?_⟩
  intro F m hm
  obtain ⟨d, hda, -, -, -, hKt, hhess, -, hb, -⟩ := hflow F m hm
  rw [hKt]
  have hsym : ∀ k, mnorm (d.W.kernel.symbolK k - symbolK0 k) ≤ K.C * kEuc k ^ 3 := fun k =>
    (d.W_second.2 k).trans (mul_le_mul_of_nonneg_left (norm_pow_le_kEuc k) (by linarith))
  refine ⟨⟨YMFlow.Lib.Resolvent.kernel_symm d.W, YMFlow.Lib.Resolvent.kernel_transInv d.W, ?_,
    fun A => ?_⟩, ?_, ?_, fun k => ?_⟩
  · refine (YMFlow.Lib.Resolvent.kernel_wnorm_le d.W).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [inv_inv]; exact hMw
  · obtain ⟨h1, h2⟩ := d.W_second.1 A
    have hA := YMFlow.Lib.Resolvent.curlSq_nonneg A
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_right hMc hA) h1
    · rw [inv_inv]; exact h2.trans (mul_le_mul_of_nonneg_right hMC hA)
  · have hhess' : ∀ (e e' : Link ℤ) (X Y : Lie N),
        coverForm d.W.a 2 one_le_two ![e, e'] ![X, Y] = d.W.hessian e e' X Y := by
      rw [hda]; exact hhess
    have hsum : ∀ es, CoverFormSummable d.W.a 2 es := by rw [hda]; exact (hb 2 one_le_two).1
    refine kern_symInv_of_form K.two_le_N (Fm := coverForm (F.Wterm m hm) 2 one_le_two)
      (hb 2 one_le_two).2.2 fun e e' X Y => ?_
    rw [← hda]
    exact YMFlow.Lib.Resolvent.coverForm_scalar d.W hhess' hsum e e' X Y
  · refine ⟨YMFlow.Lib.Torus.kernel_row_summable d.W, K.C, fun k => ?_⟩
    rw [Complex.ofReal_one, one_smul]
    exact hsym k
  · rw [inv_inv]
    exact (hsym k).trans (mul_le_mul_of_nonneg_right hMC
      (pow_nonneg ((norm_nonneg k).trans (YMFlow.Lib.Resolvent.norm_le_kEuc k)) 3))

/-- **The forms `(K̃_m)'`** (M1 Fluctuation (ii), (iii)): invariant under the point symmetries, with the
Maxwell coefficient one. -/
theorem kprime (hNo : Normal.Stmt N ε K) (hFl : Fluctuation.Stmt N ε K) :
    ∀ (F : Flow K) (m : ℕ) (hm : F.Def m),
      ((F.Kt m hm).prime K.params).SymInv ∧ ((F.Kt m hm).prime K.params).HasMaxwell 1 := by
  obtain ⟨η, ν, hη, hη1, hν, hk⟩ := kclass hNo
  obtain ⟨c₁, C₁, hc₁, hbody⟩ := hFl η ν hη hη1 hν
  intro F m hm
  obtain ⟨hcl, hsi, -, hsy⟩ := hk F m hm
  have hb := hbody _ hcl
  have hII := hb.2.1
  refine ⟨hb.2.2.1.2.2.1 hsi, ?_, C₁, fun k => ?_⟩
  · exact YMFlow.Lib.Torus.symb_summable (ne_top_of_le_ne_top
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hII.2.1.2.2.1) (YMFlow.Lib.OneStep.wnorm_mono hc₁.le))
  · rw [Complex.ofReal_one, one_smul]
    exact hII.2.2 hsy k

end YMFlow.M2.Proofs.Start
