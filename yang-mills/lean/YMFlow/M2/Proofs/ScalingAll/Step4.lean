module

public import YMFlow.M2.Proofs.ScalingAll.Step3
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc30
import YMFlow.Lib.Resolvent.Resolvent05
public import YMFlow.Lib.Series.Series03
public import YMFlow.Lib.Torus.Torus01
import YMFlow.Lib.Torus.Torus06
import YMFlow.Lib.Torus.Torus08

/-!
# `J_{m,j}^*K_m - K_{m+j}` has symbol `O(|h|⁴)`

`J_{i,j+1} = J_i J_{i+1,j}`, so `J_{i,j+1}^*K_i = J_{i+1,j}^*(K_{i+1} - K_{i+1}²)`, and the symbol of
`J^*(K²)` is bounded by `pk_symbol_le`; induction over `j` for all indices at once.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow Matrix

theorem pk_idK (k : Kern) : pk Kern.idK k = k := by
  have ht : Kern.idK.transpose = Kern.idK := by
    funext e f; unfold Kern.transpose Kern.idK; simp only [eq_comm]
  rw [pk_eq_comp, ht, Lib.Resolvent.comp_idK, Kern.idK_comp]

theorem symbolK_zero' (q : Dir → ℝ) : (0 : Kern).symbolK q = 0 := by
  ext i i'; simp [Kern.symbolK]

/-- The square of a form of l.km: `K̂² = ΠK̂²Π` and `|K̂²| ≤ 4E²|h|⁴` on `[-π,π]⁴`. -/
theorem body_sq {c ν C : ℝ} {K : Kern} {G : (Dir → ℝ) → Matrix Dir Dir ℂ} (hB : M2.KmAll.Body c ν C K G)
    (hC : 0 ≤ C) {r r' : ℝ} (hr : Lib.Torus.RowB K r) (hr' : Lib.Series.ColB K r') :
    (∀ q, hvec q ≠ 0 → (K.comp K).symbolK q = piK q * (K.comp K).symbolK q * piK q) ∧
    ∀ q ∈ kbox, mnorm ((K.comp K).symbolK q) ≤ 4 * symE C ^ 2 * hsq q ^ 2 := by
  have hT : K.TransInv := hB.2.1.2.1
  refine ⟨fun q _ => ?_, fun q hq => ?_⟩
  · rw [symbol_comp hT hT hr hr']
    refine proj_of_herm ?_ ?_
    · rw [conjTranspose_mul, body_herm hB]
    · rw [← mulVec_mulVec, body_hvec hB, mulVec_zero]
  · rw [symbol_comp hT hT hr hr']
    have h1 := body_symbol_le hB hC hq
    have hE := symE_nonneg hC
    have hh := Lib.Misc.hsq_nonneg q
    calc mnorm (K.symbolK q * K.symbolK q) ≤ 4 * mnorm (K.symbolK q) * mnorm (K.symbolK q) :=
          Lib.Misc.mnorm_mul _ _
      _ ≤ 4 * (symE C * hsq q) * (symE C * hsq q) := by
          have := Lib.Torus.mnorm_nonneg (K.symbolK q)
          gcongr
      _ = 4 * symE C ^ 2 * hsq q ^ 2 := by ring

/-- **`J_{i,j+1} = J_i J_{i+1,j}`.** -/
theorem jm_front {N : ℕ} {ε : ℝ} {K : Construction N ε} (hL : M2.LiftAll.Stmt N ε K) :
    ∀ (j : ℕ) (i : Idx K.params),
      jm K.params i (j + 1) = (Js K.params i 0).comp (jm K.params (shI K.params i 1) j) := by
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  obtain ⟨cL, CL, hcL, -, hlift⟩ := lift_body hL
  obtain ⟨cS, CS, hcS, -, hstep⟩ := step_body hL
  intro j
  induction j with
  | zero => intro i; rw [jm_one, jm_zero, Lib.Resolvent.comp_idK]
  | succ j ih =>
    intro i
    rw [jm_succ, ih i, comp_assoc (body_rowB hb1 hcS (hstep i 0))
      (body_rowB hb1 hcL (hlift (shI K.params i 1) j)) (Lib.Torus.row_bound (body_rowB hb1 hcS (hstep i (j + 1)))),
      jm_succ K.params (shI K.params i 1) j, Js_shI, add_comm 1 j]

/-- **The residual** `J_{i,j}^*K_i - K_{i+j}` has symbol at most `D|h|⁴`. -/
theorem resid {N : ℕ} {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K) :
    ∀ (j : ℕ) (i : Idx K.params), ∃ D : ℝ, ∀ u, mnorm ((pk (jm K.params i j) (Kc K.params i 0) -
      Kc K.params i j).symbolK u) ≤ D * hsq u ^ 2 := by
  have hb := K.b_odd
  have hb1 : 1 ≤ K.params.b := hb.pos
  obtain ⟨cL, CL, hcL, -, hlift⟩ := lift_body hL
  obtain ⟨cS, CS, hcS, -, hstep⟩ := step_body hL
  obtain ⟨c, ν, C, -, -, -, hC, hbody⟩ := body_Kc hKm
  obtain ⟨η, ν', hη, hη1, hν', hcl⟩ := class_all hKm
  obtain ⟨cS0, Cc, -, hCc, hS⟩ := hSym
  have hw : ∀ i n, (Kc K.params i n).wnorm ν' ≠ ⊤ := fun i n =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hcl i n).2.2.1
  intro j
  induction j with
  | zero =>
    intro i
    refine ⟨0, fun u => ?_⟩
    rw [jm_zero, pk_idK, sub_self, symbolK_zero']
    simp [mnorm]
  | succ j ih =>
    intro i
    set i' := shI K.params i 1 with hi'
    obtain ⟨D', hD'⟩ := ih i'
    have hK1 : Kc K.params i' 0 = Kc K.params i (0 + 1) := by rw [Kc_shI]
    have hKj : Kc K.params i' j = Kc K.params i (j + 1) := by rw [Kc_shI, add_comm]
    set K1 := Kc K.params i' 0
    have hK1r := wnorm_rowB hν'.le (hw i' 0)
    have hK1c := wnorm_colB hν'.le (hw i' 0)
    have hJr := body_rowB hb1 hcL (hlift i' j)
    have hJc := body_colB hb1 hcL (hlift i' j)
    have e1 : pk (jm K.params i (j + 1)) (Kc K.params i 0) =
        pk (jm K.params i' j) K1 - pk (jm K.params i' j) (K1.comp K1) := by
      rw [jm_front hL j i, pk_comp (body_rowB hb1 hcS (hstep i 0)) (body_colB hb1 hcS (hstep i 0))
        hJr hJc (wnorm_rowB hν'.le (hw i 0)), step_pk hKm hFl hL i 0, ← hK1,
        pk_sub hJr hJc hK1r (hK1r.comp hK1r)]
    obtain ⟨G1, hG1⟩ := hbody i' 0
    obtain ⟨Gj, hGj⟩ := hbody i' j
    have hsq2 := body_sq hG1 hC.le hK1r hK1c
    have hT1 : K1.TransInv := hG1.2.1.2.1
    have hP2 := pk_rowB hJr hJc (hK1r.comp hK1r)
    have hP1 := (YMFlow.M2.Proofs.ScalingAll.RowB.sub (pk_rowB hJr hJc hK1r)) (wnorm_rowB hν'.le (hw i' j))
    refine ⟨D' + 256 * symE C ^ 2 * symD C ^ 2 * Cc * ((K.params.b : ℝ)⁻¹) ^ (2 * j) *
      (4 * symE C ^ 2), fun u => ?_⟩
    rw [e1, ← hKj, sub_right_comm, (@Lib.Torus.symbolK_sub _ _ (rowB_origin hP1) (rowB_origin hP2))]
    refine (Lib.Misc.mnorm_sub _ _).trans ?_
    have h2 := pk_symbol_le hb hcL hG1 hC.le hGj hC.le (hlift i' j) (hS j).2.2.1 hCc.le
      (comp_transInv hT1 hT1) ((YMFlow.M2.Proofs.ScalingAll.ColB.comp hK1c) hK1c) (fun e => ((hK1r.comp hK1r) e).1) hsq2.1
      (fun a a' => rowB_origin hP2 a a') (by have := symE_nonneg hC.le; positivity) hsq2.2 u
    have h1 := hD' u
    linarith

end YMFlow.M2.Proofs.ScalingAll
