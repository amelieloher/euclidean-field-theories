module

public import YMFlow.M2.Proofs.ScalingAll.P24a
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# Part (ii) of l.scaling under `‖F‖_(4) < ∞` (`PartII4`)

The scalar coefficient of `J^*F` is `J^*k` (`formKern_pull`); its Maxwell coefficient is that of `k`
(`pk_maxwell`), and if that vanishes its symbol is at most `Cb^{-2j}|k|⁴‖F‖_(4)` (`pk_bound`, with
`|k̂| ≤ C‖F‖_(4)|k|⁴` from l.quadratic).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.ScalingAll

open YMFlow

variable {N : ℕ}

theorem jm_formKern {ε : ℝ} {K : Construction N ε} (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params)
    (j : ℕ) {F : Form N 2} (h4 : QuadForm.formNorm4 F ≠ ⊤) :
    QuadForm.formKern (formPullK (jm K.params i j) F) = pk (jm K.params i j) (QuadForm.formKern F) :=
  funext fun f => funext fun f' => formKern_pull (jm_absConv hL i j F h4) f f'

theorem formKern_proj {F : Form N 2} (hS : F.IsSymm) (hT : F.TransInv) (hV : F.VanishesOnGrad)
    (h4 : QuadForm.formNorm4 F ≠ ⊤) (q : Dir → ℝ) :
    (QuadForm.formKern F).symbolK q = piK q * (QuadForm.formKern F).symbolK q * piK q :=
  symbol_proj (Lib.Resolvent.formKern_transInv hT) (formKern_symm hS) (fun e => (formKern_rows h4 e).1)
    (formKern_grad hV) q

theorem jm_symInv {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hL : M2.LiftAll.Stmt N ε K) (i : Idx K.params) (j : ℕ) {F : Form N 2} (hS : F.IsSymm)
    (hT : F.TransInv) (hSI : F.SymInv) (hV : F.VanishesOnGrad) (h4 : QuadForm.formNorm4 F ≠ ⊤)
    (hrep : ∀ e e' (X Y : Lie N), F ![e, e'] ![X, Y] = QuadForm.formKern F e e' * inner ℝ X Y) :
    (formPullK (jm K.params i j) F).SymInv := by
  obtain ⟨cL, CL, hcL, hCL, hlift⟩ := lift_body hL
  obtain ⟨c, ν, C, -, -, -, hC, hbody⟩ := body_Kc hKm
  obtain ⟨G0, hG0⟩ := hbody i 0
  obtain ⟨Gj, hGj⟩ := hbody i j
  have hb1 : 1 ≤ K.params.b := K.b_odd.pos
  have hpk := pk_symInv hb1 hcL hG0 (hlift i j) (Kc_transInv hKm i 0) hG0.2.2.2.2.2.1
    (Kc_transInv hKm i j) hGj.2.2.2.2.2.1 (Lib.Resolvent.formKern_transInv hT) (formKern_symInv hSI)
    (formKern_colB hS h4) (fun e => (formKern_rows h4 e).1)
    (fun q _ => formKern_proj hS hT hV h4 q)
  rw [← jm_formKern hL i j h4] at hpk
  exact symInv_of_rep (pull_rep' (jm_absConv hL i j F h4) hrep) hpk

theorem jm_maxwell {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K)
    (i : Idx K.params) (j : ℕ) {F : Form N 2} (hS : F.IsSymm) (hT : F.TransInv)
    (hV : F.VanishesOnGrad) (h4 : QuadForm.formNorm4 F ≠ ⊤) (π : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hkB : ∀ q, mnorm ((QuadForm.formKern F).symbolK q - (π : ℂ) • symbolK0 q) ≤ B * kEuc q ^ 4) :
    (QuadForm.formKern (formPullK (jm K.params i j) F)).HasMaxwell π := by
  rw [jm_formKern hL i j h4]
  exact pk_maxwell hKm hFl hL hSym i j _ (Lib.Resolvent.formKern_transInv hT) (fun e => formKern_rows h4 e)
    (formKern_colB hS h4) (formKern_proj hS hT hV h4) π B hB hkB

/-- The symbol bound `|k̂| ≤ C(π²/4)²‖F‖_(4)|h|⁴` on `[-π,π]⁴` for Maxwell coefficient zero. -/
theorem formKern_hsq {F : Form N 2} {CQ : ℝ}
    (h : ∀ k : Dir → ℝ, mnorm ((QuadForm.formKern F).symbolK k - ((0 : ℝ) : ℂ) • symbolK0 k) ≤
      CQ * (QuadForm.formNorm4 F).toReal * kEuc k ^ 4) (hCQ : 0 ≤ CQ) :
    ∀ q ∈ kbox, mnorm ((QuadForm.formKern F).symbolK q) ≤
      (CQ * (QuadForm.formNorm4 F).toReal * (Real.pi ^ 2 / 4) ^ 2) * hsq q ^ 2 := by
  intro q hq
  have h1 := h q
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at h1
  have hN := ENNReal.toReal_nonneg (a := QuadForm.formNorm4 F)
  refine h1.trans ?_
  calc CQ * (QuadForm.formNorm4 F).toReal * kEuc q ^ 4
      ≤ CQ * (QuadForm.formNorm4 F).toReal * ((Real.pi ^ 2 / 4) ^ 2 * hsq q ^ 2) := by
        gcongr; exact kEuc4_le_hsq2 hq
    _ = _ := by ring

/-- **Part (ii) of l.scaling under `‖F‖_(4) < ∞`.** -/
theorem part2_4 {ε : ℝ} {K : Construction N ε} (hKm : M2.KmAll.Stmt N ε K)
    (hFl : Fluctuation.Stmt N ε K) (hL : M2.LiftAll.Stmt N ε K) (hSym : Symbols.Stmt N ε K)
    (hQ : M2.QuadForm.Stmt N) : M2.ScalingAll.PartII4 N K.params := by
  obtain ⟨⟨CQ, hCQ, hQF⟩, -, -⟩ := hQ
  obtain ⟨Cs, hCs, hbound⟩ := pk_bound hKm hL hSym
  have hP : 0 ≤ (Real.pi ^ 2 / 4) ^ 2 := by positivity
  refine ⟨Cs * CQ * (Real.pi ^ 2 / 4) ^ 2 + 1, by positivity,
    fun j J hJ F hS hT hSI hC hV h4 => ?_⟩
  obtain ⟨i, rfl⟩ := mem_JFam_iff.1 hJ
  obtain ⟨hrep, -, hQ3⟩ := hQF F hS hV hT hSI hC h4
  have hA := jm_absConv hL i j F h4
  have hN := ENNReal.toReal_nonneg (a := QuadForm.formNorm4 F)
  refine ⟨hA, pull_isSymm hA hS, pull_transInv (jm_cov hKm i j) hT,
    jm_symInv hKm hL i j hS hT hSI hV h4 hrep, pull_conjInv hA hC, jm_vanish hKm hFl hL i j hS hV h4,
    jm_norm4 hL i j F h4,
    fun π hπ => jm_maxwell hKm hFl hL hSym i j hS hT hV h4 π (by positivity) (hQ3 π hπ).2,
    fun h0 u => ?_⟩
  rw [jm_formKern hL i j h4]
  have hk := formKern_hsq (hQ3 0 h0).2 hCQ.le
  have h1 := hbound i j _ (Lib.Resolvent.formKern_transInv hT) (fun e => formKern_rows h4 e) (formKern_colB hS h4)
    (formKern_proj hS hT hV h4) (by positivity) hk u
  have h2 := hsq2_le_kEuc4 u
  have hb0 : 0 ≤ ((K.params.b : ℝ)⁻¹) ^ (2 * j) := by positivity
  have hk4 : 0 ≤ kEuc u ^ 4 := by have := Lib.Misc.hsq_nonneg u; nlinarith [h2, sq_nonneg (hsq u)]
  refine h1.trans ?_
  calc Cs * ((K.params.b : ℝ)⁻¹) ^ (2 * j) *
        (CQ * (QuadForm.formNorm4 F).toReal * (Real.pi ^ 2 / 4) ^ 2) * hsq u ^ 2
      ≤ Cs * ((K.params.b : ℝ)⁻¹) ^ (2 * j) *
        (CQ * (QuadForm.formNorm4 F).toReal * (Real.pi ^ 2 / 4) ^ 2) * kEuc u ^ 4 := by gcongr
    _ = (Cs * CQ * (Real.pi ^ 2 / 4) ^ 2) * ((K.params.b : ℝ)⁻¹) ^ (2 * j) * kEuc u ^ 4 *
        (QuadForm.formNorm4 F).toReal := by ring
    _ ≤ _ := by gcongr; linarith

end YMFlow.M2.Proofs.ScalingAll
