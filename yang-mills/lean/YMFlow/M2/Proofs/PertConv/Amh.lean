module

public import YMFlow.M2.Proofs.PertConv.Step2
import YMFlow.Lib.Laplace.Laplace07
import YMFlow.Lib.Misc.Misc14
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Resolvent.Resolvent03

/-!
# x.pertconv, helper: the numbers `a_{m,h}` converge (08:360-364)

`a_{m,h} = π(G'_{m,h,2})` (x.pertstep (e.amh)) and `G'_{m,h,2} = J_m^*G_{m,h,2} + Ḡ'_m` with `π(J_m^*·) = 0`
(l.scaling (ii)), so `a_{m,h} = π(Ḡ'_m)`. `Ḡ'_m` is symmetric and invariant, vanishes on gradients (it is a
combination of the forms `D²W_{m+1,k}(1)` and `J_m^*G_{m,h,2}`), and converges; l.quadratic bounds `π` by
`‖·‖_(4) ≤ C‖·‖_ν`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal

namespace YMFlow.M2.Proofs.PertConv

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- `|π| ≤ C‖F‖_(4) ≤ CC_ν‖F‖_ν` (l.quadratic). -/
theorem maxwell_le {CQ Cν ν B π : ℝ} (hCν : 0 < Cν) (hB : 0 ≤ B)
    (hQ : ∀ F : Form N 2, F.IsSymm → F.VanishesOnGrad → F.TransInv → F.SymInv → F.ConjInv →
      M2.QuadForm.formNorm4 F ≠ ⊤ →
        ∀ π : ℝ, (M2.QuadForm.formKern F).HasMaxwell π → |π| ≤ CQ * (M2.QuadForm.formNorm4 F).toReal)
    (hle : ∀ F : Form N 2, M2.QuadForm.formNorm4 F ≤ ENNReal.ofReal Cν * F.wnorm ν)
    (hCQ : 0 ≤ CQ) {X : Form N 2} (hX : Q2 X) (hπ : (M2.QuadForm.formKern X).HasMaxwell π)
    (hXB : X.wnorm ν ≤ ENNReal.ofReal B) : |π| ≤ CQ * (Cν * B) := by
  have hn4 : M2.QuadForm.formNorm4 X ≤ ENNReal.ofReal (Cν * B) :=
    (hle X).trans (by rw [ENNReal.ofReal_mul hCν.le]; gcongr)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn4
  refine (hQ X hX.1 hX.2.2.2.2 hX.2.1 hX.2.2.1 hX.2.2.2.1 hfin π hπ).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hn4) hCQ

namespace Setup

variable {K : Construction N ε} (S : Setup N ε K)

/-- The zero family. -/
def Gz : ℕ → (l : ℕ) → Form N l := fun _ _ => 0

theorem amh_props {h : ℕ} (hh1 : 1 ≤ h) (hq : 2 + 2 * h ≤ 2 * S.q + 3) (m : ℕ) :
    (M2.QuadForm.formKern (GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h 2 Gz m) h 2)).HasMaxwell
        (S.a m h) ∧ Q2 (GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h 2 Gz m) h 2) := by
  have hw1 : 1 ≤ 2 + 2 * h - 2 := by omega
  have hlin := S.lin_identity (l := 2) le_rfl hw1 hq Gz (fun _ _ _ _ => rfl)
    (fun _ => ⟨1, one_pos, by rw [Gz, Lib.OneStep.wnorm_zero]; exact ENNReal.zero_ne_top⟩) m
  have hP : P2 (S.G m h 2 - Gz m 2) := by simpa [Gz] using S.G_P2 m h hh1
  have hJ := (pullP_pres (pullP_two S.hSA.2.1) hP ⟨S.c m / 2, by linarith [S.c_pos m], by
    simpa [Gz] using S.G_fin m h 2⟩ (Lib.Misc.jseq_mem _ m)).2
  set A := formPullK (Jseq K.params m) (S.G m h 2 - Gz m 2)
  set B := GprimeZ K S.H S.q (Kseq K.params m) (S.Gin h 2 Gz m) h 2
  have e : B = GprimeZ K S.H S.q (Kseq K.params m) (actionForms (S.W m)) h 2 - A := by
    rw [hlin]; abel
  have hamh := S.hPS.2.2.2.2 S.q m S.hq (S.c m) (S.Cj m) (S.W m) (S.a m) (S.c (m + 1)) (S.Cj (m + 1))
    (S.W (m + 1)) (S.hL m) (S.hL (m + 1)) (S.hR m) S.H h hh1 (by omega)
  refine ⟨?_, ?_⟩
  · rw [e, Lib.Resolvent.formKern_sub]
    have := Lib.Laplace.hasMaxwell_sub hamh hJ.2.2.2.2.2
    rwa [sub_zero] at this
  · rw [e]
    refine Q2.sub ?_ ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2.1, hJ.2.2.2.2.1⟩
    rw [S.jet m h 2 le_rfl hq]
    exact Q2.sum _ _ fun i _ => Q2.smul _ (S.G_Q2 (m + 1) (h - i))

/-- **`a_{·,h}` converges.** -/
theorem a_conv {h : ℕ} (hh1 : 1 ≤ h) (hq : 2 + 2 * h ≤ 2 * S.q + 3) {ν : ℝ} (hν : 0 < ν)
    (hLow : ∀ h' l', 2 ≤ l' → l' + 2 * h' < 2 + 2 * h → ConvF ν fun m => S.G m h' l')
    (hSame : ∀ h' l', l' + 2 * h' = 2 + 2 * h → 2 < l' → ConvF ν fun m => S.G m h' l') :
    ConvR fun m => S.a m h := by
  obtain ⟨νp, hνp, Cp, cp, hcp, hp⟩ := S.gbar_prime (l := 2) le_rfl (by omega) hq Gz hν
    (by simpa [Gz] using ConvF.zero (N := N) (l := 2) ν) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩)
    (S.ih_graphs hLow hSame)
  obtain ⟨⟨CQ, hCQ, hQ⟩, h4, -⟩ := S.hQF
  obtain ⟨Cν, hCν, hle⟩ := h4 νp hνp
  have hQ' : ∀ F : Form N 2, F.IsSymm → F.VanishesOnGrad → F.TransInv → F.SymInv → F.ConjInv →
      M2.QuadForm.formNorm4 F ≠ ⊤ → ∀ π : ℝ, (M2.QuadForm.formKern F).HasMaxwell π →
        |π| ≤ CQ * (M2.QuadForm.formNorm4 F).toReal := fun F a b c d e f π hπ =>
    ((hQ F a b c d e f).2.2 π hπ).1
  have hpr := S.amh_props hh1 hq
  refine ⟨CQ * (Cν * Cp), cp, hcp, by have := hp.1; positivity, fun m => ?_, fun m n hmn => ?_⟩
  · exact maxwell_le hCν hp.1 hQ' hle hCQ.le (hpr m).2 (hpr m).1 (hp.2.1 m)
  · have := maxwell_le hCν (mul_nonneg hp.1 (Real.exp_pos _).le) hQ' hle hCQ.le ((hpr n).2.sub (hpr m).2)
      (by rw [Lib.Resolvent.formKern_sub]; exact Lib.Laplace.hasMaxwell_sub (hpr n).1 (hpr m).1) (hp.2.2 m n hmn)
    refine this.trans (le_of_eq ?_)
    ring

end Setup

end YMFlow.M2.Proofs.PertConv
