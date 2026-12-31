module

public import YMFlow.M1.Proofs.Covariance.Step2
import YMFlow.Lib.Misc.Misc13
import YMFlow.Lib.Misc.Misc21
import YMFlow.Lib.Torus.Torus01

/-!
# Covariance: the identity `⟨f, C_m f⟩ = Σ_{i<j} ⟨J_{m,i}* f, Γ_{m+i} J_{m,i}* f⟩ + ⟨J_{m,j}* f, C_{m+j} J_{m,j}* f⟩`
-/

@[expose] public section

noncomputable section

namespace YMFlow.M1.Covariance

open YMFlow

variable {N : ℕ} {ε : ℝ}

/-- The one step identity for the forms `K_m`, `K_{m+1}`. -/
theorem step_identity {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) (hLe : Legendre.Stmt)
    (hUn : Uniform.Stmt N ε K) (hKm : Km.Stmt N ε K) (m : ℕ) {f : Field ℤ ℝ} (hf : IsTestField f) :
    fourierPair (Kseq K.params m).transInv f f =
      (Gseq K.params m).pair f f +
        fourierPair (Kseq K.params (m + 1)).transInv ((Jseq K.params m).transpose.act f)
          ((Jseq K.params m).transpose.act f) := by
  obtain ⟨R, -, hR⟩ := uniform_rowcol hUn
  obtain ⟨η, ν, hη, hη1, hν, hcl⟩ := hKm.1 m
  obtain ⟨η', ν', hη', hη1', hν', hcl'⟩ := hKm.1 (m + 1)
  obtain ⟨c, C, hc, hB⟩ := hFl η ν hη hη1 hν
  have hV : Fluctuation.Variational K.params (Kseq K.params m) := (hB _ hcl).1.2.1
  have hK := rowcol_of_class hη hν.le hcl
  have hCon := hLe η hη _ (Lib.Misc.legHyp hη hν hcl)
  have hCon' := hLe η' hη' _ (Lib.Misc.legHyp hη' hν' hcl')
  obtain ⟨c0, C0, hc0, hC0, hall⟩ := hUn
  have hb : K.params.b ≠ 0 := by
    have := K.three_le_b
    show K.b ≠ 0
    omega
  exact step_core (K := Kseq K.params m) (S := η⁻¹) (R := R) hb hK hcl.1
    (Lib.Misc.vog_of_class hη hcl.1 hcl.2.2.2) hV (hR m).1
    (fun g hg => (hall m).2.2 g hg)
    (fun f => fourierPair (Kseq K.params m).transInv f f)
    (fun g => fourierPair (Kseq K.params (m + 1)).transInv g g)
    (fun f hf => (hCon.2.2.2 f hf).2) (fun g hg => (hCon'.2.2.2 g hg).2) hf

/-- The `j`-step identity. -/
theorem iter_identity {K : Construction N ε} (hFl : Fluctuation.Stmt N ε K) (hLe : Legendre.Stmt)
    (hUn : Uniform.Stmt N ε K) (hKm : Km.Stmt N ε K) (m j : ℕ) {f : Field ℤ ℝ}
    (hf : IsTestField f) :
    fourierPair (Kseq K.params m).transInv f f =
      ∑ i ∈ Finset.range j, (Gseq K.params (m + i)).pair ((Jmulti K.params m i).transpose.act f)
          ((Jmulti K.params m i).transpose.act f) +
        fourierPair (Kseq K.params (m + j)).transInv ((Jmulti K.params m j).transpose.act f)
          ((Jmulti K.params m j).transpose.act f) := by
  obtain ⟨R, -, hR⟩ := uniform_rowcol hUn
  have hJ : ∀ m, Lib.Torus.RowB (Jseq K.params m) R ∧ Lib.Torus.ColB (Jseq K.params m) R :=
    fun m => ⟨(hR m).1, (hR m).2.1⟩
  have hT : ∀ m g, IsTestField g → IsTestField ((Jseq K.params m).transpose.act g) := by
    obtain ⟨c0, C0, hc0, hC0, hall⟩ := hUn
    exact fun m g hg => (hall m).2.2 g hg
  obtain ⟨H, hH⟩ := testField_bdd hf
  induction j with
  | zero => simp [jmulti_zero_act]
  | succ j ih =>
    have hu : IsTestField ((Jmulti K.params m j).transpose.act f) := jmulti_testField m hJ hT j hf
    have h1 := step_identity hFl hLe hUn hKm (m + j) hu
    rw [ih, Finset.sum_range_succ, ← jmulti_succ_act m j hJ hH] at *
    rw [show m + (j + 1) = m + j + 1 from rfl]
    rw [h1]
    ring

end YMFlow.M1.Covariance
