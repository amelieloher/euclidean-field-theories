module

public import YMFlow.M3.Proofs.Retained.SeqL
public import YMFlow.M3.Proofs.Retained.Datum
public import YMFlow.M3.Proofs.Retained.Nrg
public import YMFlow.M3.Proofs.Retained.Reduce

/-!
# x.retained, stage A: the assembly

`ids_of`: the rotated limits of the vectors of the tori, with the pair in the tree gauge, are an on-shell system with the energies of `W_{∞,0}` and
`W_{∞,1}` (`Nrg`); so the four identities hold for the columns of `Ξ_c` with the pair `(𝒢∘, 𝒟∘⁺)`.
-/

@[expose] public section

noncomputable section

open YMFlow.Lib.Ward hiding Lg_near
open YMFlow.Lib.Graphs (CV)

namespace YMFlow.M3.Proofs.Retained

variable {N : ℕ} {ε : ℝ} {K : Construction N ε}

theorem lie_idx {X : Lie N} (hX : ‖X‖ = 1) : Nonempty (LieIdx N) := by
  by_contra h
  rw [not_nonempty_iff] at h
  haveI : Subsingleton (Lie N) := (lieBasis N).repr.toEquiv.subsingleton
  rw [Subsingleton.elim X 0, norm_zero] at hX
  exact zero_ne_one hX

/-- **The four identities.** -/
theorem ids_of (hJ : Joint.Stmt N ε K) (hR : Reproduction.Stmt N ε K) (hC : M2.CriticalField.Stmt N ε K) (hI : M2.Image.Stmt N ε K)
    (hL : M2.LaplaceRadius.Stmt N ε K) {q : ℕ} (hq : 2 ≤ q) (Fd : M2.PertFlow K q) {X : Lie N} (hX : ‖X‖ = 1) {J : JointData N}
    (hV : J.ValidGap K (Fd.Winf 0) X) (H : HaarChart N) : Ids K (Fd.Winf 0) (Fd.Winf 1) H X J (Fd.ainf 1) := by
  haveI := lie_idx hX
  haveI : Inhabited (FLab N) := Classical.inhabited_of_nonempty inferInstance
  haveI : Nontrivial (CV N) := inferInstance
  obtain ⟨ρ, O⟩ := exists_LgOk N
  have e1 : Fd.Winf ⟨((1 : Fin 3) : ℕ), (1 : Fin 3).2.trans_le (Nat.succ_le_succ hq)⟩ = Fd.Winf 1 := congrArg Fd.Winf
    (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < q + 1)).symm)
  obtain ⟨r, r', UZ, CZ, LZ, UT, c₁, C₁, C₂, F, h, hu, h0, hF, hD⟩ := exists_seq hR hC hL hI H hq Fd hX O rfl
  have D := fun m => (hD m).some
  have j := jb_fw K (Fd.Winf 0) (Fd.Winf ⟨((1 : Fin 3) : ℕ), (1 : Fin 3).2.trans_le (Nat.succ_le_succ hq)⟩) H hI hX
  have R := raw_seq hq Fd rfl hR H hX hF h D O hu
  have Q : RawO K X (Fd.Winf 0) (Fd.Winf ⟨((1 : Fin 3) : ℕ), (1 : Fin 3).2.trans_le (Nat.succ_le_succ hq)⟩) H (Fd.ainf 1) (rm K X (tT0 h0)) (YY K X (Fd.Winf 0) CZ)
      (ZZ K X (Fd.Winf 0) CZ) := by
    rw [← prop_seq hq Fd rfl hR H hX hF h D O hu j h0]
    exact rawO_seq hq Fd rfl hR H hX hF h D O hu hI j
  have n : Nrg K (Fd.Winf 0) (Fd.Winf ⟨((1 : Fin 3) : ℕ), (1 : Fin 3).2.trans_le (Nat.succ_le_succ hq)⟩) H X J (Fd.ainf 1) (tG h0) (tM K X) (yR K X (YY K X (Fd.Winf 0) CZ)) :=
    ⟨lp0 j h0, R.yR_on j h0, yR_same YY_co J, R.e3 j, R.e4 j h0, w1_raw R j h0 Q hI hX, w2_raw R j h0 Q YY_co⟩
  rw [e1] at n j
  exact (dat_of hq Fd hJ hX hV j isWt_link).ids n

end YMFlow.M3.Proofs.Retained
