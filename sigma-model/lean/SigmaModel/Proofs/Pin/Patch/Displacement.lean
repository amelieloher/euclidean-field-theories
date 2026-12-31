module

public import SigmaModel.Proofs.Pin.Patch.Range
public import SigmaModel.Proofs.Lift.Gluing.CommonRead

/-! PinPatchTensor, L4521: the unique short representative of a fine displacement. -/

public section

namespace SigmaModel.PinPatch

open scoped Matrix
open Tools LiftOneProof LiftGluingProof ObsTorus

noncomputable section

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}

local notation "s" => Real.log D.strength

theorem mem_window_of_norm {z : Lattice} {r : ℝ} (hz : euclNorm z ≤ r) :
    z ∈ spinWindow 0 ⌈r⌉₊ := by
  simp only [spinWindow, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply,
    zero_sub, zero_add]
  intro j
  have hh : |(z j : ℝ)| ≤ ⌈r⌉₊ :=
    (coord_abs_le z j).trans (hz.trans (Nat.le_ceil _))
  exact_mod_cast abs_le.mp hh

omit [NeZero L] in
theorem displacement_eq (hs : 16 ≤ s) (hT : (X.per i).Long (s ^ 30))
    (x y : X.Grp i) (z : Lattice) (hz : (X.per i).proj z = y - x)
    (hn : euclNorm z ≤ s ^ 13) :
    displacement D X i x y = z := by
  classical
  unfold displacement
  rw [Finset.sum_eq_single z]
  · simp [hz, hn]
  · intro b hb hne
    split_ifs with h
    · exfalso
      apply hne
      apply short_proj_eq (X.per i) hT (h.1.trans hz.symm)
      have hpow : s ^ 14 ≤ s ^ 30 := pow_le_pow_right₀ (by linarith) (by decide)
      have hstrict : 2 * s ^ 13 < s ^ 14 := by
        rw [pow_succ]
        have hp : 0 < s ^ 13 := by positivity
        nlinarith [mul_pos (show 0 < s - 2 by linarith) hp]
      linarith [h.2]
    · rfl
  · exact fun h => (h (mem_window_of_norm hn)).elim

omit [NeZero L] in
theorem displacement_spec (hs : 16 ≤ s) (hT : (X.per i).Long (s ^ 30))
    (x y : X.Grp i) (hd : (X.per i).dist x y ≤ s ^ 13) :
    (X.per i).proj (displacement D X i x y) = y - x ∧
      euclNorm (displacement D X i x y) = (X.per i).dist x y := by
  obtain ⟨z, hz, hnorm⟩ := exists_shortest (X.per i) x y
  rw [displacement_eq hs hT x y z hz (hnorm ▸ hd)]
  exact ⟨hz, hnorm⟩

omit [NeZero L] in
theorem displacement_swap (hs : 16 ≤ s) (hT : (X.per i).Long (s ^ 30))
    (x y : X.Grp i) (hd : (X.per i).dist x y ≤ s ^ 13) :
    displacement D X i y x = -displacement D X i x y := by
  obtain ⟨hp, hn⟩ := displacement_spec hs hT x y hd
  apply displacement_eq hs hT
  · rw [map_neg, hp, neg_sub]
  · rwa [euclNorm_neg, hn]

end

end SigmaModel.PinPatch
