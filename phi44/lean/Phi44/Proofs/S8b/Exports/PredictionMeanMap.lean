module

public import Phi44.Defs.S12.Chain
import Phi44.Proofs.S7.Ref.ProfileBlocks

/-!
# The composite mean of the observations

The forward mean in the wave-pairing calculation is a single
normalized block average after smoothing, paper line 2618.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs

private theorem exports_profileSiteEquiv_apply {P Q : ℕ} (h : P = Q) (x : TorusSite P) :
    profileSiteEquiv h x = castSite h x := by
  cases h
  rfl

private theorem exports_cast_blockAvg_comp {a b N K L : ℕ} [NeZero a] [NeZero b] [NeZero N] [NeZero K]
    (ha : Odd a) (hb : Odd b) (hK : K = b * N) (hL : L = a * K)
    [NeZero L] :
    ((blockAvg b N).submatrix id (castSite hK)) *
        ((blockAvg a K).submatrix id (castSite hL)) =
      (blockAvg (a * b) N).submatrix id
        (castSite (hL.trans ((congrArg (a * ·) hK).trans (Nat.mul_assoc a b N).symm))) := by
  subst K
  subst L
  change blockAvg b N * blockAvg a (b * N) = _
  rw [profile_blockAvg_composition ha hb]
  ext y x
  simp only [submatrix_apply, exports_profileSiteEquiv_apply]

/-- Side of the spin torus in terms of any level of the chain. -/
public theorem exports_spinSide_eq (C : ObservationChain) (i : ℕ) (hi : i ≤ C.M) :
    C.side 0 = C.b ^ i * C.side i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      C.side 0 = C.b ^ i * C.side i := ih (by omega)
      _ = C.b ^ i * (C.b * C.side (i + 1)) := congrArg (C.b ^ i * ·) (C.side_step i (by omega))
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem exports_castSite_symm_cancel {P Q : ℕ} (h : P = Q) (x : TorusSite P) :
    castSite h.symm (castSite h x) = x := by
  cases h
  rfl

private theorem exports_castSite_cast_val {P Q : ℕ} [NeZero P] (h : P = Q) (x : TorusSite P)
    (k : Fin 4) : castSite h x k = ((x k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (x k)).symm

private theorem exports_unit_block (N : ℕ) [NeZero N] :
    ((blockAvg 1 N).submatrix id (castSite (Nat.one_mul N).symm)) =
      (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  classical
  ext y x
  have hs : scaleSite 1 y = castSite (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, exports_castSite_cast_val]
  have hb : inBlock 1 y (castSite (Nat.one_mul N).symm x) ↔ x = y := by
    unfold inBlock torusDistInf
    norm_num only [Nat.cast_one]
    have hzero (n : ℕ) : (n : ℝ) < 1 / 2 ↔ n = 0 := by
      cases n with
      | zero => norm_num
      | succ n =>
        have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        simp only [Nat.succ_ne_zero, iff_false]
        linarith
    rw [hzero]
    change Finset.univ.sup _ = ⊥ ↔ _
    rw [Finset.sup_eq_bot_iff]
    simp only [Finset.mem_univ, true_implies, Nat.bot_eq_zero, cdist, min_eq_zero,
      ZMod.val_eq_zero, sub_eq_zero, hs]
    constructor
    · intro h
      have hh : castSite (Nat.one_mul N).symm x = castSite (Nat.one_mul N).symm y :=
        funext fun k => (h k).elim id Eq.symm
      simpa only [exports_castSite_symm_cancel] using congrArg (castSite (Nat.one_mul N)) hh
    · rintro rfl k
      exact Or.inl rfl
  simp only [submatrix_apply, id_eq, blockAvg, of_apply, hb, one_apply, Nat.cast_one,
    one_pow, inv_one, eq_comm (a := x)]

public theorem exports_extSide_from_spin (C : ObservationChain) (i : ℕ) :
    C.side i = C.extSide (0 + (i + 1)) := by
  rw [Nat.zero_add]
  rfl

private theorem exports_step_transport (C : ObservationChain) (k i : ℕ) (hk : k + 1 ≤ C.M)
    (hki : k = i) (hi : i < C.M) :
    (C.stepMean (k + 1) hk).submatrix
        (castSite (show C.side (i + 1) = C.extSide (k + 2) by subst k; rfl))
        (castSite (show C.side i = C.extSide (k + 1) by subst k; rfl)) =
      (blockAvg C.b (C.side (i + 1))).submatrix id (castSite (C.side_step i hi)) := by
  subst k
  rfl

public theorem exports_spin_meanMap_eq (C : ObservationChain) (hb : Odd C.b) (i : ℕ) (hi : i ≤ C.M) :
    (C.meanMap 0 (i + 1) (by omega)).submatrix (castSite (exports_extSide_from_spin C i)) id =
      ((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (exports_spinSide_eq C i hi))) *
        smoothing (C.side 0) := by
  induction i with
  | zero =>
    rw [ObservationChain.meanMap, ObservationChain.meanMap, Matrix.mul_one]
    have hB := exports_unit_block (C.side 0)
    rw [show ((blockAvg (C.b ^ 0) (C.side 0)).submatrix id
      (castSite (exports_spinSide_eq C 0 (by omega)))) = _ from hB, Matrix.one_mul]
    rfl
  | succ i ih =>
    rw [ObservationChain.meanMap]
    rw [Matrix.submatrix_mul _ _ _ (profileSiteEquiv (exports_extSide_from_spin C i)) _
      (profileSiteEquiv _).bijective]
    simp only [show (⇑(profileSiteEquiv (exports_extSide_from_spin C i))) =
      castSite (exports_extSide_from_spin C i) from funext (exports_profileSiteEquiv_apply _)]
    rw [ih (by omega)]
    have hStep := exports_step_transport C (0 + i) i (by omega) (Nat.zero_add i) (by omega)
    change (C.stepMean (0 + i + 1) _).submatrix
        (castSite (exports_extSide_from_spin C (i + 1))) (castSite (exports_extSide_from_spin C i)) *
        (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (exports_spinSide_eq C i (by omega)))) *
          smoothing (C.side 0)) = _
    rw [hStep, ← Matrix.mul_assoc, exports_cast_blockAvg_comp (hb.pow) hb]
    have cast_width (a a' N L : ℕ) (ha : a = a') (hL : L = a * N) (hL' : L = a' * N) :
        (blockAvg a N).submatrix id (castSite hL) =
          (blockAvg a' N).submatrix id (castSite hL') := by
      subst a'
      rfl
    rw [cast_width _ _ _ _ (pow_succ C.b i).symm _ (exports_spinSide_eq C (i + 1) hi)]

end Phi44.Proofs
