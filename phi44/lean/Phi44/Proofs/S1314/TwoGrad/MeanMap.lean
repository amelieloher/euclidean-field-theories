module

public import Phi44.Defs.S12.Chain
import Phi44.Proofs.S7.Ref.ProfileBlocks

/-!
# The mean map from the spins to a coarse field

The block profile in Lemma 14.4, lines 5273 and 5311, is obtained
by composing the initial smoothing with a single centered average.
-/

open Matrix
open scoped Matrix

namespace Phi44.Proofs.TwoGrad

private theorem profileSiteEquiv_apply {P Q : ℕ} (h : P = Q) (x : TorusSite P) :
    profileSiteEquiv h x = castSite h x := by
  cases h
  rfl

private theorem cast_blockAvg_comp {a b N K L : ℕ} [NeZero a] [NeZero b] [NeZero N] [NeZero K]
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
  simp only [submatrix_apply, profileSiteEquiv_apply]

/-- Side of the spin torus in terms of any level of the chain. -/
public theorem spinSide_eq (C : ObservationChain) (i : ℕ) (hi : i ≤ C.M) :
    C.side 0 = C.b ^ i * C.side i := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      C.side 0 = C.b ^ i * C.side i := ih (by omega)
      _ = C.b ^ i * (C.b * C.side (i + 1)) := congrArg (C.b ^ i * ·) (C.side_step i (by omega))
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem castSite_symm_cancel {P Q : ℕ} (h : P = Q) (x : TorusSite P) :
    castSite h.symm (castSite h x) = x := by
  cases h
  rfl

private theorem castSite_cast_val {P Q : ℕ} [NeZero P] (h : P = Q) (x : TorusSite P)
    (k : Fin 4) : castSite h x k = ((x k).val : ZMod Q) := by
  subst Q
  exact (ZMod.natCast_zmod_val (x k)).symm

private theorem unit_block (N : ℕ) [NeZero N] :
    ((blockAvg 1 N).submatrix id (castSite (Nat.one_mul N).symm)) =
      (1 : Matrix (TorusSite N) (TorusSite N) ℝ) := by
  classical
  ext y x
  have hs : scaleSite 1 y = castSite (Nat.one_mul N).symm y := by
    funext k
    simp only [scaleSite, Nat.mul_one, castSite_cast_val]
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
      simpa only [castSite_symm_cancel] using congrArg (castSite (Nat.one_mul N)) hh
    · rintro rfl k
      exact Or.inl rfl
  simp only [submatrix_apply, id_eq, blockAvg, of_apply, hb, one_apply, Nat.cast_one,
    one_pow, inv_one, eq_comm (a := x)]

public theorem extSide_from_spin (C : ObservationChain) (i : ℕ) :
    C.side i = C.extSide (0 + (i + 1)) := by
  rw [Nat.zero_add]
  rfl

private theorem step_transport (C : ObservationChain) (k i : ℕ) (hk : k + 1 ≤ C.M)
    (hki : k = i) (hi : i < C.M) :
    (C.stepMean (k + 1) hk).submatrix
        (castSite (show C.side (i + 1) = C.extSide (k + 2) by subst k; rfl))
        (castSite (show C.side i = C.extSide (k + 1) by subst k; rfl)) =
      (blockAvg C.b (C.side (i + 1))).submatrix id (castSite (C.side_step i hi)) := by
  subst k
  rfl

private theorem spin_meanMap_eq (C : ObservationChain) (hb : Odd C.b) (i : ℕ) (hi : i ≤ C.M) :
    (C.meanMap 0 (i + 1) (by omega)).submatrix (castSite (extSide_from_spin C i)) id =
      ((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i hi))) *
        smoothing (C.side 0) := by
  induction i with
  | zero =>
    rw [ObservationChain.meanMap, ObservationChain.meanMap, Matrix.mul_one]
    have hB := unit_block (C.side 0)
    rw [show ((blockAvg (C.b ^ 0) (C.side 0)).submatrix id
      (castSite (spinSide_eq C 0 (by omega)))) = _ from hB, Matrix.one_mul]
    rfl
  | succ i ih =>
    rw [ObservationChain.meanMap]
    rw [Matrix.submatrix_mul _ _ _ (profileSiteEquiv (extSide_from_spin C i)) _
      (profileSiteEquiv _).bijective]
    simp only [show (⇑(profileSiteEquiv (extSide_from_spin C i))) =
      castSite (extSide_from_spin C i) from funext (profileSiteEquiv_apply _)]
    rw [ih (by omega)]
    have hStep := step_transport C (0 + i) i (by omega) (Nat.zero_add i) (by omega)
    change (C.stepMean (0 + i + 1) _).submatrix
        (castSite (extSide_from_spin C (i + 1))) (castSite (extSide_from_spin C i)) *
        (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i (by omega)))) *
          smoothing (C.side 0)) = _
    rw [hStep, ← Matrix.mul_assoc, cast_blockAvg_comp (hb.pow) hb]
    have cast_width (a a' N L : ℕ) (ha : a = a') (hL : L = a * N) (hL' : L = a' * N) :
        (blockAvg a N).submatrix id (castSite hL) =
          (blockAvg a' N).submatrix id (castSite hL') := by
      subst a'
      rfl
    rw [cast_width _ _ _ _ (pow_succ C.b i).symm _ (spinSide_eq C (i + 1) hi)]

/-- The normalized spin-to-level block sum in Step 6. -/
public theorem spin_blockSum_eq (C : ObservationChain) (hb : Odd C.b) (i : ℕ) (hi : i ≤ C.M) :
    (C.blockSum 0 (i + 1) (by omega)).submatrix (castSite (extSide_from_spin C i)) id =
      ((C.b : ℝ) ^ i) •
        (((blockAvg (C.b ^ i) (C.side i)).submatrix id (castSite (spinSide_eq C i hi))) *
          smoothing (C.side 0)) := by
  rw [ObservationChain.blockSum]
  change (C.extEll (0 + (i + 1)) / C.extEll 0) •
    ((C.meanMap 0 (i + 1) (by omega)).submatrix (castSite (extSide_from_spin C i)) id) = _
  rw [spin_meanMap_eq C hb i hi]
  have h : C.extEll (0 + (i + 1)) / C.extEll 0 = (C.b : ℝ) ^ i := by
    rw [Nat.zero_add]
    simp only [ObservationChain.extEll, div_one]
  rw [h]
  rfl

private theorem extSide_step (C : ObservationChain) (e : ℕ) (he : e + 1 ≤ C.M) :
    C.extSide (e + 1) = C.b * C.extSide (e + 1 + 1) :=
  C.side_step e (by omega)

/-- The side ratio between non-spin observation levels. -/
public theorem block_side_ratio (C : ObservationChain) (i d : ℕ)
    (h : i + 1 + d ≤ C.M + 1) :
    C.extSide (i + 1) = C.b ^ d * C.extSide (i + 1 + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he : i + 1 + d = (i + d) + 1 := by omega
    calc
      _ = C.b ^ d * C.extSide (i + 1 + d) := ih (by omega)
      _ = C.b ^ d * (C.b * C.extSide (i + 1 + (d + 1))) := by
        have hStep := extSide_step C (i + d) (by omega)
        rw [← he] at hStep
        rw [hStep]
        rfl
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private theorem matrix_stepMean_eq (C : ObservationChain) (e : ℕ) (he : 0 < e) (h : e ≤ C.M)
    (hs : C.extSide e = C.b * C.extSide (e + 1)) :
    C.stepMean e h = (blockAvg C.b (C.extSide (e + 1))).submatrix id (castSite hs) := by
  cases e with
  | zero => omega
  | succ e => rfl

/-- The non-spin mean map is the single centered average over the
combined block width. -/
public theorem blockMeanMap_eq (C : ObservationChain) (hb : Odd C.b) (i d : ℕ)
    (h : i + 1 + d ≤ C.M + 1) :
    C.meanMap (i + 1) d h =
      (blockAvg (C.b ^ d) (C.extSide (i + 1 + d))).submatrix id (castSite (block_side_ratio C i d h)) := by
  induction d with
  | zero => exact (unit_block (C.extSide (i + 1))).symm
  | succ d ih =>
    have hStep : C.extSide (i + 1 + d) = C.b * C.extSide (i + 1 + (d + 1)) := by
      have h := extSide_step C (i + d) (by omega)
      rwa [show i + d + 1 = i + 1 + d by omega] at h
    rw [ObservationChain.meanMap, ih (by omega), matrix_stepMean_eq C _ (by omega) _ hStep,
      cast_blockAvg_comp hb.pow hb]
    have he {t t' N L : ℕ} (ht : t = t') (hL : L = t * N) (hL' : L = t' * N) :
        (blockAvg t N).submatrix id (castSite hL) = (blockAvg t' N).submatrix id (castSite hL') := by
      subst t'
      rfl
    exact he (pow_succ C.b d).symm _ _

/-- The non-spin normalized block sum is the combined centered
average multiplied by its width. -/
public theorem blockSum_eq_average (C : ObservationChain) (hb : Odd C.b) (i d : ℕ)
    (h : i + 1 + d ≤ C.M + 1) :
    C.blockSum (i + 1) d h = ((C.b : ℝ) ^ d) •
      (blockAvg (C.b ^ d) (C.extSide (i + 1 + d))).submatrix id (castSite (block_side_ratio C i d h)) := by
  have hb₀ : (0 : ℝ) < C.b := by exact_mod_cast C.b_pos
  rw [ObservationChain.blockSum, blockMeanMap_eq C hb]
  congr 1
  rw [show i + 1 + d = (i + d) + 1 by omega]
  change ((C.b : ℝ) ^ (i + d)) / ((C.b : ℝ) ^ i) = _
  rw [pow_add, mul_comm, mul_div_cancel_right₀ _ (pow_pos hb₀ _).ne']

end Phi44.Proofs.TwoGrad
