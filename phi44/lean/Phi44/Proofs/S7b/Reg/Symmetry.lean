module

public import Phi44.Defs.S7.Energy
import Phi44.Proofs.S7.Convex.Geometry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Symmetries of one renormalization step

The centered block average intertwines the fine and coarse lattice actions.
Lebesgue change of variables preserves the integral in the step (paper lines
280–284 and 1534).
-/

open Matrix MeasureTheory

namespace Phi44.Proofs

variable {b N : ℕ} [NeZero b] [NeZero N]


-- The proof uses the same reduction modulo the fine side as
-- `Phi44.Proofs.S7.Ref.ProfileTranslation`.
omit [NeZero b] in
private theorem stepReg_scale_add (u v : TorusSite N) :
    scaleSite b (u + v) = scaleSite b u + scaleSite b v := by
  funext k
  have hh : ((u k + v k).val : ZMod N) = (((u k).val + (v k).val : ℕ) : ZMod N) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub
    ((u k + v k).val : ℤ) (((u k).val + (v k).val : ℕ) : ℤ) N).mp
    (by simpa only [Int.cast_natCast] using hh)
  have he : (((u k).val + (v k).val : ℕ) : ℤ) = ((u k + v k).val : ℤ) + (N : ℤ) * l := by
    linarith only [hl]
  have hc := congrArg (fun z : ℤ => ((z * (b : ℤ) : ℤ) : ZMod (b * N))) he
  simp only [add_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hc
  have hz : (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) = 0 := by
    rw [show (N : ZMod (b * N)) * (l : ZMod (b * N)) * (b : ZMod (b * N)) =
      (((b * N : ℕ) : ZMod (b * N))) * (l : ZMod (b * N)) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  rw [hz, add_zero] at hc
  simp only [scaleSite, Pi.add_apply, Nat.cast_mul]
  simpa only [Nat.cast_add, add_mul, Pi.add_apply] using hc.symm

omit [NeZero b] [NeZero N] in
private theorem stepReg_scale_zero : scaleSite b (0 : TorusSite N) = 0 := by
  funext k
  simp only [scaleSite, Pi.zero_apply, ZMod.val_zero, zero_mul, Nat.cast_zero]

omit [NeZero b] in
private theorem stepReg_scale_neg (y : TorusSite N) : scaleSite b (-y) = -scaleSite b y := by
  apply eq_neg_of_add_eq_zero_right
  rw [← stepReg_scale_add, add_neg_cancel, stepReg_scale_zero]

omit [NeZero b] in
/-- A coarse translation moves the block by the corresponding fine translation. -/
private theorem stepReg_block_translate (a y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (y + a) (x + scaleSite b a) = blockAvg b N y x := by
  have hd : torusDistInf (x + scaleSite b a) (scaleSite b (y + a)) =
      torusDistInf x (scaleSite b y) := by
    simp only [torusDistInf, stepReg_scale_add, Pi.add_apply, cdist, add_sub_add_right_eq_sub]
  simp only [blockAvg, Matrix.of_apply, inBlock, hd]

omit [NeZero b] [NeZero N] in
/-- Coordinate permutations preserve block membership. -/
private theorem stepReg_block_permute (σ : Equiv.Perm (Fin 4))
    (y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (y ∘ σ) (x ∘ σ) = blockAvg b N y x := by
  have hs : scaleSite b (y ∘ σ) = scaleSite b y ∘ σ := rfl
  have hd : torusDistInf (x ∘ σ) (scaleSite b y ∘ σ) = torusDistInf x (scaleSite b y) := by
    unfold torusDistInf
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun k => cdist (x k) (scaleSite b y k))
        (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have h := Finset.le_sup (f := fun k => cdist ((x ∘ σ) k) ((scaleSite b y ∘ σ) k))
        (Finset.mem_univ (σ.symm i))
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  simp only [blockAvg, Matrix.of_apply, inBlock, hs, hd]

/-- The reflection of one coordinate as a permutation of the sites. -/
private def stepReg_reflect (k : Fin 4) (x : TorusSite N) : TorusSite N :=
  Function.update x k (-x k)

omit [NeZero N] in
private theorem stepReg_reflect_involutive (k : Fin 4) :
    Function.Involutive (stepReg_reflect (N := N) k) := by
  intro x
  funext j
  by_cases hj : j = k
  · subst j
    simp [stepReg_reflect]
  · simp [stepReg_reflect, Function.update_of_ne hj]

omit [NeZero b] in
private theorem stepReg_scale_reflect (k : Fin 4) (y : TorusSite N) :
    scaleSite b (stepReg_reflect k y) = stepReg_reflect k (scaleSite b y) := by
  funext j
  by_cases hj : j = k
  · subst j
    have hh := congrFun (stepReg_scale_neg (b := b) y) k
    simpa only [scaleSite, stepReg_reflect, Function.update_self, Pi.neg_apply] using hh
  · simp only [scaleSite, stepReg_reflect, Function.update_of_ne hj]

private theorem stepReg_cdist_reflect {q : ℕ} [NeZero q] (a c : ZMod q) :
    cdist (-a) (-c) = cdist a c := by
  rw [convex_cdist_eq, convex_cdist_eq, neg_sub_neg, ← neg_sub, ZMod.natAbs_valMinAbs_neg]

/-- Reflecting the block center and the fine site in the same coordinate
preserves the block coefficient. -/
private theorem stepReg_block_reflect (k : Fin 4) (y : TorusSite N) (x : TorusSite (b * N)) :
    blockAvg b N (stepReg_reflect k y) (stepReg_reflect k x) = blockAvg b N y x := by
  have hd : torusDistInf (stepReg_reflect k x) (stepReg_reflect k (scaleSite b y)) =
      torusDistInf x (scaleSite b y) := by
    unfold torusDistInf
    refine congrArg (Finset.univ.sup) (funext fun j => ?_)
    by_cases hj : j = k
    · subst j
      simp only [stepReg_reflect, Function.update_self, stepReg_cdist_reflect]
    · simp only [stepReg_reflect, Function.update_of_ne hj]
  simp only [blockAvg, Matrix.of_apply, inBlock, stepReg_scale_reflect, hd]



private theorem stepReg_block_intertwines (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b * N) ≃ TorusSite (b * N))
    (h : ∀ y x, blockAvg b N (σ y) (τ x) = blockAvg b N y x)
    (φ : TorusField (b * N)) (y : TorusSite N) :
    (blockAvg b N *ᵥ (fun x => φ (τ x))) y = (blockAvg b N *ᵥ φ) (σ y) := by
  simp only [mulVec, dotProduct]
  simp_rw [← h y]
  exact τ.sum_comp (fun x => blockAvg b N (σ y) x * φ x)

/-- A symmetry of the energy compatible with the block map descends to
the slice log-normalizer. -/
private theorem stepReg_rgStep_equiv (σ : TorusSite N ≃ TorusSite N)
    (τ : TorusSite (b * N) ≃ TorusSite (b * N))
    (hblock : ∀ y x, blockAvg b N (σ y) (τ x) = blockAvg b N y x)
    {H : TorusField (b * N) → ℝ} (hH : ∀ φ, H (fun x => φ (τ x)) = H φ)
    (_hD : StepDomain b N H) (φ' : TorusField N) : rgStep b N H (fun y => φ' (σ y)) = rgStep b N H φ' := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : TorusSite (b * N) => ℝ) τ.symm
  have he (φ : TorusField (b * N)) : e φ = fun x => φ (τ x) := by
    funext x
    obtain ⟨y, rfl⟩ := τ.symm.surjective x
    simp only [e, MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
  have hp := volume_measurePreserving_piCongrLeft (fun _ : TorusSite (b * N) => ℝ) τ.symm
  simp only [rgStep_eq_neg_log_integral_stepKernel b N H _hD, stepKernel]
  congr 2
  calc
    _ = ∫ φ, Real.exp (-H (e φ) - (1 / 2) *
        ∑ y, ((blockAvg b N *ᵥ e φ) y - φ' (σ y))^2) := (hp.integral_comp' _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with φ
      rw [he, hH]
      simp_rw [stepReg_block_intertwines σ τ hblock]
      rw [σ.sum_comp (fun y => ((blockAvg b N *ᵥ φ) y - φ' y)^2)]

/-- Negating the fields at both levels preserves the RG slice. -/
public theorem stepReg_rgStep_even {H : TorusField (b * N) → ℝ}
    (hH : ∀ φ, H (-φ) = H φ) (_hD : StepDomain b N H) (φ' : TorusField N) :
    rgStep b N H (-φ') = rgStep b N H φ' := by
  simp only [rgStep_eq_neg_log_integral_stepKernel b N H _hD, stepKernel]
  congr 2
  have : (volume : Measure (TorusField (b * N))).IsNegInvariant := ⟨by
    change Measure.map (fun x : TorusField (b * N) => -x) volume = volume
    let A : Matrix (TorusSite (b * N)) (TorusSite (b * N)) ℝ := -1
    have hA : det A ≠ 0 := by simp [A, det_neg]
    have he : ⇑(Matrix.toLin' A) = fun x : TorusField (b * N) => -x := by
      funext x
      change A *ᵥ x = -x
      simp only [A, neg_mulVec, one_mulVec]
    rw [← he, Real.map_matrix_volume_pi_eq_smul_volume_pi hA]
    simp [A, det_neg, abs_inv, abs_pow]⟩
  let f (φ : TorusField (b * N)) := Real.exp (-H φ - (1 / 2) *
    ∑ y, ((blockAvg b N *ᵥ φ) y - (-φ') y)^2)
  calc
    _ = ∫ φ, f (-φ) := (integral_neg_eq_self f volume).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with φ
      simp only [f, hH, Matrix.mulVec_neg, Pi.neg_apply, neg_sub_neg]
      congr 3
      refine Finset.sum_congr rfl fun y _ => ?_
      ring



/-- Pullback by a permutation of the coordinate axes. -/
private def stepReg_axisEquiv (σ : Equiv.Perm (Fin 4)) : TorusSite N ≃ TorusSite N where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Site reflection as an equivalence. -/
private def stepReg_reflectEquiv (k : Fin 4) : TorusSite N ≃ TorusSite N :=
  ⟨stepReg_reflect k, stepReg_reflect k, stepReg_reflect_involutive k, stepReg_reflect_involutive k⟩

/-- The block pushforward preserves the lattice symmetries of the energy. -/
public theorem stepReg_rgStep_lattice {H : TorusField (b * N) → ℝ} (hH : IsLatticeSymmetric H)
    (hD : StepDomain b N H) :
    IsLatticeSymmetric (rgStep b N H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a φ
    exact stepReg_rgStep_equiv (Equiv.addRight a) (Equiv.addRight (scaleSite b a))
      (stepReg_block_translate a) (hH.1 _) hD φ
  · intro σ φ
    exact stepReg_rgStep_equiv (stepReg_axisEquiv σ) (stepReg_axisEquiv σ)
      (stepReg_block_permute σ) (hH.2.1 σ) hD φ
  · intro k φ
    exact stepReg_rgStep_equiv (stepReg_reflectEquiv k) (stepReg_reflectEquiv k)
      (stepReg_block_reflect k) (hH.2.2 k) hD φ

end Phi44.Proofs
