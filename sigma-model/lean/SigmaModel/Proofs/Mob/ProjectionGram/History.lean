module

public import SigmaModel.Proofs.Cost.AngleTensor.Rectangles
public import SigmaModel.Proofs.Cost.PathLength.Geometry
public import SigmaModel.Proofs.Loc.Reflection.Density
public import SigmaModel.Proofs.Mob.ProjectionGram.CellPath
public import SigmaModel.Proofs.Mob.Nested.Mean

/-! The common history and the observed spins on its child cells, L5282–L5289. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.MobProjectionGramAux

theorem cellDir_eq {t w n L k : ℕ} (ht : L ^ k ≤ t) (hw : L ^ k ≤ w)
    (a : Site t w) (q : Config (Site t w) n) :
    cellDir (L := L) k a q = meanDir q (square a (L ^ k)) := by
  unfold cellDir meanDir
  rw [MobNested.square_sum a (Or.inr ht) (Or.inr hw)]
  rfl

theorem observed_transport {n L J k : ℕ} {t w : ℕ → ℕ}
    [∀ i, NeZero (t i)] [∀ i, NeZero (w i)] [NeZero L]
    {g : ℕ → StepGrid} {b : ℕ → ℝ} {β : ℝ} {Ag : ℕ → ℝ}
    (hn : 3 ≤ n) (hk : k ≤ J) (hX : (rectChain t w).IsCompatible g J)
    (hreg : ∀ i < J, (g i).IsRegular Ag ∧ 0 < b i)
    (hs : ∀ i ≤ k, towerSide L (t k) k i = t i ∧ towerSide L (w k) k i = w i)
    (p R : ℝ≥0∞)
    (hbound : ∀ a : Site (towerSide L (t k) k k) (towerSide L (w k) k k),
      eLpNorm (fun q : (rectChain (towerSide L (t k) k) (towerSide L (w k) k)).LocHistory k n =>
        meanDir (q 0) (square (((L ^ k * a.1.val : ℕ) : ZMod _),
          ((L ^ k * a.2.val : ℕ) : ZMod _)) (L ^ k)) -
        (q (Fin.last k) a : Amb n)) p
        ((rectChain (towerSide L (t k) k) (towerSide L (w k) k)).locHistoryLaw g b β k) ≤ R) :
    ∀ a : Site (t k) (w k),
      eLpNorm (fun q : (rectChain t w).LocHistory J n =>
        meanDir (q 0) (square (((L ^ k * a.1.val : ℕ) : ZMod (t 0)),
          ((L ^ k * a.2.val : ℕ) : ZMod (w 0))) (L ^ k)) -
        (q ⟨k, Nat.lt_succ_of_le hk⟩ a : Amb n)) p
        ((rectChain t w).locHistoryLaw g b β J) ≤ R := by
  let M (T W : Fin (k+1) → ℕ) [∀ i, NeZero (T i)] [∀ i, NeZero (W i)]
      (ν : Measure (∀ i : Fin (k+1), Config (Site (T i) (W i)) n)) : Prop :=
    ∀ a : Site (T (Fin.last k)) (W (Fin.last k)),
      eLpNorm (fun q => meanDir (q 0) (square (((L ^ k * a.1.val : ℕ) : ZMod (T 0)),
        ((L ^ k * a.2.val : ℕ) : ZMod (W 0))) (L ^ k)) -
        (q (Fin.last k) a : Amb n)) p ν ≤ R
  have hp := CostAngleTensor.history_prefix_congr (n := n)
    (towerSide L (t k) k) (towerSide L (w k) k) t w hs g b β M hbound
  intro a
  let F (q : (rectChain t w).LocHistory k n) :=
    meanDir (q 0) (square (((L ^ k * a.1.val : ℕ) : ZMod (t 0)),
      ((L ^ k * a.2.val : ℕ) : ZMod (w 0))) (L ^ k)) -
      (q (Fin.last k) a : Amb n)
  have hread : Measurable (fun q : (rectChain t w).LocHistory k n => q (Fin.last k) a) :=
    (measurable_pi_apply a).comp (measurable_pi_apply (Fin.last k))
  have hF : Measurable F :=
    ((measurable_meanDir _).comp (measurable_pi_apply (0 : Fin (k+1)))).sub
      (continuous_subtype_val.measurable.comp hread)
  have hm := CostAngleTensor.prefix_eLpNorm (β := β) hn hX hreg hk F
    hF.aestronglyMeasurable p
  exact hm.trans_le (hp a)

section Fibre

variable {n L J l h : ℕ} {t w : ℕ → ℕ} [∀ i, NeZero (t i)] [∀ i, NeZero (w i)]
variable {φ : ℝ → ℝ} (hL : 0 < L)
variable (hX : (rectChain t w).IsCompatible (fun _ => ordinaryGrid φ L) J)
variable (hk : l+h ≤ J)

include hL hX hk in
theorem offset_ancestor (x : MobOffset (L ^ h)) :
    (rectChain t w).liftAncestor (fun _ => ordinaryGrid φ L) l h
      ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l))) = 0 := by
  let z : Lattice := ![(x.1.val : ℤ), (x.2.val : ℤ)]
  have he : ((rectChain t w).per l).proj z =
      ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l))) := by
    simp [rectChain, Periods.square, z]
  rw [← he, LiftBandFine.ancestor_project hL hX l h hk, LiftBandFine.ancestor_pow φ hL]
  have hz : z ∈ (ordinaryGrid φ (L^h)).block := by
    apply (ObsGrid.ordinary_mem_block φ (pow_pos hL _) _).mpr
    intro i
    fin_cases i
    · exact ⟨by simp [z], by simpa [z] using (show (x.1.val : ℤ) < (L ^ h : ℕ)
        by exact_mod_cast x.1.isLt)⟩
    · exact ⟨by simp [z], by simpa [z] using (show (x.2.val : ℤ) < (L ^ h : ℕ)
        by exact_mod_cast x.2.isLt)⟩
  rw [(ObsFold.mem_block (ordinaryGrid_isLawful φ (pow_pos hL _)) _).mp hz, map_zero]

include hL hX hk in
theorem fibre_zero_equiv (ht : L^h ≤ t l) (hw : L^h ≤ w l) :
    let S := Finset.univ.filter (fun x : Site (t l) (w l) =>
      (rectChain t w).liftAncestor (fun _ => ordinaryGrid φ L) l h x = 0)
    S = Finset.univ.image (fun x : MobOffset (L^h) =>
      ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l)))) := by
  intro S
  let f := fun x : MobOffset (L^h) => ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l)))
  have hinj : Function.Injective f := by
    intro x y he
    apply Prod.ext <;> apply Fin.ext
    · simpa [f, ZMod.val_natCast_of_lt (x.1.isLt.trans_le ht),
        ZMod.val_natCast_of_lt (y.1.isLt.trans_le ht)] using congrArg (fun z => z.1.val) he
    · simpa [f, ZMod.val_natCast_of_lt (x.2.isLt.trans_le hw),
        ZMod.val_natCast_of_lt (y.2.isLt.trans_le hw)] using congrArg (fun z => z.2.val) he
  have hsub : Finset.univ.image f ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, offset_ancestor hL hX hk y⟩
  have hcard : S.card = (L^h)^2 := by
    have hs := CostPathLength.fibre_card hL hX l h hk (0 : (rectChain t w).Grp (l+h))
    have he : (S.card : ℝ) = (L : ℝ) ^ (2 * h) := by
      convert hs using 1
      congr 1
      congr 1
      ext x
      simp [S]
    rw [mul_comm 2 h, pow_mul] at he
    exact_mod_cast he
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [hcard, Finset.card_image_of_injective _ hinj]
  simp [pow_two]

include hL hX hk in
theorem fibre_zero_average {F : Type*} [AddCommMonoid F] [SMul ℝ F]
    (ht : L^h ≤ t l) (hw : L^h ≤ w l) (f : Site (t l) (w l) → F) :
    let S := Finset.univ.filter (fun x : Site (t l) (w l) =>
      (rectChain t w).liftAncestor (fun _ => ordinaryGrid φ L) l h x = 0)
    (S.card : ℝ)⁻¹ • ∑ x ∈ S, f x =
      (Fintype.card (MobOffset (L^h)) : ℝ)⁻¹ • ∑ x : MobOffset (L^h),
        f ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l))) := by
  intro S
  let g := fun x : MobOffset (L^h) => ((x.1.val : ZMod (t l)), (x.2.val : ZMod (w l)))
  have hinj : Function.Injective g := by
    intro x y he
    apply Prod.ext <;> apply Fin.ext
    · simpa [g, ZMod.val_natCast_of_lt (x.1.isLt.trans_le ht),
        ZMod.val_natCast_of_lt (y.1.isLt.trans_le ht)] using congrArg (fun z => z.1.val) he
    · simpa [g, ZMod.val_natCast_of_lt (x.2.isLt.trans_le hw),
        ZMod.val_natCast_of_lt (y.2.isLt.trans_le hw)] using congrArg (fun z => z.2.val) he
  have he : S = Finset.univ.image g := fibre_zero_equiv hL hX hk ht hw
  rw [he, Finset.sum_image hinj.injOn, Finset.card_image_of_injective _ hinj]
  rfl

end Fibre

end SigmaModel.MobProjectionGramAux
