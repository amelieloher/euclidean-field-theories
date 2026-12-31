module

public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.FieldLimit.Split.CellPartition
public import SigmaModel.Proofs.FieldLimit.Weights.Cells
public import SigmaModel.Proofs.Mob.Radial.TorusRead

/-! FieldSplitIdentity, the exact centered refinement of L7917–L7921. -/

public section

open MeasureTheory
namespace SigmaModel

open Bg.Cell MobRadialBounds

namespace FieldSplitIdentity

private theorem mean_read {n R d : ℕ} [NeZero R] (hd : d ≤ R)
    (q : Config (Site R R) n) (z : Lattice) {a : ℝ} (ha : a ≠ 0) :
    a • mobMean a (square (fieldCorner R R d z) d) q =
      spinCellMean d z none (fun x => (q (Bg.reduceSite R R x) : Amb n)) := by
  change a • mobMean a (square ((Periods.square R R).proj ((d : ℤ) • z)) d) q = _
  rw [← cell_vector_read (Periods.square R R) rfl q z a hd hd]
  rw [smul_smul, mul_inv_cancel₀ ha, one_smul]
  rfl

private theorem mean_nested {n R d L : ℕ} [NeZero R]
    (hd : d ≤ R) (hparent : d * L ≤ R) (q : Config (Site R R) n)
    (z : Lattice) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    b • mobMean b (square (fieldCorner R R (d * L) z) (d * L)) q =
      ((L : ℝ) ^ 2)⁻¹ • ∑ k : Fin 2 → Fin L,
        a • mobMean a (square (fieldCorner R R d (childIndex z k)) d) q := by
  rw [mean_read hparent q z hb, ← cellMean_nested d L z, cellMean_offsets L]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  exact (mean_read hd q (childIndex z k) ha).symm

private theorem weight_sum {f : E2 → ℝ} (hf : Integrable f) {h : ℝ}
    (hh : 0 < h) {L : ℕ} (hL : 0 < L) (z : Lattice) :
    (∑ k : Fin 2 → Fin L, fieldWeight (h / L) f (childIndex z k)) = fieldWeight h f z :=
  sum_childMass hf 0 hh hL z

private theorem centered_sum {L n : ℕ} (hL : 0 < L)
    (w : (Fin 2 → Fin L) → ℝ) (b : ℝ) (hw : ∑ k, w k = b)
    (u : (Fin 2 → Fin L) → Amb n) (v : Amb n) :
    (∑ k, (w k - b / (L : ℝ) ^ 2) • (u k - v)) =
      (∑ k, w k • u k) - (b / (L : ℝ) ^ 2) • ∑ k, u k := by
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, hw, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin]
  have h : b / (L : ℝ) ^ 2 * (L : ℝ) ^ 2 = b := by
    field_simp
  rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow, smul_smul, h]
  abel

private theorem refinement {n L R d : ℕ} [NeZero R] (hL : 0 < L)
    (hd : d ≤ R) (hparent : d * L ≤ R) (q : Config (Site R R) n)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) (f : E2 → ℝ)
    (hf : Integrable f) (A : ℝ) (hsupp : ∀ x, A < ‖x‖ → f x = 0)
    {s : ℝ} (hs : 0 < s) (v : Lattice → Amb n) :
    (c * a) • (∑' y, fieldWeight (s / L) f y •
        mobMean a (square (fieldCorner R R d y) d) q) -
      (c * b) • (∑' z, fieldWeight s f z •
        mobMean b (square (fieldCorner R R (d * L) z) (d * L)) q) =
      (c * a) • ∑' z, ∑ k : Fin 2 → Fin L,
        (fieldWeight (s / L) f (childIndex z k) - fieldWeight s f z / (L : ℝ)^2) •
          (mobMean a (square (fieldCorner R R d (childIndex z k)) d) q - v z) := by
  let u (y : Lattice) := mobMean a (square (fieldCorner R R d y) d) q
  let U (z : Lattice) := mobMean b (square (fieldCorner R R (d * L) z) (d * L)) q
  let w := fieldWeight (s / L) f
  let W := fieldWeight s f
  have hw : (Function.support w).Finite := cellMass_finite_support hsupp 0 (by positivity)
  have hW : (Function.support W).Finite := cellMass_finite_support hsupp 0 hs
  have hfine : Summable (fun y => w y • u y) :=
    summable_of_hasFiniteSupport (hw.subset (Function.support_smul_subset_left w u))
  have hcoarse : Summable (fun z => W z • U z) :=
    summable_of_hasFiniteSupport (hW.subset (Function.support_smul_subset_left W U))
  let e := childEquiv hL
  have hpair : Summable (fun p : Lattice × (Fin 2 → Fin L) =>
      w (childIndex p.1 p.2) • u (childIndex p.1 p.2)) :=
    e.summable_iff.mpr hfine
  have hgroup : (∑' y, w y • u y) =
      ∑' z, ∑ k : Fin 2 → Fin L, w (childIndex z k) • u (childIndex z k) := by
    rw [← e.tsum_eq (fun y => w y • u y)]
    exact hpair.tsum_prod.trans (tsum_congr fun _ => tsum_fintype _)
  have hparent_eq (z : Lattice) :
      b • (W z • U z) =
        a • ((W z / (L : ℝ)^2) • ∑ k : Fin 2 → Fin L, u (childIndex z k)) := by
    rw [smul_comm b, show b • U z = _ from mean_nested hd hparent q z ha hb]
    rw [← Finset.smul_sum]
    simp only [smul_smul]
    congr 1
    ring
  have hscaled : Summable (fun z => a •
      ((W z / (L : ℝ)^2) • ∑ k : Fin 2 → Fin L, u (childIndex z k))) :=
    (hcoarse.const_smul b).congr hparent_eq
  change (c * a) • (∑' y, w y • u y) - (c * b) • (∑' z, W z • U z) = _
  rw [← smul_smul, ← smul_smul, ← smul_sub, hgroup]
  have hgroupSum : Summable (fun z => ∑ k : Fin 2 → Fin L,
      w (childIndex z k) • u (childIndex z k)) :=
    hpair.prod.congr fun _ => tsum_fintype _
  rw [← hgroupSum.tsum_const_smul a, ← hcoarse.tsum_const_smul b]
  simp_rw [hparent_eq]
  rw [← (hgroupSum.const_smul a).tsum_sub hscaled]
  rw [← smul_smul]
  congr 1
  rw [← tsum_const_smul'' a]
  apply tsum_congr
  intro z
  rw [← smul_sub, centered_sum hL _ _ (weight_sum hf hs hL z)]

end FieldSplitIdentity

theorem FieldSplitIdentity.proof : FieldSplitIdentity.Stmt := by
  intro n L R _ hL β r B S hβ _ hr i hi hiR hSi hSprev f A V hf v q
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hLpos : 0 < L := by omega
  have hjR : L ^ j ≤ R := (Nat.pow_le_pow_right (by omega) (Nat.le_succ j)).trans hiR
  have hparent : L ^ j * L ≤ R := by simpa only [← pow_succ] using hiR
  have hprev : j + 1 - 1 = j := by omega
  rw [hprev] at hSprev
  have ha : mobAmplitude n β (S j) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hSprev hβ) _).ne'
  have hb : mobAmplitude n β (S (j + 1)) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hSi hβ) _).ne'
  dsimp only
  rw [hprev]
  unfold fieldLevelAverage
  rw [pow_succ L j]
  have hmesh : (L : ℝ) ^ j / r = ((L : ℝ) ^ (j + 1) / r) / L := by
    rw [pow_succ]
    field_simp
  rw [hmesh]
  exact FieldSplitIdentity.refinement hLpos hjR hparent q ha hb
    _ f hf.2.1 A hf.2.2.2.2.1 (by positivity) v

end SigmaModel
