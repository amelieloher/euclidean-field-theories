module

public import SigmaModel.Defs.Density
public import SigmaModel.Defs.Obs.Torus
public import SigmaModel.Proofs.Obs.Fold.BlockSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The folded ordinary-grid averages are the observation matrix and its transpose (L763, L782). -/

public section

namespace SigmaModel.ObsFold

open scoped Matrix

private theorem index_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) (μ : Fin 2) :
    (ordinaryGrid φ L).index x μ = x μ / (L : ℤ) := by
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  have hs (i : Fin 2) : (ordinaryGrid φ L).slope x i + (L : ℤ) ^ 2 =
      L * (2 * x i + 1) := by
    obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
    fin_cases i
    · change (ordinaryGrid φ L).slope x 0 + (L : ℤ) ^ 2 = _
      rw [a]; simp [ordinaryGrid]; ring
    · change (ordinaryGrid φ L).slope x 1 + (L : ℤ) ^ 2 = _
      rw [b]; simp [ordinaryGrid]; ring
  change ((ordinaryGrid φ L).slope x μ + (L : ℤ) ^ 2) / (2 * (L : ℤ) ^ 2) = _
  rw [hs, show 2 * (L : ℤ) ^ 2 = L * (2 * L) by ring,
    Int.mul_ediv_mul_of_pos _ _ hL', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
  congr 1
  omega

theorem ordinary_mulVec (φ : ℝ → ℝ) (L : ℕ) (x : Lattice) (μ : Fin 2) :
    ((ordinaryGrid φ L).mat *ᵥ x) μ = (L : ℤ) * x μ := by
  fin_cases μ <;> simp [StepGrid.mat, ordinaryGrid, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem ordinary_mem (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (x : Lattice) :
    x ∈ (ordinaryGrid φ L).block ↔ ∀ μ, 0 ≤ x μ ∧ x μ < (L : ℤ) := by
  rw [mem_block (ordinaryGrid_isLawful φ hL)]
  have hL' : (0 : ℤ) < L := by exact_mod_cast hL
  constructor
  · intro h μ
    have hz : x μ / (L : ℤ) = 0 := (index_ordinary φ hL x μ).symm.trans (congrFun h μ)
    have ha := Int.emod_nonneg (x μ) hL'.ne'
    have hb := Int.emod_lt_of_pos (x μ) hL'
    simpa only [Int.emod_def, hz, mul_zero, sub_zero] using And.intro ha hb
  · intro h
    funext μ
    rw [index_ordinary φ hL, Int.ediv_eq_zero_of_lt (h μ).1 (h μ).2]
    rfl

private def offset (L : ℕ) (k : Fin L × Fin L) : Lattice :=
  ![((k.1 : ℕ) : ℤ), ((k.2 : ℕ) : ℤ)]

private def blockEquiv (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) :
    Fin L × Fin L ≃ (ordinaryGrid φ L).block where
  toFun k := ⟨offset L k, (ordinary_mem φ hL _).mpr (fun μ => by
    fin_cases μ
    · change 0 ≤ ((k.1 : ℕ) : ℤ) ∧ ((k.1 : ℕ) : ℤ) < L
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.1.isLt⟩
    · change 0 ≤ ((k.2 : ℕ) : ℤ) ∧ ((k.2 : ℕ) : ℤ) < L
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast k.2.isLt⟩)⟩
  invFun x :=
    let h := (ordinary_mem φ hL x.val).mp x.property
    (⟨(x.val 0).toNat, by have := (h 0).2; omega⟩,
      ⟨(x.val 1).toNat, by have := (h 1).2; omega⟩)
  left_inv k := Prod.ext (Fin.ext (by simp [offset])) (Fin.ext (by simp [offset]))
  right_inv x := Subtype.ext (by
    funext μ
    have h := (ordinary_mem φ hL x.val).mp x.property
    fin_cases μ
    · exact Int.toNat_of_nonneg (h 0).1
    · exact Int.toNat_of_nonneg (h 1).1)

private theorem weight_ordinary (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (k : Fin L × Fin L) :
    (ordinaryGrid φ L).weight (offset L k) = obsWeight φ L k := by
  let e := blockEquiv φ hL
  have hraw (k : Fin L × Fin L) : (ordinaryGrid φ L).rawWeight (offset L k) = rawWeight φ L k := by
    have hi := (mem_block (ordinaryGrid_isLawful φ hL) _).mp (e k).property
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hc (x : Lattice) (μ : Fin 2) : (ordinaryGrid φ L).coord x μ =
        ((x μ : ℝ) - ((L : ℝ) - 1) / 2) / L := by
      obtain ⟨a, b⟩ := StepGrid.slope_apply (ordinaryGrid φ L) x
      fin_cases μ
      · change ((ordinaryGrid φ L).slope x 0 : ℝ) / _ = _
        rw [a]
        simp [ordinaryGrid]
        field_simp
      · change ((ordinaryGrid φ L).slope x 1 : ℝ) / _ = _
        rw [b]
        simp [ordinaryGrid]
        field_simp
    have hi' : (ordinaryGrid φ L).index (offset L k) = 0 := hi
    rw [StepGrid.rawWeight, ite_eq_left hi', hc, hc]
    simp [rawWeight, ordinaryGrid, offset]
  unfold StepGrid.weight obsWeight
  rw [hraw, Finset.sum_subtype _ (fun _ => Iff.rfl)]
  congr 1
  exact (Fintype.sum_equiv e (rawWeight φ L) (fun z => (ordinaryGrid φ L).rawWeight z)
    (fun k => (hraw k).symm)).symm

theorem square_coarse (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] :
    (Periods.square (L * w) (L * w)).IsCoarse (ordinaryGrid φ L) (Periods.square w w) := by
  let g := ordinaryGrid φ L
  let T := Periods.square (L * w) (L * w)
  let U := Periods.square w w
  have hL : (L : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hz (m : ℕ) (x : Lattice) :
      (Periods.square m m).proj x = 0 ↔ ∀ μ, (m : ℤ) ∣ x μ := by
    change ((x 0 : ZMod m), (x 1 : ZMod m)) = (0, 0) ↔ _
    simp only [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd, Fin.forall_fin_two]
  intro x
  constructor
  · intro hx
    have hd := (hz _ x).mp hx
    have hdiv (μ : Fin 2) : (L : ℤ) ∣ x μ :=
      (dvd_mul_right (L : ℤ) (w : ℤ)).trans (by exact_mod_cast hd μ)
    refine ⟨fun μ => x μ / (L : ℤ), (hz _ _).mpr (fun μ => ?_), ?_⟩
    · apply (Int.mul_dvd_mul_iff_left hL).mp
      rw [mul_comm (L : ℤ) (x μ / (L : ℤ)), Int.ediv_mul_cancel (hdiv μ)]
      exact_mod_cast hd μ
    · funext μ
      rw [ordinary_mulVec, mul_comm, Int.ediv_mul_cancel (hdiv μ)]
  · rintro ⟨Y, hY, rfl⟩
    apply (hz _ _).mpr
    intro μ
    rw [ordinary_mulVec, Nat.cast_mul]
    exact mul_dvd_mul_left _ ((hz _ _).mp hY μ)

private theorem proj_blockSite (φ : ℝ → ℝ) {L w : ℕ} [NeZero L] [NeZero w]
    (Y : Site w w) (k : Fin L × Fin L) :
    (Periods.square (L * w) (L * w)).proj
      ((ordinaryGrid φ L).mat *ᵥ (Periods.square w w).lift Y + offset L k) = blockSite Y k := by
  let g := ordinaryGrid φ L
  let T := Periods.square (L * w) (L * w)
  let U := Periods.square w w
  let v : Lattice := ![((Y.1.val : ℕ) : ℤ), ((Y.2.val : ℕ) : ℤ)]
  have hv : U.proj v = Y := by simp [v, U, Periods.square]
  have hz : U.proj (U.lift Y - v) = 0 := by simp [map_sub, hv, U.proj_lift]
  have hm : T.proj (g.mat *ᵥ U.lift Y - g.mat *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_sub]
    exact (square_coarse φ L w _).mpr ⟨_, hz, rfl⟩
  have he : T.proj (g.mat *ᵥ U.lift Y) = T.proj (g.mat *ᵥ v) := by
    exact sub_eq_zero.mp (by simpa only [map_sub] using hm)
  change T.proj (g.mat *ᵥ U.lift Y + offset L k) = _
  rw [map_add, he, ← map_add]
  change (((g.mat *ᵥ v + offset L k) 0 : ZMod (L * w)),
    ((g.mat *ᵥ v + offset L k) 1 : ZMod (L * w))) = _
  simp [g, v, blockSite, offset, ordinary_mulVec]

private theorem fold_avg_sum {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (U : Periods H) (Y : H) (x : G) :
    foldKernel U.lift T.proj g.avg Y x =
      ∑ k ∈ g.block, if x = T.proj (g.mat *ᵥ U.lift Y + k) then g.weight k else 0 := by
  classical
  let W : Set Lattice := {v | T.proj v = x}
  change (∑' v : W, g.avg (U.lift Y) v) = _
  rw [tsum_subtype]
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ U.lift Y)
  rw [← e.tsum_eq (W.indicator (g.avg (U.lift Y)))]
  have he (k : Lattice) : W.indicator (g.avg (U.lift Y)) (e k) =
      if x = T.proj (g.mat *ᵥ U.lift Y + k) then g.weight k else 0 := by
    have ha : g.avg (U.lift Y) (e k) = g.weight k := by simp [e, StepGrid.avg]
    by_cases hh : T.proj (e k) = x
    · have h' : x = T.proj (g.mat *ᵥ U.lift Y + k) := hh.symm
      simp [Set.indicator, W, hh, h', ha]
    · have h' : x ≠ T.proj (g.mat *ᵥ U.lift Y + k) := Ne.symm hh
      rw [ite_eq_right h']
      exact Set.indicator_of_notMem (s := W) hh (g.avg (U.lift Y))
  simp only [he]
  apply tsum_eq_sum
  intro k hk
  have hz : g.index k ≠ 0 := fun h => hk ((mem_block hg k).mpr h)
  simp [StepGrid.weight, StepGrid.rawWeight, hz]

theorem square_fold_avg (φ : ℝ → ℝ) (L w : ℕ) [NeZero L] [NeZero w] :
    foldKernel (Periods.square w w).lift (Periods.square (L * w) (L * w)).proj
      (ordinaryGrid φ L).avg = obsMatrix φ L w := by
  classical
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  let g := ordinaryGrid φ L
  let e := blockEquiv φ hL
  funext Y x
  rw [fold_avg_sum (ordinaryGrid_isLawful φ hL), Finset.sum_subtype _ (fun _ => Iff.rfl)]
  unfold obsMatrix
  symm
  apply Fintype.sum_equiv e
  intro k
  change (if x = blockSite Y k then obsWeight φ L k else 0) =
    if x = (Periods.square (L * w) (L * w)).proj ((g.mat *ᵥ
      (Periods.square w w).lift Y) + offset L k) then g.weight (offset L k) else 0
  rw [proj_blockSite, weight_ordinary φ hL]

private theorem projected_block_iff {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g : StepGrid} (hg : g.IsLawful) {T : Periods G} {U : Periods H} (hTU : T.IsCoarse g U)
    (Y : H) (x : G) {k : Lattice} (hk : k ∈ g.block) :
    x = T.proj (g.mat *ᵥ U.lift Y + k) ↔
      U.proj (g.index (T.lift x)) = Y ∧ k = T.lift x - g.mat *ᵥ g.index (T.lift x) := by
  constructor
  · intro he
    have hp : T.proj (T.lift x - (g.mat *ᵥ U.lift Y + k)) = 0 := by
      rw [map_sub, T.proj_lift, ← he, sub_self]
    obtain ⟨p, hzp, hp⟩ := (hTU _).mp hp
    have hh : T.lift x = k + g.mat *ᵥ (U.lift Y + p) := by
      rw [Matrix.mulVec_add, ← hp]
      abel
    have hi : g.index (T.lift x) = U.lift Y + p := by
      rw [hh, hg.index_add, (mem_block hg k).mp hk, zero_add]
    constructor
    · rw [hi, map_add, U.proj_lift, hzp, add_zero]
    · rw [hi, hh, add_sub_cancel_right]
  · rintro ⟨h, rfl⟩
    have he : U.proj (U.lift Y - g.index (T.lift x)) = 0 := by
      rw [map_sub, U.proj_lift, h, sub_self]
    have hp : T.proj (g.mat *ᵥ (U.lift Y - g.index (T.lift x))) = 0 :=
      (hTU _).mpr ⟨_, he, rfl⟩
    rw [Matrix.mulVec_sub] at hp
    rw [show g.mat *ᵥ U.lift Y + (T.lift x - g.mat *ᵥ g.index (T.lift x)) =
        T.lift x + (g.mat *ᵥ U.lift Y - g.mat *ᵥ g.index (T.lift x)) by abel,
      map_add, T.proj_lift, hp, add_zero]

theorem fold_avg_transpose {G H : Type} [AddCommGroup G] [AddCommGroup H]
    {g : StepGrid} (hg : g.IsLawful) (T : Periods G) (U : Periods H) (hTU : T.IsCoarse g U) :
    foldKernel T.lift U.proj (kerT g.avg) = kerT (foldKernel U.lift T.proj g.avg) := by
  classical
  funext x Y
  rw [kerT, fold_avg_sum hg]
  let k := T.lift x - g.mat *ᵥ g.index (T.lift x)
  have hk : k ∈ g.block := by
    apply (mem_block hg k).mpr
    have he := hg.index_add k (g.index (T.lift x))
    change g.index (T.lift x - g.mat *ᵥ g.index (T.lift x) +
      g.mat *ᵥ g.index (T.lift x)) = _ at he
    rw [sub_add_cancel] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  by_cases h : U.proj (g.index (T.lift x)) = Y
  · change (∑' z : {z : Lattice // U.proj z = Y}, g.avg z (T.lift x)) = _
    rw [tsum_eq_single ⟨g.index (T.lift x), h⟩]
    · rw [Finset.sum_eq_single_of_mem k hk]
      · rw [ite_eq_left ((projected_block_iff hg hTU Y x hk).mpr ⟨h, rfl⟩)]
        rfl
      · intro j hj hne
        exact ite_eq_right (fun he => hne ((projected_block_iff hg hTU Y x hj).mp he).2)
    · intro z hz
      exact avg_eq_zero_of_index_ne hg (fun he => hz (Subtype.ext he.symm))
  · change (∑' z : {z : Lattice // U.proj z = Y}, g.avg z (T.lift x)) = _
    have hz (z : {z : Lattice // U.proj z = Y}) : g.avg z (T.lift x) = 0 :=
      avg_eq_zero_of_index_ne hg (fun he => h ((congrArg U.proj he).trans z.property))
    simp only [hz, tsum_zero]
    symm
    exact Finset.sum_eq_zero (fun j hj => ite_eq_right
      (fun he => h ((projected_block_iff hg hTU Y x hj).mp he).1))

end SigmaModel.ObsFold
