module

public import SigmaModel.Statements.Drift.Map
import Mathlib.Analysis.Normed.Group.Tannery

/-! For `DriftPlaneMap`, the folded scalar coefficients converge entrywise (L2302, L2317–2332). -/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftPlaneMap

private theorem eventually_proj_eq_iff (x y : Lattice) :
    ∀ᶠ s : ℕ in atTop,
      (Periods.square (s + 3) (s + 3)).proj x =
        (Periods.square (s + 3) (s + 3)).proj y ↔ x = y := by
  by_cases h : x = y
  · simp [h]
  have hxy : ∃ i : Fin 2, x i ≠ y i := by
    by_contra! hn
    exact h (funext hn)
  obtain ⟨i, hi⟩ := hxy
  filter_upwards [eventually_ge_atTop (x i - y i).natAbs] with s hs
  refine iff_of_false (fun he => ?_) h
  have hd (i : Fin 2) : ((x i : ZMod (s + 3)) = (y i : ZMod (s + 3))) := by
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hzero : ((↑(x i - y i) : ZMod (s + 3))) = 0 := by
    rw [Int.cast_sub, hd i, sub_self]
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) (s + 3)).mp hzero
  have hle := Int.natAbs_dvd_natAbs.mpr hdiv
  have hb := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hi)) hle
  simp only [Int.natAbs_natCast] at hb
  omega

private theorem fold_convKernel {G : Type} [AddCommGroup G] (P : Periods G)
    (κ : Lattice → ℝ) (x y : Lattice) :
    foldKernel P.lift P.proj (convKer κ) (P.proj x) (P.proj y) =
      ∑' z : {z : Lattice // P.proj z = P.proj (y - x)}, κ z := by
  let a := P.lift (P.proj x)
  let e : {z : Lattice // P.proj z = P.proj (y - x)} ≃
      {z : Lattice // P.proj z = P.proj y} :=
    { toFun := fun z => ⟨z.val + a, by simp [map_add, z.property, a, P.proj_lift]⟩
      invFun := fun z => ⟨z.val - a, by simp [map_sub, z.property, a, P.proj_lift]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun z => Subtype.ext (sub_add_cancel _ _) }
  unfold foldKernel
  rw [← e.tsum_eq]
  exact tsum_congr fun z => by simp [e, convKer, a]

theorem tendsto_fold_convKernel (κ : Lattice → ℝ) (hκ : Summable (fun z => |κ z|))
    (x y : Lattice) :
    Tendsto (fun s : ℕ =>
      let P := Periods.square (s + 3) (s + 3)
      foldKernel P.lift P.proj (convKer κ) (P.proj x) (P.proj y)) atTop (𝓝 (κ (y - x))) := by
  classical
  let f (s : ℕ) (z : Lattice) :=
    if (Periods.square (s + 3) (s + 3)).proj z =
        (Periods.square (s + 3) (s + 3)).proj (y - x) then κ z else 0
  let g (z : Lattice) := if z = y - x then κ z else 0
  have h (z : Lattice) : Tendsto (fun s => f s z) atTop (𝓝 (g z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_proj_eq_iff z (y - x)] with s hs
    simp only [f, g, hs]
  have hb : ∀ᶠ s in atTop, ∀ z, ‖f s z‖ ≤ |κ z| := by
    refine Eventually.of_forall fun s z => ?_
    simp only [f, Real.norm_eq_abs]
    split_ifs <;> simp
  have ht := tendsto_tsum_of_dominated_convergence hκ h hb
  have hg : (∑' z, g z) = κ (y - x) := by
    rw [tsum_eq_single (y - x) (fun z hz => ite_eq_right hz)]
    exact ite_eq_left rfl
  rw [hg] at ht
  refine ht.congr fun s => ?_
  rw [fold_convKernel]
  let E : Set Lattice := {z | (Periods.square (s + 3) (s + 3)).proj z =
    (Periods.square (s + 3) (s + 3)).proj (y - x)}
  refine (tsum_congr (f := f s) (g := E.indicator κ) fun z => ?_).trans
    (tsum_subtype E κ).symm
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz, show f s z = κ z from ite_eq_left hz]
  · rw [Set.indicator_of_notMem hz, show f s z = 0 from ite_eq_right hz]

end SigmaModel.DriftPlaneMap

