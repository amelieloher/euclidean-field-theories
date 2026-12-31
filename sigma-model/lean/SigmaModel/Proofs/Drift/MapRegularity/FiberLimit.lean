module

public import SigmaModel.Proofs.Drift.MapRegularity.QuotientLimit
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Limits over lift fibres for `DriftMapRegularity`

L2302 and L2343. On expanding squares a lift fibre converges to its
fixed plane representative. The dominated-convergence and anchored tensor
arguments were adapted from sigma-model,
`SigmaModel/Proofs/Drift/MapContraction/FoldLimit.lean`.
-/

public section

open Filter
open scoped Topology

namespace SigmaModel.DriftMapRegularity

theorem eventually_dist_square (N : ℕ → ℕ) [∀ s, NeZero (N s)]
    (hN : Tendsto N atTop atTop) (x y : Lattice) :
    ∀ᶠ s in atTop, (Periods.square (N s) (N s)).dist
      ((Periods.square (N s) (N s)).proj x) ((Periods.square (N s) (N s)).proj y) =
      euclNorm (y - x) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * euclNorm (y - x))
  filter_upwards [hN (eventually_ge_atTop M)] with s hs
  let P := Periods.square (N s) (N s)
  obtain ⟨z, hz, hn⟩ := ObsTorus.exists_shortest P (P.proj x) (P.proj y)
  have h0 : euclNorm (z - 0) ≤ euclNorm ((y - x) - 0) := by
    simp only [sub_zero, hn]
    exact ObsTorus.dist_le P (map_sub P.proj y x)
  have he := eq_of_proj_eq_of_near (N s) 0 (y - x) z
    ((map_sub P.proj y x).trans hz.symm) h0 (by
      rw [sub_zero]
      exact hM.trans_le (by exact_mod_cast hs))
  rw [← hn, ← he]

theorem eventually_same_projection (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (x y : Lattice) :
    ∀ᶠ s in atTop, (Periods.square (N s) (N s)).proj x =
      (Periods.square (N s) (N s)).proj y ↔ x = y := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * euclNorm (x - y))
  filter_upwards [hN (eventually_ge_atTop M)] with s hs
  refine ⟨fun h => ?_, congrArg _⟩
  exact eq_of_proj_eq_of_near (N s) y x y h
    (by rw [sub_self]; have h0 : euclNorm (0 : Lattice) = 0 := by simp [euclNorm]
        rw [h0]
        exact ObsTorus.euclNorm_nonneg _)
    (hM.trans_le (by exact_mod_cast hs))

theorem tendsto_fiber_sum {X : Type*} (f : X → ℝ) (hf : Summable (fun x => |f x|))
    (p : ℕ → X → Prop) (x₀ : X) (hp : ∀ x, ∀ᶠ s in atTop, p s x ↔ x = x₀) :
    Tendsto (fun s => ∑' x : {x // p s x}, f x) atTop (𝓝 (f x₀)) := by
  classical
  let F (s : ℕ) (x : X) := if p s x then f x else 0
  let g (x : X) := if x = x₀ then f x else 0
  have h (x : X) : Tendsto (fun s => F s x) atTop (𝓝 (g x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp x] with s hs
    simp [F, g, hs]
  have hb : ∀ᶠ s in atTop, ∀ x, ‖F s x‖ ≤ |f x| :=
    Eventually.of_forall fun s x => by
      by_cases hx : p s x <;> simp [F, hx, Real.norm_eq_abs]
  have hlim := tendsto_tsum_of_dominated_convergence hf h hb
  have hg : (∑' x, g x) = f x₀ := by simp [g]
  rw [hg] at hlim
  refine hlim.congr fun s => ?_
  change _ = ∑' x : (↑{x | p s x} : Type _), f x
  rw [tsum_subtype]
  exact tsum_congr fun x => by
    by_cases hx : p s x <;> simp [F, hx, Set.indicator]


private theorem eventually_same_tuple (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    {k : ℕ} (u v : Fin k → Lattice) :
    ∀ᶠ s in atTop, (∀ i, (Periods.square (N s) (N s)).proj (u i) =
      (Periods.square (N s) (N s)).proj (v i)) ↔ u = v := by
  filter_upwards [eventually_all.mpr (fun i => eventually_same_projection N hN (u i) (v i))]
    with s hs
  exact ⟨fun h => funext fun i => (hs i).mp (h i),
    fun h i => (hs i).mpr (congrFun h i)⟩

theorem tendsto_square_tensor_fold (N : ℕ → ℕ) [∀ s, NeZero (N s)]
    (hN : Tendsto N atTop atTop) {d k : ℕ} (T : DriftTensor d Lattice (k + 1))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (I : Fin (k + 1) → Lattice) (w : Fin (k + 1) → Amb d)
    (hs : Summable (fun z : Fin k → Lattice => |T (Fin.cons (I 0) z) w|)) :
    Tendsto (fun s : ℕ => driftFoldTensor (Periods.square (N s) (N s)) T
      ((Periods.square (N s) (N s)).proj ∘ I) w)
      atTop (𝓝 (T I w)) := by
  have ht := tendsto_fiber_sum (fun z => T (Fin.cons (I 0) z) w) hs
    (fun s z => ∀ i, (Periods.square (N s) (N s)).proj (z i) =
      (Periods.square (N s) (N s)).proj (I i.succ))
    (Fin.tail I) (fun z => eventually_same_tuple N hN z (Fin.tail I))
  rw [Fin.cons_self_tail] at ht
  refine ht.congr fun s => ?_
  let P := Periods.square (N s) (N s)
  let a := I 0 - P.lift (P.proj (I 0))
  have ha : P.proj a = 0 := by simp [a, P.proj_lift]
  let e : (∀ i : Fin k, {v // P.proj v = P.proj (I i.succ)}) ≃
      {z : Fin k → Lattice // ∀ i, P.proj (z i) = P.proj (I i.succ)} :=
    { toFun := fun z => ⟨fun i => a + (z i).val, fun i => by simp [ha, (z i).property]⟩
      invFun := fun z i => ⟨z.val i - a, by simp [ha, z.property i]⟩
      left_inv := fun z => funext fun i => Subtype.ext (add_sub_cancel_left _ _)
      right_inv := fun z => Subtype.ext (funext fun i => by
        change a + (z.val i - a) = z.val i
        abel) }
  change _ = driftFoldTensor P T (P.proj ∘ I) w
  unfold driftFoldTensor
  rw [← e.tsum_eq]
  apply tsum_congr
  intro z
  let J : Fin (k + 1) → Lattice := Fin.cons (P.lift (P.proj (I 0))) (fun j => (z j).val)
  have he : Fin.cons (I 0) (e z).val = fun i => a + J i := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    simp [a, J]
  rw [he, hT]
  rfl


end SigmaModel.DriftMapRegularity
