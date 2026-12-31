module

public import SigmaModel.Statements.Drift.Map
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# DriftMapContraction, L2277 and L2416

The energy-jet identity on square tori determines the localized initial jet.
The square-fold limits recover the individual entries.
-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapContraction

abbrev jetPeriods (s : ℕ) : Periods (Site (s + 3) (s + 3)) :=
  Periods.square (s + 3) (s + 3)

private theorem eventually_same_projection (u v : Lattice) :
    ∀ᶠ s : ℕ in atTop, (jetPeriods s).proj u = (jetPeriods s).proj v ↔ u = v := by
  by_cases huv : u = v
  · simp [huv]
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, u i ≠ v i := by
    by_contra! h
    exact huv (funext h)
  filter_upwards [eventually_ge_atTop (u i - v i).natAbs] with s hs
  refine iff_of_false (fun huv' => hi ?_) huv
  have hzero : (jetPeriods s).proj (u - v) = 0 := by simp [huv']
  have hz : ((↑((u - v) i) : ZMod (s + 3))) = 0 := by
    fin_cases i
    · exact congrArg Prod.fst hzero
    · exact congrArg Prod.snd hzero
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hlt : ((u - v) i).natAbs < (s + 3 : ℤ).natAbs := by
    have he : (s + 3 : ℤ) = ((s + 3 : ℕ) : ℤ) := by norm_cast
    rw [he, Int.natAbs_natCast]
    exact hs.trans_lt (by omega)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)

private theorem tendsto_fiber_sum {X : Type*} (f : X → ℝ) (hf : Summable (fun x => |f x|))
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

theorem tendsto_square_foldKernel (κ : Lattice → ℝ) (hκ : Summable (fun x => |κ x|))
    (x y : Lattice) :
    Tendsto (fun s : ℕ => foldKernel (jetPeriods s).lift (jetPeriods s).proj (convKer κ)
      ((jetPeriods s).proj x) ((jetPeriods s).proj y)) atTop (𝓝 (κ (y - x))) := by
  refine (tendsto_fiber_sum κ hκ
    (fun s z => (jetPeriods s).proj z = (jetPeriods s).proj (y - x)) (y - x)
    (fun z => eventually_same_projection z (y - x))).congr fun s => ?_
  let P := jetPeriods s
  let a := P.lift (P.proj x)
  let e : {z // P.proj z = P.proj (y - x)} ≃ {z // P.proj z = P.proj y} :=
    { toFun := fun z => ⟨z.val + a, by simp [z.property, a, P.proj_lift]⟩
      invFun := fun z => ⟨z.val - a, by simp [z.property, a, P.proj_lift]⟩
      left_inv := fun z => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun z => Subtype.ext (sub_add_cancel _ _) }
  change _ = foldKernel P.lift P.proj (convKer κ) (P.proj x) (P.proj y)
  unfold foldKernel
  rw [← e.tsum_eq]
  exact tsum_congr fun z => by simp [e, convKer, a]

private theorem eventually_same_tuple {k : ℕ} (u v : Fin k → Lattice) :
    ∀ᶠ s : ℕ in atTop, (∀ i, (jetPeriods s).proj (u i) = (jetPeriods s).proj (v i)) ↔ u = v := by
  have h := (Filter.eventually_all (ι := Fin k)).mpr
    (fun i => eventually_same_projection (u i) (v i))
  filter_upwards [h] with s hs
  exact ⟨fun h => funext fun i => (hs i).mp (h i),
    fun h i => (hs i).mpr (congrFun h i)⟩

theorem tendsto_square_foldTensor {d k : ℕ} (T : DriftTensor d Lattice (k + 1))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (I : Fin (k + 1) → Lattice) (w : Fin (k + 1) → Amb d)
    (hs : Summable (fun z : Fin k → Lattice => |T (Fin.cons (I 0) z) w|)) :
    Tendsto (fun s : ℕ => driftFoldTensor (jetPeriods s) T ((jetPeriods s).proj ∘ I) w)
      atTop (𝓝 (T I w)) := by
  have ht := tendsto_fiber_sum (fun z => T (Fin.cons (I 0) z) w) hs
    (fun s z => ∀ i, (jetPeriods s).proj (z i) = (jetPeriods s).proj (I i.succ))
    (Fin.tail I) (fun z => eventually_same_tuple z (Fin.tail I))
  rw [Fin.cons_self_tail] at ht
  refine ht.congr fun s => ?_
  let P := jetPeriods s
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

end SigmaModel.DriftMapContraction