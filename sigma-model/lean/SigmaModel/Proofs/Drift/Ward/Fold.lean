module

public import SigmaModel.Proofs.Drift.Ward.Localization
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Common lifts and the plane limit in `DriftWardIdentity`

The first lift can be moved to an external label for the constant-slot sum.
The two anchored sums are absolutely convergent, as required at L2356.
-/

public section

namespace SigmaModel.DriftWard

noncomputable section

open Filter
open scoped Topology

abbrev squarePeriods (s : ℕ) := Periods.square (s + 3) (s + 3)

theorem square_eventually_injective (x y : Lattice) :
    ∀ᶠ s : ℕ in atTop, ((squarePeriods s).proj x = (squarePeriods s).proj y ↔ x = y) := by
  rcases eq_or_ne x y with rfl | hne
  · exact Filter.Eventually.of_forall fun _ => by simp
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ : ∃ i, (x - y) i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  filter_upwards [eventually_ge_atTop ((x - y) i).natAbs] with s hs
  refine iff_of_false (fun hxy => hi ?_) hne
  have hz : (squarePeriods s).proj (x - y) = 0 := by simp [hxy]
  have hc : (((x - y) i : ℤ) : ZMod (s + 3)) = 0 := by
    fin_cases i
    · exact congrArg Prod.fst hz
    · exact congrArg Prod.snd hz
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [Int.natAbs_natCast]
  omega

private theorem tendsto_tsum_restriction {R : Type} (f : R → ℝ)
    (hf : Summable (fun x => |f x|)) (D : ℕ → Set R) (E : Set R)
    (hE : ∀ x, ∀ᶠ s : ℕ in atTop, x ∈ D s ↔ x ∈ E) :
    Tendsto (fun s => ∑' x : D s, f x) atTop (𝓝 (∑' x : E, f x)) := by
  classical
  simp_rw [tsum_subtype]
  apply tendsto_tsum_of_dominated_convergence hf
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hE x] with s hs
    simp only [Set.indicator, hs]
  · exact Filter.Eventually.of_forall fun s x => by
      by_cases hx : x ∈ D s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

private theorem eventual_projects {k : ℕ} (I z : Fin k → Lattice) :
    ∀ᶠ s : ℕ in atTop,
      (∀ i, (squarePeriods s).proj (z i) = (squarePeriods s).proj (I i)) ↔ z = I := by
  have h := (Filter.eventually_all (ι := Fin k)).mpr
    (fun i => square_eventually_injective (z i) (I i))
  filter_upwards [h] with s hs
  exact ⟨fun h => funext fun i => (hs i).mp (h i), fun h i => (hs i).mpr (congrFun h i)⟩

private def fiberTuple {X : Type} [AddCommGroup X] (P : Periods X) {k : ℕ}
    (I : Fin k → X) :
    ((i : Fin k) → {z : Lattice // P.proj z = I i}) ≃
      {z : Fin k → Lattice // ∀ i, P.proj (z i) = I i} where
  toFun z := ⟨fun i => (z i).val, fun i => (z i).property⟩
  invFun z i := ⟨z.val i, z.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem foldTensor_at_lift {d k : ℕ} {X : Type} [AddCommGroup X] (P : Periods X)
    (T : DriftTensor d Lattice (k + 1))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (x : Lattice) (I : Fin k → X) (w : Fin (k + 1) → Amb d) :
    driftFoldTensor P T (Fin.cons (P.proj x) I) w =
      ∑' z : {z : Fin k → Lattice // ∀ i, P.proj (z i) = I i}, T (Fin.cons x z.val) w := by
  let a := P.lift (P.proj x) - x
  have ha : P.proj a = 0 := by simp [a, P.proj_lift]
  let e : {z : Fin k → Lattice // ∀ i, P.proj (z i) = I i} ≃
      {z : Fin k → Lattice // ∀ i, P.proj (z i) = I i} :=
    { toFun := fun z => ⟨fun i => a + z.val i, fun i => by simp [ha, z.property i]⟩
      invFun := fun z => ⟨fun i => z.val i - a, fun i => by simp [ha, z.property i]⟩
      left_inv := fun z => by ext i; simp [add_comm]
      right_inv := fun z => by ext i; simp }
  unfold driftFoldTensor
  simp only [Fin.cons_zero]
  rw [← ((fiberTuple P I).trans e.symm).tsum_eq
    (fun z => T (Fin.cons x z.val) w)]
  apply tsum_congr
  intro z
  let J : Fin (k + 1) → Lattice := Fin.cons x (((fiberTuple P I).trans e.symm) z).val
  have he : (fun i => a + J i) =
      (Fin.cons (α := fun _ => Lattice) (P.lift (P.proj x)) (fun i => (z i).val)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [a, J]
    · change a + ((z j).val - a) = (z j).val
      abel
  rw [← he, hT]

theorem tendsto_foldTensor {d k : ℕ}
    (T : DriftTensor d Lattice (k + 1))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (I : Fin (k + 1) → Lattice) (w : Fin (k + 1) → Amb d)
    (hs : Summable (fun z : Fin k → Lattice => |T (Fin.cons (I 0) z) w|)) :
    Tendsto (fun s => driftFoldTensor (squarePeriods s) T ((squarePeriods s).proj ∘ I) w)
      atTop (𝓝 (T I w)) := by
  have h := tendsto_tsum_restriction (fun z => T (Fin.cons (I 0) z) w) hs
    (fun s => {z | ∀ i, (squarePeriods s).proj (z i) = (squarePeriods s).proj (I i.succ)})
    {Fin.tail I} (eventual_projects (Fin.tail I))
  have hlast : (∑' z : ({Fin.tail I} : Set (Fin k → Lattice)),
      T (Fin.cons (I 0) z.val) w) = T I w := by
    classical
    rw [tsum_subtype ({Fin.tail I} : Set (Fin k → Lattice))
      (fun z => T (Fin.cons (I 0) z) w)]
    simp [Set.indicator]
  rw [hlast] at h
  apply h.congr'
  exact Filter.Eventually.of_forall fun s => by
    have he : (squarePeriods s).proj ∘ I =
        Fin.cons ((squarePeriods s).proj (I 0)) ((squarePeriods s).proj ∘ Fin.tail I) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    change _ = driftFoldTensor (squarePeriods s) T ((squarePeriods s).proj ∘ I) w
    rw [he]
    exact (foldTensor_at_lift (squarePeriods s) T hT (I 0)
      ((squarePeriods s).proj ∘ Fin.tail I) w).symm

private def fixedSlotFiber {X : Type} [AddCommGroup X] (P : Periods X)
    {n : ℕ} (I : Fin (n + 1) → Lattice) (x : X) :
    ((i : Fin (n + 1)) → {z : Lattice // P.proj z = P.proj (I i)}) ≃
      {z : {z : Fin (n + 1) → Lattice // ∀ i : Fin n,
        P.proj (z i.succ) = P.proj (I i.succ)} // P.proj (z.val 0) = x} where
  toFun z := by
    let a := I 0 - (z 0).val
    have ha : P.proj a = 0 := by simp [a, (z 0).property]
    exact ⟨⟨Fin.cons (a + P.lift x) (fun i => a + (z i.succ).val),
      fun i => by simp [ha, (z i.succ).property]⟩, by simp [ha, P.proj_lift]⟩
  invFun z := by
    let a := P.lift x - z.val.val 0
    have ha : P.proj a = 0 := by simp [a, z.property, P.proj_lift]
    refine Fin.cons ⟨a + I 0, by simp [ha]⟩
      (fun i => ⟨a + z.val.val i.succ, by simp [ha, z.val.property i]⟩)
  left_inv z := by
    funext i
    apply Subtype.ext
    refine Fin.cases ?_ (fun j => ?_) i
    all_goals simp
    all_goals abel
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    all_goals simp
    all_goals abel

@[expose] def anchoredList {n : ℕ} (p : Lattice) (z : Fin (n + 1) → Lattice) :
    Fin (n + 2) → Lattice := Fin.cons (z 0) (Fin.cons p (Fin.tail z))

theorem sum_foldTensor_at_lift {d n : ℕ} {X : Type} [AddCommGroup X] [Fintype X]
    (P : Periods X) (T : DriftTensor d Lattice (n + 2))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (I : Fin (n + 1) → Lattice) (w : Fin (n + 2) → Amb d)
    (hs : Summable (fun z : Fin (n + 1) → Lattice => |T (anchoredList (I 0) z) w|)) :
    (∑ x, driftFoldTensor P T (Fin.cons x (P.proj ∘ I)) w) =
      ∑' z : {z : Fin (n + 1) → Lattice // ∀ i : Fin n,
        P.proj (z i.succ) = P.proj (I i.succ)}, T (anchoredList (I 0) z.val) w := by
  let S := {z : Fin (n + 1) → Lattice | ∀ i : Fin n, P.proj (z i.succ) = P.proj (I i.succ)}
  let f (z : S) := T (anchoredList (I 0) z.val) w
  let π (z : S) := P.proj (z.val 0)
  have hf : Summable f := hs.of_abs.subtype S
  change _ = ∑' z : S, f z
  rw [← (hf.hasSum.tsum_fiberwise π).tsum_eq, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  unfold driftFoldTensor
  change (∑' z : (i : Fin (n + 1)) → {z : Lattice // P.proj z = P.proj (I i)},
    T (Fin.cons (P.lift x) (fun i => (z i).val)) w) =
    ∑' b : {b : S // P.proj (b.val 0) = x}, f b.val
  let e : ((i : Fin (n + 1)) → {z : Lattice // P.proj z = P.proj (I i)}) ≃
      {b : S // P.proj (b.val 0) = x} := fixedSlotFiber P I x
  rw [← e.tsum_eq (fun z => f z.val)]
  apply tsum_congr
  intro z
  let a := I 0 - (z 0).val
  let J : Fin (n + 2) → Lattice := Fin.cons (P.lift x) (fun i => (z i).val)
  have he : anchoredList (I 0) ((fixedSlotFiber P I x) z).val.val = fun i => a + J i := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp [anchoredList, a, J]
      · rfl
  exact (hT a _ w).symm.trans (congrArg (fun J => T J w) he.symm)

theorem tendsto_sum_foldTensor {d n : ℕ} (T : DriftTensor d Lattice (n + 2))
    (hT : ∀ a I w, T (fun i => a + I i) w = T I w)
    (I : Fin (n + 1) → Lattice) (w : Fin (n + 2) → Amb d)
    (hs : Summable (fun z : Fin (n + 1) → Lattice => |T (anchoredList (I 0) z) w|)) :
    Tendsto (fun s => ∑ x, driftFoldTensor (squarePeriods s) T
      (Fin.cons x ((squarePeriods s).proj ∘ I)) w) atTop
      (𝓝 (∑' x : Lattice, T (Fin.cons x I) w)) := by
  have h := tendsto_tsum_restriction (fun z => T (anchoredList (I 0) z) w) hs
    (fun s => {z | ∀ i : Fin n, (squarePeriods s).proj (z i.succ) =
      (squarePeriods s).proj (I i.succ)})
    {z | Fin.tail z = Fin.tail I} (fun z => eventual_projects (Fin.tail I) (Fin.tail z))
  let e : Lattice ≃ {z : Fin (n + 1) → Lattice // Fin.tail z = Fin.tail I} :=
    { toFun := fun x => ⟨Fin.cons x (Fin.tail I), Fin.tail_cons _ _⟩
      invFun := fun z => z.val 0
      left_inv := fun x => Fin.cons_zero x (Fin.tail I)
      right_inv := fun z => by
        apply Subtype.ext
        change Fin.cons (z.val 0) (Fin.tail I) = z.val
        exact (congrArg (Fin.cons (α := fun _ => Lattice) (z.val 0))
          z.property.symm).trans (Fin.cons_self_tail z.val) }
  have heq : (∑' z : {z : Fin (n + 1) → Lattice // Fin.tail z = Fin.tail I},
      T (anchoredList (I 0) z.val) w) = ∑' x : Lattice, T (Fin.cons x I) w := by
    rw [← e.tsum_eq (fun z => T (anchoredList (I 0) z.val) w)]
    simp [e, anchoredList]
  change Tendsto _ atTop (𝓝 (∑' z : {z : Fin (n + 1) → Lattice // Fin.tail z = Fin.tail I},
    T (anchoredList (I 0) z.val) w)) at h
  rw [heq] at h
  exact h.congr' (Filter.Eventually.of_forall fun s => (sum_foldTensor_at_lift _ T hT I w hs).symm)

theorem summable_anchoredList {d n : ℕ} {h : ℝ} {T : DriftTensor d Lattice (n + 2)}
    (hh : 0 < h) (hT : IsDriftTensor h T) (p : Lattice) (w : Fin (n + 2) → Amb d) :
    Summable (fun z : Fin (n + 1) → Lattice => |T (anchoredList p z) w|) :=
  summable_anchored hh hT w (anchoredList p) (Fin.succ 0) p (Fin.cons 0 (fun i => i.succ.succ))
    (fun _ => rfl) (fun _z i => Fin.cases rfl (fun _ => rfl) i)

end

end SigmaModel.DriftWard
