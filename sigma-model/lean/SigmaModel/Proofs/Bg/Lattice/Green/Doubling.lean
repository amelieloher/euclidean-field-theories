module

public import SigmaModel.Proofs.Bg.Lattice.Green.Inverse

/-!
# Doubling identity for the square torus Green function

Proves `TorusGreenDoubling` by summing the Green equation over the four lifts
and using its mean-zero normalization (L2513, L2578 and L2612).
-/

public section

open scoped BigOperators Matrix
open Finset

namespace SigmaModel.Bg

open TorusGreenLemmas

private def halve (s : ℕ) : ZMod (2 * s) →+* ZMod s :=
  ZMod.castHom ⟨2, Nat.mul_comm 2 s⟩ _

private def dropPeriod (s : ℕ) : Site (2 * s) (2 * s) →+ Site s s where
  toFun y := (halve s y.1, halve s y.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

private theorem drop_reduce (s : ℕ) (x : Lattice) :
    dropPeriod s (reduceSite (2 * s) (2 * s) x) = reduceSite s s x := by
  exact Prod.ext (map_intCast (halve s) _) (map_intCast (halve s) _)

private theorem drop_step (s : ℕ) (i : Fin 2) :
    dropPeriod s (step (2 * s) (2 * s) i) = step s s i := by
  rw [← reduce_step, drop_reduce, reduce_step]

private theorem lift_coordinate {s : ℕ} [NeZero s] [NeZero (2 * s)]
    (a : ZMod (2 * s)) :
    halve s a = 0 ↔ ∃ u : Fin 2, a = ((s * (u : ℕ) : ℕ) : ZMod (2 * s)) := by
  constructor
  · intro ha
    have hmod : a.val % s = 0 := by
      have he : ((a.val : ℕ) : ZMod s) = 0 := by
        rw [← map_natCast (halve s), ZMod.natCast_zmod_val, ha]
      simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val he
    have hlt : a.val / s < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos s)).mpr (ZMod.val_lt a)
    refine ⟨⟨a.val / s, hlt⟩, ?_⟩
    change a = ((s * (a.val / s) : ℕ) : ZMod (2 * s))
    rw [show s * (a.val / s) = a.val by simpa [hmod] using Nat.div_add_mod a.val s,
      ZMod.natCast_zmod_val]
  · rintro ⟨u, rfl⟩
    rw [map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem digit_injective {s : ℕ} [NeZero s] [NeZero (2 * s)] :
    Function.Injective (fun u : Fin 2 => ((s * (u : ℕ) : ℕ) : ZMod (2 * s))) := by
  intro u v huv
  have hb (i : Fin 2) : s * (i : ℕ) < 2 * s := by
    rw [Nat.mul_comm 2 s]
    exact Nat.mul_lt_mul_of_pos_left i.isLt (NeZero.pos s)
  have hval := congrArg ZMod.val huv
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (hb u), Nat.mod_eq_of_lt (hb v)] at hval
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (NeZero.pos s) hval)

private def liftAt (s : ℕ) (x : Lattice) (u : Fin 2 → Fin 2) : Site (2 * s) (2 * s) :=
  reduceSite (2 * s) (2 * s) (x + fun i => (s : ℤ) * ((u i : ℕ) : ℤ))

private theorem liftAt_eq (s : ℕ) (x : Lattice) (u : Fin 2 → Fin 2) :
    liftAt s x u = reduceSite (2 * s) (2 * s) x +
      (((s * (u 0 : ℕ) : ℕ) : ZMod (2 * s)), ((s * (u 1 : ℕ) : ℕ) : ZMod (2 * s))) := by
  simp [liftAt, map_add, reduceSite]

private theorem liftAt_inj {s : ℕ} [NeZero s] [NeZero (2 * s)] (x : Lattice) :
    Function.Injective (liftAt s x) := by
  intro u v h
  simp only [liftAt_eq, add_right_inj] at h
  funext i
  fin_cases i
  · exact digit_injective (congrArg Prod.fst h)
  · exact digit_injective (congrArg Prod.snd h)

private theorem liftAt_drop (s : ℕ) [NeZero s] [NeZero (2 * s)] (x : Lattice)
    (u : Fin 2 → Fin 2) : dropPeriod s (liftAt s x u) = reduceSite s s x := by
  rw [liftAt_eq, map_add, drop_reduce]
  have hd (i : Fin 2) : halve s ((s * (i : ℕ) : ℕ) : ZMod (2 * s)) = 0 :=
    lift_coordinate _ |>.mpr ⟨i, rfl⟩
  rw [show dropPeriod s (_, _) = 0 by exact Prod.ext (hd (u 0)) (hd (u 1)), add_zero]

private theorem liftAt_surj {s : ℕ} [NeZero s] [NeZero (2 * s)] (x : Lattice)
    (y : Site (2 * s) (2 * s)) (hy : dropPeriod s y = reduceSite s s x) :
    ∃ u, liftAt s x u = y := by
  let d := y - reduceSite (2 * s) (2 * s) x
  have hd : dropPeriod s d = 0 := by
    dsimp only [d]
    rw [map_sub, drop_reduce, hy, sub_self]
  obtain ⟨u, hu⟩ := (lift_coordinate d.1).mp (congrArg Prod.fst hd)
  obtain ⟨v, hv⟩ := (lift_coordinate d.2).mp (congrArg Prod.snd hd)
  refine ⟨![u, v], ?_⟩
  rw [liftAt_eq]
  change reduceSite (2 * s) (2 * s) x +
    (((s * (u : ℕ) : ℕ) : ZMod (2 * s)), ((s * (v : ℕ) : ℕ) : ZMod (2 * s))) = y
  rw [← hu, ← hv]
  change reduceSite (2 * s) (2 * s) x + d = y
  simp [d, add_sub_cancel]

private noncomputable def pushGreen (s : ℕ) [NeZero s] [NeZero (2 * s)]
    (f : Site (2 * s) (2 * s) → ℝ) (x : Site s s) : ℝ :=
  ∑ y : Site (2 * s) (2 * s), if dropPeriod s y = x then f y else 0

private theorem pushGreen_lifts {s : ℕ} [NeZero s] [NeZero (2 * s)]
    (f : Site (2 * s) (2 * s) → ℝ) (x : Lattice) :
    pushGreen s f (reduceSite s s x) = ∑ u, f (liftAt s x u) := by
  rw [pushGreen, ← sum_filter]
  symm
  apply sum_bij (fun u _ => liftAt s x u)
  · intro u _
    simp [liftAt_drop]
  · intro u _ v _ h
    exact liftAt_inj x h
  · intro y hy
    obtain ⟨u, hu⟩ := liftAt_surj x y (mem_filter.mp hy).2
    exact ⟨u, mem_univ _, hu⟩
  · intros
    rfl

private theorem pushGreen_translate {s : ℕ} [NeZero s] [NeZero (2 * s)]
    (f : Site (2 * s) (2 * s) → ℝ) (x : Site s s) (z : Site (2 * s) (2 * s)) :
    pushGreen s f (x + dropPeriod s z) = pushGreen s (fun y => f (y + z)) x := by
  unfold pushGreen
  rw [← Equiv.sum_comp (Equiv.addRight z)
    (fun y => if dropPeriod s y = x + dropPeriod s z then f y else 0)]
  change (∑ y : Site (2 * s) (2 * s),
    if dropPeriod s (y + z) = x + dropPeriod s z then f (y + z) else 0) = _
  simp only [map_add, add_left_inj]

private theorem laplacian_pushGreen {s : ℕ} [NeZero s] [NeZero (2 * s)]
    (f : Site (2 * s) (2 * s) → ℝ) (x : Site s s) :
    laplacian (pushGreen s f) x = pushGreen s (laplacian f) x := by
  unfold laplacian
  have hshift (z : Site (2 * s) (2 * s)) :
      pushGreen s f (x + dropPeriod s z) = pushGreen s (fun y => f (y + z)) x :=
    pushGreen_translate f x z
  have hpos (i : Fin 2) := hshift (step (2 * s) (2 * s) i)
  have hneg (i : Fin 2) := hshift (-step (2 * s) (2 * s) i)
  simp only [map_neg, drop_step, ← sub_eq_add_neg] at hpos hneg
  simp only [hpos, hneg]
  unfold pushGreen
  simp_rw [mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  by_cases hy : dropPeriod s y = x <;> simp [hy, sub_eq_add_neg]

private theorem pushGreen_laplacian_green {s : ℕ} [NeZero s] [NeZero (2 * s)] (x : Site s s) :
    pushGreen s (laplacian torusGreen) x =
      (if x = 0 then 1 else 0) - ((s : ℝ) * s)⁻¹ := by
  have hcount : pushGreen s (fun _ => 1) x = 4 := by
    rw [← reduce_centered x, pushGreen_lifts]
    norm_num [Fintype.card_fun]
  have harea : (4 : ℝ) * (((2 * s : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ))⁻¹ =
      ((s : ℝ) * s)⁻¹ := by
    push_cast
    have hs : (s : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne s
    field_simp
    norm_num
  have hδ : (∑ y : Site (2 * s) (2 * s),
      if dropPeriod s y = x then (if y = 0 then (1 : ℝ) else 0) else 0) =
      if x = 0 then 1 else 0 := by
    calc
      _ = ∑ y : Site (2 * s) (2 * s),
          if y = 0 then (if dropPeriod s y = x then (1 : ℝ) else 0) else 0 := by
        exact sum_congr rfl fun y _ => by by_cases hy : y = 0 <;> simp [hy]
      _ = _ := by simp [eq_comm]
  calc
    _ = (∑ y : Site (2 * s) (2 * s),
        if dropPeriod s y = x then (if y = 0 then (1 : ℝ) else 0) else 0) -
        pushGreen s (fun _ => 1) x * (((2 * s : ℕ) : ℝ) * ((2 * s : ℕ) : ℝ))⁻¹ := by
      unfold pushGreen
      rw [sum_mul, ← sum_sub_distrib]
      apply sum_congr rfl
      intro y _
      by_cases hy : dropPeriod s y = x <;> simp [hy, laplacian_green]
    _ = _ := by rw [hδ, hcount, harea]

theorem TorusGreenDoubling.proof : TorusGreenDoubling.Stmt := by
  intro s _ _ _ x
  let f : Site (2 * s) (2 * s) → ℝ := torusGreen
  have hm : (∑ y, pushGreen s f y) = 0 := by
    rw [show (∑ y, pushGreen s f y) = ∑ y, f y by
      unfold pushGreen
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by simp]
    exact green_mean
  have hf (y : Site s s) : laplacian (pushGreen s f) y = laplacian torusGreen y := by
    rw [laplacian_pushGreen, laplacian_green]
    exact pushGreen_laplacian_green y
  have he := laplacian_mean_zero_inj torusGreen (pushGreen s f) green_mean hm (fun y => (hf y).symm)
  change torusGreen (reduceSite s s x) = ∑ u, f (liftAt s x u)
  rw [he, pushGreen_lifts]

end SigmaModel.Bg
