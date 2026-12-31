module

public import SigmaModel.Statements.Loc.Tiles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! Strip coordinates for `LocTileMoment` (L3231–L3234). -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.LocTileProof

variable {a k w n : ℕ} [NeZero a] [NeZero w]

abbrev Strip (k w n : ℕ) := Config (Fin (k + 1) × ZMod w) n

private def stripIndex (a : ℕ) : Fin a × Fin 2 ≃ Fin (2 * a) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm a 2))

omit [NeZero a] in
private theorem stripIndex_val (i : Fin a) (s : Fin 2) :
    (stripIndex a (i, s)).val = 2 * i.val + s.val := by
  change s.val + 2 * i.val = _
  omega

private def slabSite (a W w : ℕ) [NeZero a] [NeZero W] :
    (Fin a × Fin 2) × (Fin W × ZMod w) ≃ Site (2 * a * W) w :=
  ((stripIndex a).prodCongr (Equiv.refl (Fin W × ZMod w)))
    |>.trans ((Equiv.prodAssoc (Fin (2 * a)) (Fin W) (ZMod w)).symm)
    |>.trans ((finProdFinEquiv.trans (ZMod.finEquiv (2 * a * W)).toEquiv).prodCongr (Equiv.refl _))

omit [NeZero w] in
private theorem slabSite_apply (i : Fin a) (s : Fin 2) (j : Fin (k + 1)) (y : ZMod w) :
    slabSite a (k + 1) w ((i, s), (j, y)) =
      (((2 * i.val + s.val : ℕ) : ZMod (2 * a * (k + 1))) * (k + 1 : ℕ) + j.val, y) := by
  have h (m : ℕ) [NeZero m] (x : Fin m) : ZMod.finEquiv m x = (x.val : ZMod m) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    exact (Fin.cast_val_eq_self x).symm
  change (ZMod.finEquiv _ (finProdFinEquiv (stripIndex a (i, s), j)), y) = _
  rw [h]
  change (((j.val + (k + 1) * (stripIndex a (i, s)).val : ℕ) : ZMod (2 * a * (k + 1))), y) = _
  rw [stripIndex_val, Nat.cast_add, Nat.cast_mul]
  simp only [add_comm, mul_comm]

private def orientedSite (a k w : ℕ) [NeZero a] :
    (Fin a × Fin 2) × (Fin (k + 1) × ZMod w) ≃ Site (2 * a * (k + 1)) w :=
  let flip (p : (Fin a × Fin 2) × (Fin (k + 1) × ZMod w)) :=
    (p.1, (if p.1.2 = 0 then p.2.1 else p.2.1.rev, p.2.2))
  let invol : Function.Involutive flip := by
    rintro ⟨⟨i, s⟩, j, y⟩
    by_cases hs : s = 0 <;> simp [flip, hs]
  (Equiv.mk flip flip invol invol).trans (slabSite a (k + 1) w)

/-- Read each odd strip with its first coordinate reversed. -/
def stripPair (q : Config (Site (2 * a * (k + 1)) w) n) :
    Fin a → Strip k w n × Strip k w n :=
  fun i => (fun p => q (orientedSite a k w ((i, 0), p)),
    fun p => q (orientedSite a k w ((i, 1), p)))

omit [NeZero w] in
theorem stripPair_even (q : Config (Site (2 * a * (k + 1)) w) n)
    (i : Fin a) (j : Fin (k + 1)) (y : ZMod w) :
    (stripPair q i).1 (j, y) = q
      ((((2 * i.val : ℕ) : ZMod (2 * a * (k + 1))) * (k + 1 : ℕ) + j.val), y) := by
  change q (slabSite a (k + 1) w ((i, 0), (j, y))) = _
  rw [slabSite_apply]
  simp

omit [NeZero w] in
theorem stripPair_odd (q : Config (Site (2 * a * (k + 1)) w) n)
    (i : Fin a) (j : Fin (k + 1)) (y : ZMod w) :
    (stripPair q i).2 (j, y) = q
      ((((2 * i.val + 1 : ℕ) : ZMod (2 * a * (k + 1))) * (k + 1 : ℕ) + j.rev.val), y) := by
  change q (slabSite a (k + 1) w ((i, 1), (j.rev, y))) = _
  rw [slabSite_apply]
  rfl

private theorem preserve_curry {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.curry I J X)
      (Measure.pi fun _ : I × J => μ) (Measure.pi fun _ : I => Measure.pi fun _ : J => μ) := by
  let e := MeasurableEquiv.curry I J X
  refine (show MeasurePreserving e.symm _ _ from ?_).symm e.symm
  refine ⟨e.symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [MeasurableEquiv.map_apply]
  have hp : e.symm ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext x
    simp [e, MeasurableEquiv.curry, Function.uncurry]
  rw [hp, Measure.pi_pi, Fintype.prod_prod_type]
  simp only [Measure.pi_pi]

theorem preserve_stripPair (hn : 0 < n) :
    MeasurePreserving (stripPair (a := a) (k := k) (w := w) (n := n))
      (productUnif (Site (2 * a * (k + 1)) w) n)
      (Measure.pi fun _ =>
        (productUnif (Fin (k + 1) × ZMod w) n).prod (productUnif (Fin (k + 1) × ZMod w) n)) := by
  let _ := isProbabilityMeasure_sphUnif hn
  let S := Fin (k + 1) × ZMod w
  let σ := sphUnif n
  let μ : Measure (Config S n) := Measure.pi fun _ : S => σ
  let _ : IsProbabilityMeasure μ := by dsimp [μ, σ]; infer_instance
  let E := MeasurableEquiv.piCongrLeft (fun _ : (Fin a × Fin 2) × S => Sph n)
    (orientedSite a k w).symm
  have hE := measurePreserving_piCongrLeft (fun _ : (Fin a × Fin 2) × S => σ)
    (orientedSite a k w).symm
  have h₁ := preserve_curry (I := Fin a × Fin 2) (J := S) σ
  have h₂ := preserve_curry (I := Fin a) (J := Fin 2) μ
  have h₃ := measurePreserving_pi (fun _ : Fin a => Measure.pi fun _ : Fin 2 => μ)
    (fun _ => μ.prod μ) (fun _ => measurePreserving_piFinTwo (fun _ : Fin 2 => μ))
  have h := h₃.comp (h₂.comp (h₁.comp hE))
  simp only [productUnif]
  convert h using 1
  funext q i
  apply Prod.ext <;> funext p
  · change q (orientedSite a k w ((i, 0), p)) = E q ((i, 0), p)
    symm
    change Equiv.piCongrLeft (fun _ : (Fin a × Fin 2) × S => Sph n)
      (orientedSite a k w).symm q ((i, 0), p) = _
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : (Fin a × Fin 2) × S => Sph n)
        (orientedSite a k w).symm q
        (orientedSite a k w ((i, 0), p))
  · change q (orientedSite a k w ((i, 1), p)) = E q ((i, 1), p)
    symm
    change Equiv.piCongrLeft (fun _ : (Fin a × Fin 2) × S => Sph n)
      (orientedSite a k w).symm q ((i, 1), p) = _
    simpa only [Equiv.symm_apply_apply] using
      Equiv.piCongrLeft_apply_apply (fun _ : (Fin a × Fin 2) × S => Sph n)
        (orientedSite a k w).symm q
        (orientedSite a k w ((i, 1), p))


@[expose] noncomputable def stripInterior (β : ℝ) (x : Strip k w n) : ℝ :=
  β / 2 * (∑ j : Fin k, ∑ y, ‖(x (j.castSucc, y) : Amb n) - x (j.succ, y)‖ ^ 2) +
  β / 2 * (∑ j, ∑ y, ‖(x (j, y) : Amb n) - x (j, y + 1)‖ ^ 2)

@[expose] noncomputable def stripSeam (β : ℝ) (j : Fin (k + 1))
    (x z : Strip k w n) : ℝ :=
  β / 2 * ∑ y, ‖(x (j, y) : Amb n) - z (j, y)‖ ^ 2

omit [NeZero w] in
private theorem slabSite_step_inside (i : Fin a) (s : Fin 2) (j : Fin k) (y : ZMod w) :
    slabSite a (k + 1) w ((i, s), (j.castSucc, y)) + step _ _ 0 =
      slabSite a (k + 1) w ((i, s), (j.succ, y)) := by
  rw [slabSite_apply, slabSite_apply]
  apply Prod.ext <;> simp [step, Nat.cast_add, add_assoc]

omit [NeZero w] in
private theorem slabSite_step_even (i : Fin a) (y : ZMod w) :
    slabSite a (k + 1) w ((i, 0), (Fin.last k, y)) + step _ _ 0 =
      slabSite a (k + 1) w ((i, 1), (0, y)) := by
  rw [slabSite_apply, slabSite_apply]
  apply Prod.ext
  · simp [step, Nat.cast_add]; ring
  · simp [step]

omit [NeZero w] in
private theorem slabSite_step_odd (i : Fin a) (y : ZMod w) :
    slabSite a (k + 1) w ((i, 1), (Fin.last k, y)) + step _ _ 0 =
      slabSite a (k + 1) w ((i + 1, 0), (0, y)) := by
  let T := 2 * a * (k + 1)
  have hmod : (((i + 1).val : ℕ) : ZMod T) * (2 * (k + 1 : ℕ) : ℕ) =
      ((i.val + 1 : ℕ) : ZMod T) * (2 * (k + 1 : ℕ) : ℕ) := by
    have h := Nat.mod_add_div (i.val + 1) a
    have hv : (i + 1).val = (i.val + 1) % a := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
      simp [Fin.val_add, Nat.add_mod_mod]
    have he : (i.val + 1) * (2 * (k + 1)) =
        ((i.val + 1) % a) * (2 * (k + 1)) + T * ((i.val + 1) / a) := by
      conv_lhs => rw [← h]
      dsimp [T]
      ring
    rw [hv, ← Nat.cast_mul, ← Nat.cast_mul, he]
    rw [Nat.cast_add]
    have hz : ((T * ((i.val + 1) / a) : ℕ) : ZMod T) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hz, add_zero, Nat.cast_mul]
  rw [slabSite_apply, slabSite_apply]
  apply Prod.ext
  · simp only [step, Matrix.cons_val_zero, Prod.fst_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one, Fin.val_last, Fin.val_zero, add_zero]
    push_cast at hmod
    norm_num
    linear_combination -hmod
  · simp [step]

omit [NeZero w] in
private theorem slabSite_step_vertical (i : Fin a) (s : Fin 2) (j : Fin (k + 1)) (y : ZMod w) :
    slabSite a (k + 1) w ((i, s), (j, y)) + step _ _ 1 =
      slabSite a (k + 1) w ((i, s), (j, y + 1)) := by
  rw [slabSite_apply, slabSite_apply]
  simp [step]

omit [NeZero w] in
private theorem plain_even (q : Config (Site (2 * a * (k + 1)) w) n)
    (i : Fin a) (j : Fin (k + 1)) (y : ZMod w) :
    q (slabSite a (k + 1) w ((i, 0), (j, y))) = (stripPair q i).1 (j, y) := rfl

omit [NeZero w] in
private theorem plain_odd (q : Config (Site (2 * a * (k + 1)) w) n)
    (i : Fin a) (j : Fin (k + 1)) (y : ZMod w) :
    q (slabSite a (k + 1) w ((i, 1), (j, y))) = (stripPair q i).2 (j.rev, y) := by
  change _ = q (slabSite a (k + 1) w ((i, 1), (j.rev.rev, y)))
  rw [Fin.rev_rev]

private theorem horizontal_bonds (β : ℝ) (q : Config (Site (2 * a * (k + 1)) w) n) :
    let r := stripPair q
    (∑ x, bondEnergy β q x 0) =
      ∑ i, ((β / 2 * ∑ j : Fin k, ∑ y, ‖(r i |>.1 (j.castSucc, y) : Amb n) -
          (r i).1 (j.succ, y)‖ ^ 2) +
        (β / 2 * ∑ j : Fin k, ∑ y, ‖(r i |>.2 (j.castSucc, y) : Amb n) -
          (r i).2 (j.succ, y)‖ ^ 2) +
        stripSeam β (Fin.last k) (r i).1 (r i).2 +
        stripSeam β 0 (r (i + 1)).1 (r i).2) := by
  let r := stripPair q
  dsimp only
  rw [← Equiv.sum_comp (slabSite a (k + 1) w) (fun x => bondEnergy β q x 0)]
  simp only [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  simp only [Fin.sum_univ_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bondEnergy, slabSite_step_inside, slabSite_step_even, slabSite_step_odd,
    plain_even, plain_odd, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_zero_eq_top,
    Fin.rev_last_eq_bot, Fin.top_eq_last, bot_eq_zero]
  have hr := Equiv.sum_comp Fin.revPerm (fun j : Fin k => ∑ y,
    β / 2 * ‖((stripPair q i).2 (j.succ, y) : Amb n) -
      (stripPair q i).2 (j.castSucc, y)‖ ^ 2)
  change (∑ j : Fin k, ∑ y, β / 2 * ‖((stripPair q i).2 (j.rev.succ, y) : Amb n) -
    (stripPair q i).2 (j.rev.castSucc, y)‖ ^ 2) = _ at hr
  rw [hr]
  simp only [stripSeam, Finset.mul_sum]
  have hnorm (x y : Amb n) : ‖x - y‖ ^ 2 = ‖y - x‖ ^ 2 := by rw [norm_sub_rev]
  rw [show (∑ j : Fin k, ∑ y, β / 2 * ‖(r i |>.2 (j.succ, y) : Amb n) -
      (r i).2 (j.castSucc, y)‖ ^ 2) =
      ∑ j : Fin k, ∑ y, β / 2 * ‖(r i |>.2 (j.castSucc, y) : Amb n) -
        (r i).2 (j.succ, y)‖ ^ 2 from
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by rw [hnorm]]
  rw [show (∑ y, β / 2 * ‖(r i |>.2 (0, y) : Amb n) - (r (i + 1)).1 (0, y)‖ ^ 2) =
      ∑ y, β / 2 * ‖(r (i + 1) |>.1 (0, y) : Amb n) - (r i).2 (0, y)‖ ^ 2 from
    Finset.sum_congr rfl fun y _ => by rw [hnorm]]
  ac_rfl

private theorem vertical_bonds (β : ℝ) (q : Config (Site (2 * a * (k + 1)) w) n) :
    let r := stripPair q
    (∑ x, bondEnergy β q x 1) =
      ∑ i, ((β / 2 * ∑ j, ∑ y, ‖(r i |>.1 (j, y) : Amb n) - (r i).1 (j, y + 1)‖ ^ 2) +
        (β / 2 * ∑ j, ∑ y, ‖(r i |>.2 (j, y) : Amb n) - (r i).2 (j, y + 1)‖ ^ 2)) := by
  let r := stripPair q
  dsimp only
  rw [← Equiv.sum_comp (slabSite a (k + 1) w) (fun x => bondEnergy β q x 1)]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  have he (j : Fin (k + 1)) (y : ZMod w) :
      bondEnergy β q (slabSite a (k + 1) w ((i, 0), (j, y))) 1 =
        β / 2 * ‖((r i).1 (j, y) : Amb n) - (r i).1 (j, y + 1)‖ ^ 2 := by
    rw [bondEnergy, slabSite_step_vertical, plain_even q, plain_even q]
  have ho (j : Fin (k + 1)) (y : ZMod w) :
      bondEnergy β q (slabSite a (k + 1) w ((i, 1), (j, y))) 1 =
        β / 2 * ‖((r i).2 (j.rev, y) : Amb n) - (r i).2 (j.rev, y + 1)‖ ^ 2 := by
    rw [bondEnergy, slabSite_step_vertical, plain_odd q, plain_odd q]
  simp only [he, ho, Finset.mul_sum]
  have hr := Equiv.sum_comp Fin.revPerm (fun j : Fin (k + 1) => ∑ y,
    β / 2 * ‖((r i).2 (j, y) : Amb n) - (r i).2 (j, y + 1)‖ ^ 2)
  exact congrArg (_ + ·) hr

theorem energy_stripPair (β : ℝ) (q : Config (Site (2 * a * (k + 1)) w) n) :
    let r := stripPair q
    torusEnergy β q = ∑ i, (stripInterior β (r i).1 + stripInterior β (r i).2 +
      stripSeam β (Fin.last k) (r i).1 (r i).2 +
      stripSeam β 0 (r (i + 1)).1 (r i).2) := by
  simp only [torusEnergy, energyOn, Fin.sum_univ_two, bondsMeeting_univ,
    horizontal_bonds, vertical_bonds, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold stripInterior
  abel

section
variable {b : ℕ} [NeZero b]

/-- A strip test consists of the alternating tile tests along its second coordinate. -/
@[expose] noncomputable def stripInsertion (F : LocTileTest (k + 1) n)
    (x : Strip k (2 * b * (k + 1)) n) : ℝ≥0∞ :=
  ∏ z : ZMod (2 * b), ENNReal.ofReal (F (fun j => x (j.1,
    ((k + 1) * z.val : ℕ) + ((if z.val % 2 == 1 then k + 1 - 1 - j.2.val
      else j.2.val : ℕ) : ZMod (2 * b * (k + 1))))))

theorem measurable_stripInsertion {F : LocTileTest (k + 1) n} (hF : Measurable F) :
    Measurable (stripInsertion (b := b) F) := by
  unfold stripInsertion
  refine Finset.measurable_prod _ fun z _ => Measurable.ennreal_ofReal (hF.comp ?_)
  exact Measurable.of_eval fun j => measurable_pi_apply
    (j.1, ((k + 1) * z.val : ℕ) + ((if z.val % 2 == 1 then k + 1 - 1 - j.2.val
      else j.2.val : ℕ) : ZMod (2 * b * (k + 1))))

theorem mirror_product_stripPair (F : LocTileTest (k + 1) n)
    (q : Config (Site (2 * a * (k + 1)) (2 * b * (k + 1))) n) :
    (∏ z : Site (2 * a) (2 * b), ENNReal.ofReal (F (locMirrorTile (k + 1) 0 z q))) =
      ∏ i, (stripInsertion (b := b) F (stripPair q i).1 *
        stripInsertion (b := b) F (stripPair q i).2) := by
  let e := (stripIndex a).trans (ZMod.finEquiv (2 * a)).toEquiv
  rw [← Equiv.prod_comp (e.prodCongr (Equiv.refl (ZMod (2 * b)))) (fun z =>
    ENNReal.ofReal (F (locMirrorTile (k + 1) 0 z q)))]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, Equiv.prodCongr_apply, stripInsertion]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv (s : Fin 2) : (e (i, s)).val = 2 * i.val + s.val := by
    have hval {d : ℕ} [NeZero d] (j : Fin d) : (ZMod.finEquiv d j).val = j.val := by
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
      rfl
    rw [show (e (i, s)).val = (stripIndex a (i, s)).val from hval _, stripIndex_val]
  have hv₀ : (e (i, 0)).val = 2 * i.val := by simpa using hv 0
  have hv₁ : (e (i, 1)).val = 2 * i.val + 1 := by simpa using hv 1
  congr 1
  · refine Finset.prod_congr rfl fun z _ => ?_
    apply congrArg ENNReal.ofReal
    apply congrArg F
    funext j
    simp [locMirrorTile, locTileView, hv₀, stripPair_even, Nat.cast_mul, mul_comm]
  · refine Finset.prod_congr rfl fun z _ => ?_
    apply congrArg ENNReal.ofReal
    apply congrArg F
    funext j
    have hj : k + 1 - (j.1.val + 1) = k + 1 - 1 - j.1.val := by omega
    simp [locMirrorTile, locTileView, hv₁, stripPair_odd, Fin.val_rev, hj,
      Nat.cast_mul, mul_comm]

end

end SigmaModel.LocTileProof

