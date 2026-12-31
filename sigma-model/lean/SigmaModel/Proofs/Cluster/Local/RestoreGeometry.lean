module

public import SigmaModel.Proofs.Cluster.Local.LocalGeometry

/-!
# Label dependencies at the changed vertex in ScreenBadLocal
The restoration at L6153 uses only labels at corners of cells touching the vertex.
On the boundary of the square of fine radius S, the grid arcs omit the vertex.
-/

public section

namespace SigmaModel.ScreenLocal

variable {a b t w S : ℕ}

private def scaled (a S : ℕ) (v : ZMod a) : ZMod (a * S) := ↑(S * v.val)

private theorem scaled_cast [NeZero a] (z : ℤ) :
    scaled a S (z : ZMod a) = ↑((S : ℤ) * z) := by
  unfold scaled
  rw [← Int.cast_natCast, Nat.cast_mul, ZMod.val_intCast, ← sub_eq_zero, ← Int.cast_sub]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨-(z / a), ?_⟩
  rw [Nat.cast_mul]
  have hz := Int.emod_add_ediv_mul z a
  linear_combination (S : ℤ) * hz

private theorem scaled_add_intCast [NeZero a] (v : ZMod a) (z : ℤ) :
    scaled a S (v + (z : ZMod a)) = scaled a S v + ↑((S : ℤ) * z) := by
  rw [← ZMod.coe_valMinAbs v, ← Int.cast_add, scaled_cast, scaled_cast]
  simp [mul_add]

private theorem coord_from_offset [NeZero a] [NeZero (a * S)] (hS : 0 < S)
    (v : ZMod a) (u : ZMod (a * S)) :
    let d := (u - scaled a S v).valMinAbs
    ((u.val / S : ℕ) : ZMod a) = v + ↑(d / (S : ℤ)) ∧
      ((u.val % S : ℕ) : ℤ) = d % (S : ℤ) := by
  intro d
  let q : ZMod a := v + ↑(d / (S : ℤ))
  let r := (d % (S : ℤ)).toNat
  have hS' : 0 < (S : ℤ) := by exact_mod_cast hS
  have hr' : (r : ℤ) = d % (S : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hS'.ne')
  have hr : r < S := by exact_mod_cast hr'.trans_lt (Int.emod_lt_of_pos d hS')
  have hu : u = ((S * q.val + r : ℕ) : ZMod (a * S)) := by
    rw [Nat.cast_add]
    change u = scaled a S q + ↑r
    rw [show scaled a S q = scaled a S v + ↑((S : ℤ) * (d / S)) from scaled_add_intCast v _,
      add_assoc, show (r : ZMod (a * S)) = ((r : ℤ) : ZMod (a * S)) from
        (Int.cast_natCast r).symm,
      hr', ← Int.cast_add, Int.mul_ediv_add_emod]
    simp [d]
  have hsize : S * q.val + r < a * S := by
    have hq := Nat.mul_le_mul_left S (Nat.succ_le_of_lt (ZMod.val_lt q))
    rw [Nat.mul_succ, mul_comm S a] at hq
    omega
  have hval : u.val = S * q.val + r := hu ▸ ZMod.val_natCast_of_lt hsize
  constructor
  · rw [hval, Nat.mul_add_div hS, Nat.div_eq_of_lt hr, add_zero, ZMod.natCast_zmod_val]
  · rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, hr']

private theorem offset_range (hS : 0 < S) (d : ℤ) (hd : d.natAbs ≤ S) (j : ℕ)
    (hj : j ≤ 1) (hinc : j ≠ 0 → d % (S : ℤ) ≠ 0) :
    (d / (S : ℤ) + (j : ℤ)).natAbs ≤ 1 ∧
      (d.natAbs = S → (d / (S : ℤ) + (j : ℤ)).natAbs = 1) := by
  have hS' : 0 < (S : ℤ) := by exact_mod_cast hS
  by_cases he : d = (S : ℤ)
  · subst d
    have hj0 : j = 0 := by by_contra h; exact hinc h Int.emod_self
    simp [hj0, Int.ediv_self hS'.ne']
  by_cases hneg : d < 0
  · have hdiv := Int.ediv_eq_neg_one_of_neg_of_le hneg (show -d ≤ (S : ℤ) by omega)
    rw [hdiv]
    refine ⟨by omega, fun habs => ?_⟩
    have hEq : d = -(S : ℤ) := by omega
    have hj0 : j = 0 := by
      by_contra h
      exact hinc h (by simp [hEq])
    simp [hj0]
  · have hdiv := Int.ediv_eq_zero_of_lt (show 0 ≤ d by omega) (show d < (S : ℤ) by omega)
    rw [hdiv]
    exact ⟨by simpa using hj, by omega⟩

private theorem valMinAbs_intCast_of_small {m : ℕ} [NeZero m] (hm : 40 ≤ m)
    {d : ℤ} (hd : d.natAbs ≤ 1) :
    (d : ZMod m).valMinAbs = d :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by constructor <;> omega⟩

private theorem offset_corner [NeZero a] [NeZero b] (ha : 40 ≤ a) (hb : 40 ≤ b)
    (hS : 0 < S) (v : Site a b) {d₁ d₂ : ℤ}
    (hd : max d₁.natAbs d₂.natAbs ≤ S) (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1)
    (hi' : i ≠ 0 → d₁ % (S : ℤ) ≠ 0) (hj' : j ≠ 0 → d₂ % (S : ℤ) ≠ 0) :
    let z := v + (((d₁ / (S : ℤ) + (i : ℤ) : ℤ) : ZMod a),
      ((d₂ / (S : ℤ) + (j : ℤ) : ℤ) : ZMod b))
    z ∈ screenUnitBall v ∧ (max d₁.natAbs d₂.natAbs = S → z ≠ v) := by
  intro z
  have h₁ := offset_range hS d₁ ((le_max_left _ _).trans hd) i hi hi'
  have h₂ := offset_range hS d₂ ((le_max_right _ _).trans hd) j hj hj'
  have hval₁ : (z.1 - v.1).valMinAbs = d₁ / (S : ℤ) + (i : ℤ) := by
    simpa only [z, Prod.fst_add, add_sub_cancel_left] using valMinAbs_intCast_of_small ha h₁.1
  have hval₂ : (z.2 - v.2).valMinAbs = d₂ / (S : ℤ) + (j : ℤ) := by
    simpa only [z, Prod.snd_add, add_sub_cancel_left] using valMinAbs_intCast_of_small hb h₂.1
  refine ⟨?_, fun he hz => ?_⟩
  · change z ∈ Finset.univ.filter (fun y => siteMaxDist v y ≤ 1)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ScreenRouting.maxDist_comm v z, siteMaxDist, hval₁, hval₂]
    exact max_le h₁.1 h₂.1
  · have hv₁ : (z.1 - v.1).valMinAbs.natAbs = 0 := by simp [hz]
    have hv₂ : (z.2 - v.2).valMinAbs.natAbs = 0 := by simp [hz]
    rw [hval₁] at hv₁
    rw [hval₂] at hv₂
    rcases max_choice d₁.natAbs d₂.natAbs with hm | hm
    · exact zero_ne_one (hv₁.symm.trans (h₁.2 (hm.symm.trans he)))
    · exact zero_ne_one (hv₂.symm.trans (h₂.2 (hm.symm.trans he)))

/-- At a grid site in the closed square of radius S, the arc uses only labels in the unit ball.
At distance exactly S it uses labels distinct from the center. -/
theorem arc_closed_ball_dependencies [NeZero a] [NeZero b] [NeZero t] [NeZero w]
    (hT : ScreeningTorus a b S t w) (o x : Site t w) (v : Site a b)
    (hg : onScreenGrid o S x) (hx : siteMaxDist x (screenVertex o S v) ≤ S) :
    ∃ (z w' : Site a b) (τ : ℝ), z ∈ screenUnitBall v ∧ w' ∈ screenUnitBall v ∧
      (siteMaxDist x (screenVertex o S v) = S → z ≠ v ∧ w' ≠ v) ∧
      ∀ g : ScreenLabels (Site a b), screenArcAt o S g x = screenEdgeArc (g z) (g w') τ := by
  obtain ⟨hS, ha, hb, rfl, rfl⟩ := hT
  let c := screenVertex o S v
  let u := screenOwner a b o S x
  let d₁ := (x.1 - c.1).valMinAbs
  let d₂ := (x.2 - c.2).valMinAbs
  let r₁ := (x.1 - o.1).val % S
  let r₂ := (x.2 - o.2).val % S
  have h₁ : (↑((x.1 - o.1).val / S) : ZMod a) = v.1 + ↑(d₁ / (S : ℤ)) ∧
      (r₁ : ℤ) = d₁ % (S : ℤ) := by
    simpa only [d₁, c, screenVertex, Prod.fst_add, sub_add_eq_sub_sub, scaled, r₁] using
      coord_from_offset hS v.1 (x.1 - o.1)
  have h₂ : (↑((x.2 - o.2).val / S) : ZMod b) = v.2 + ↑(d₂ / (S : ℤ)) ∧
      (r₂ : ℤ) = d₂ % (S : ℤ) := by
    simpa only [d₂, c, screenVertex, Prod.snd_add, sub_add_eq_sub_sub, scaled, r₂] using
      coord_from_offset hS v.2 (x.2 - o.2)
  have hcorner (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1)
      (hi' : i ≠ 0 → r₁ ≠ 0) (hj' : j ≠ 0 → r₂ ≠ 0) :
      let z := u + ((i : ZMod a), (j : ZMod b))
      z ∈ screenUnitBall v ∧ (siteMaxDist x c = S → z ≠ v) := by
    have he : u + ((i : ZMod a), (j : ZMod b)) =
        v + (((d₁ / (S : ℤ) + (i : ℤ) : ℤ) : ZMod a),
          ((d₂ / (S : ℤ) + (j : ℤ) : ℤ) : ZMod b)) := by
      apply Prod.ext
      · simp only [u, screenOwner, Prod.fst_add, h₁.1, Int.cast_add, Int.cast_natCast, add_assoc]
      · simp only [u, screenOwner, Prod.snd_add, h₂.1, Int.cast_add, Int.cast_natCast, add_assoc]
    rw [he]
    exact offset_corner ha hb hS v hx i j hi hj
      (fun h => h₁.2 ▸ by exact_mod_cast hi' h)
      (fun h => h₂.2 ▸ by exact_mod_cast hj' h)
  have hu : u ∈ screenUnitBall v ∧ (siteMaxDist x c = S → u ≠ v) := by
    simpa [show ((0, 0) : Site a b) = 0 by rfl] using
      hcorner 0 0 (by omega) (by omega) (by simp) (by simp)
  have hg' : r₁ = 0 ∨ r₂ = 0 := by
    simpa only [r₁, r₂, onScreenGrid,
      ScreenRouting.valMinAbs_mod_zero_iff (dvd_mul_left S a),
      ScreenRouting.valMinAbs_mod_zero_iff (dvd_mul_left S b)] using hg
  by_cases hy : r₂ = 0
  · by_cases hx' : r₁ = 0
    · refine ⟨u, u, 0, hu.1, hu.1, fun h => ⟨hu.2 h, hu.2 h⟩, fun g => ?_⟩
      change (if r₂ = 0 then screenEdgeArc (g u) (g (u + (1, 0))) ((r₁ : ℝ) / S)
        else screenEdgeArc (g u) (g (u + (0, 1))) ((r₂ : ℝ) / S)) = _
      rw [ite_eq_left hy, hx', Nat.cast_zero, zero_div,
        (ScreenLabelAction.proof.1 _ _).1, (ScreenLabelAction.proof.1 _ _).1]
    · have hv := hcorner 1 0 (by omega) (by omega) (fun _ => hx') (by simp)
      refine ⟨u, u + (1, 0), (r₁ : ℝ) / S, hu.1, ?_, ?_, fun g => ?_⟩
      · simpa only [Nat.cast_one, Nat.cast_zero] using hv.1
      · intro h
        exact ⟨hu.2 h, by simpa only [Nat.cast_one, Nat.cast_zero] using hv.2 h⟩
      · simp [screenArcAt, u, r₁, show (x.2 - o.2).val % S = 0 from hy]
  · have hx' := hg'.resolve_right hy
    have hv := hcorner 0 1 (by omega) (by omega) (by simp) (fun _ => hy)
    refine ⟨u, u + (0, 1), (r₂ : ℝ) / S, hu.1, ?_, ?_, fun g => ?_⟩
    · simpa only [Nat.cast_one, Nat.cast_zero] using hv.1
    · intro h
      exact ⟨hu.2 h, by simpa only [Nat.cast_one, Nat.cast_zero] using hv.2 h⟩
    · simp [screenArcAt, u, r₂, show (x.2 - o.2).val % S ≠ 0 from hy]

end SigmaModel.ScreenLocal
