module

public import SigmaModel.Proofs.Mob.UpperProfile.Estimates

/-! Counting the boundary strip and the bulk contributions in L5656–L5659. -/

public section

namespace SigmaModel.MobUpperProfile

open FiniteDifferences Classical

noncomputable section

/-- Sites far enough from each of the four sides for the cutoff and its neighbours to be one. -/
@[expose] def core (o : Lattice) (s : ℕ) (r : ℝ) (x : Lattice) : Prop :=
  ∀ i, 8 * r ≤ ((x - o) i : ℝ) + 1 ∧ 8 * r ≤ (s : ℝ) - (x - o) i

private theorem axis_cases (i j : Fin 2) : j = i ∨ j = 1 - i := by
  fin_cases i <;> fin_cases j <;> decide

private theorem strip_side_count (o : Lattice) (s : ℕ) (r : ℝ) (i : Fin 2)
    (rev : Bool) :
    let dist := fun x : Lattice =>
      if rev then (s : ℤ) - 1 - (x - o) i else (x - o) i
    ((planeBox o s).filter fun x => (dist x : ℝ) < 8 * r).card ≤ ⌈8 * r⌉₊ * s := by
  classical
  dsimp only
  let d (x : Lattice) : ℤ := if rev then (s : ℤ) - 1 - (x - o) i else (x - o) i
  let T := (planeBox o s).filter fun x => (d x : ℝ) < 8 * r
  let p (x : Lattice) : ℕ × ℕ := ((d x).toNat, ((x - o) (1-i)).toNat)
  have hnon (x : Lattice) (hx : x ∈ planeBox o s) : 0 ≤ d x := by
    obtain ⟨h0, h1⟩ := mem_planeBox.mp hx i
    change 0 ≤ (if rev then (s : ℤ) - 1 - (x - o) i else (x - o) i)
    split <;> omega
  have hcard : T.card ≤ (Finset.range ⌈8 * r⌉₊ ×ˢ Finset.range s).card := by
    refine Finset.card_le_card_of_injOn p ?_ ?_
    · intro x hx
      have hx' := Finset.mem_filter.mp hx
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      constructor
      · rw [Nat.lt_ceil]
        change ((d x).toNat : ℝ) < 8 * r
        exact_mod_cast (show ((d x).toNat : ℤ) = d x from
          Int.toNat_of_nonneg (hnon x hx'.1)) ▸ hx'.2
      · exact (Int.toNat_lt (mem_planeBox.mp hx'.1 _).1).mpr (mem_planeBox.mp hx'.1 _).2
    · intro x hx y hy h
      have hx' := (Finset.mem_filter.mp hx).1
      have hy' := (Finset.mem_filter.mp hy).1
      have h0 := congrArg (fun t : ℕ × ℕ => (t.1 : ℤ)) h
      have h1 := congrArg (fun t : ℕ × ℕ => (t.2 : ℤ)) h
      change ((d x).toNat : ℤ) = (d y).toNat at h0
      change (((x - o) (1-i)).toNat : ℤ) = ((y - o) (1-i)).toNat at h1
      rw [Int.toNat_of_nonneg (hnon x hx'), Int.toNat_of_nonneg (hnon y hy')] at h0
      rw [Int.toNat_of_nonneg (mem_planeBox.mp hx' _).1,
        Int.toNat_of_nonneg (mem_planeBox.mp hy' _).1] at h1
      have h' : x - o = y - o := by
        funext j
        rcases axis_cases i j with rfl | rfl
        · change (if rev then (s : ℤ) - 1 - (x - o) j else (x - o) j) =
            (if rev then (s : ℤ) - 1 - (y - o) j else (y - o) j) at h0
          cases rev <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0 <;> omega
        · exact h1
      exact sub_left_injective h'
  change T.card ≤ _
  simpa only [Finset.card_product, Finset.card_range] using hcard

theorem strip_count (o : Lattice) (s : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    ((planeBox o s).filter (fun x => ¬ core o s r x)).card ≤ (36 * (s : ℝ) * r : ℝ) := by
  classical
  let U (p : Fin 2 × Bool) := (planeBox o s).filter fun x =>
    ((if p.2 then (s : ℤ) - 1 - (x - o) p.1 else (x - o) p.1 : ℤ) : ℝ) < 8 * r
  have hsub : (planeBox o s).filter (fun x => ¬ core o s r x) ⊆
      Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    simp only [core] at hx'
    push Not at hx'
    obtain ⟨i, hi⟩ := hx'
    by_cases hlow : 8 * r ≤ ((x - o) i : ℝ) + 1
    · refine Finset.mem_biUnion.mpr ⟨(i, true), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      have hh := hi hlow
      simp only [ite_true, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    · refine Finset.mem_biUnion.mpr ⟨(i, false), Finset.mem_univ _, ?_⟩
      refine Finset.mem_filter.mpr ⟨hx, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      linarith
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hu (p : Fin 2 × Bool) : (U p).card ≤ ⌈8 * r⌉₊ * s := by
    simpa only [U] using strip_side_count o s r p.1 p.2
  have h := hcard.trans (Finset.sum_le_sum (fun p _ => hu p))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, smul_eq_mul] at h
  have h' : (((planeBox o s).filter fun x => ¬ core o s r x).card : ℝ) ≤
      4 * (⌈8*r⌉₊ : ℝ) * s := by
    have h'' := h
    rw [← Nat.mul_assoc] at h''
    exact_mod_cast h''
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 8 * r by linarith)
  have hb : (⌈8*r⌉₊ : ℝ) ≤ 9 * r := by linarith
  exact h'.trans (by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 4)) (Nat.cast_nonneg s)
    linarith)

theorem cutoff_core {ζ : ℝ → ℝ} (hζ : IsMobWaveCutoff ζ) {o : Lattice} {s : ℕ}
    {r : ℝ} (hr : 1 ≤ r) {x : Lattice} (hx : core o s r x)
    (a : Lattice) (ha : a ∈ unitShifts) :
    planeCutoff ζ s r (x + a - o) = 1 := by
  apply planeCutoff_interior hζ hr
  intro i
  have ha' := abs_le.mp (ha i)
  have hlow : (-1 : ℝ) ≤ a i := by exact_mod_cast ha'.1
  have hup : (a i : ℝ) ≤ 1 := by exact_mod_cast ha'.2
  obtain ⟨h1, h2⟩ := hx i
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add] at h1 h2 ⊢
  constructor <;> linarith

/-- A uniform pointwise error on the strip yields the counting error in L5658. -/
theorem strip_sum (o : Lattice) {s : ℕ} (hs : 0 < s) (r : ℝ) (hr : 1 ≤ r)
    (F : Lattice → ℝ) (m C : ℝ) (hC : 0 ≤ C)
    (he : ∀ x ∈ planeBox o s, core o s r x → F x = m / (s : ℝ) ^ 2)
    (hb : ∀ x ∈ planeBox o s, |F x - m / (s : ℝ) ^ 2| ≤ C / (s : ℝ) ^ 2) :
    |(∑ x ∈ planeBox o s, F x) - m| ≤ 36 * C * r / s := by
  classical
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hm : (∑ _x ∈ planeBox o s, m / (s : ℝ) ^ 2) = m := by
    rw [Finset.sum_const, planeBox_card, nsmul_eq_mul, Nat.cast_pow]
    field_simp
  rw [← hm, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hfilter : (∑ x ∈ planeBox o s, |F x - m / (s : ℝ) ^ 2|) =
      ∑ x ∈ (planeBox o s).filter (fun x => ¬ core o s r x),
        |F x - m / (s : ℝ) ^ 2| := by
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) fun x hx hn => by
      have hh : core o s r x := by
        simpa [Finset.mem_filter, hx] using hn
      rw [he x hx hh, sub_self, abs_zero]
  rw [hfilter]
  refine (Finset.sum_le_sum fun x hx => hb x (Finset.mem_filter.mp hx).1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (strip_count o s r hr)
    (div_nonneg hC (sq_nonneg _))).trans_eq ?_
  field_simp

namespace WaveData

variable (d : WaveData)

theorem c_core (x : Lattice) (hx : d.χ x = 1)
    (hp : ∀ i, d.χ (x + unitStep i) = 1)
    (hm : ∀ i, d.χ (x - unitStep i) = 1) :
    d.c x = (d.α : ℂ) * d.W x := by
  rw [d.c_identity, H]
  have he : d.E x = 0 := by
    unfold E
    apply Finset.sum_eq_zero
    intro i _
    simp [delta, sub_eq_add_neg, hx, hp, fun j => (show d.χ (x + -unitStep j) = 1 from
      by rw [← sub_eq_add_neg]; exact hm j), show x + unitStep i + -unitStep i = x by abel]
  rw [hx, he]
  ring

theorem c_core_sq (x : Lattice) (hx : d.χ x = 1)
    (hp : ∀ i, d.χ (x + unitStep i) = 1)
    (hm : ∀ i, d.χ (x - unitStep i) = 1) :
    ‖d.c x‖ ^ 2 = d.α ^ 2 / d.s ^ 2 := by
  rw [d.c_core x hx hp hm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg d.α_pos.le, d.wave_norm]
  ring

theorem edge_core (x : Lattice) (hx : d.χ x = 1)
    (hp : ∀ i, d.χ (x + unitStep i) = 1)
    (hsym : ∑ i : Fin 2, ‖d.phase (unitStep i) - 1‖ ^ 2 = (d.v / d.r) ^ 2) :
    d.α ^ 2 * d.r ^ 2 * (∑ i : Fin 2, ‖delta (unitStep i) d.g x‖ ^ 2) =
      d.α ^ 2 * d.v ^ 2 / d.s ^ 2 := by
  have he (i : Fin 2) : delta (unitStep i) d.g x =
      d.W x * (d.phase (unitStep i) - 1) := by
    simp only [delta, g, Pi.mul_apply, hp, hx, one_mul, d.wave, mul_sub, mul_one]
  simp_rw [he, norm_mul, d.wave_norm, mul_pow, ← Finset.mul_sum, hsym]
  field_simp [d.r_pos.ne', d.hs.ne']

theorem α_sq_le_one : d.α ^ 2 ≤ 1 := by
  nlinarith [d.α_le_one, d.α_pos, mul_nonneg d.α_pos.le (sub_nonneg.mpr d.α_le_one)]

theorem α_sq_v_sq_le_one : d.α ^ 2 * d.v ^ 2 ≤ 1 := by
  have h : d.α * (1 + d.v ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  have h' : d.α ^ 2 * (1 + d.v ^ 2) = d.α := by linear_combination d.α * h
  nlinarith [d.α_le_one, sq_nonneg d.α]

theorem c_error (x : Lattice) :
    |‖d.c x‖ ^ 2 - d.α ^ 2 / d.s ^ 2| ≤
      ((2 * (1 + 5 * d.K)) ^ 2 + 1) / d.s ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (d.c_bound x) 2
  have h2 := div_le_div_of_nonneg_right d.α_sq_le_one (sq_nonneg d.s)
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  exact (add_le_add h h2).trans_eq (by ring)

theorem edge_error (x : Lattice) :
    |d.α ^ 2 * d.r ^ 2 * (∑ i : Fin 2, ‖delta (unitStep i) d.g x‖ ^ 2) -
      d.α ^ 2 * d.v ^ 2 / d.s ^ 2| ≤ (8 * (1 + d.K) ^ 2 + 1) / d.s ^ 2 := by
  have h : d.α ^ 2 * d.r ^ 2 * (∑ i : Fin 2, ‖delta (unitStep i) d.g x‖ ^ 2) ≤
      8 * (1 + d.K) ^ 2 / d.s ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => d.edge_scaled i x).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h2 := div_le_div_of_nonneg_right d.α_sq_v_sq_le_one (sq_nonneg d.s)
  refine (abs_sub_le _ 0 _).trans ?_
  simp only [sub_zero, zero_sub, abs_neg]
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact (add_le_add h h2).trans_eq (by ring)

/-- The normalized square and edge sums, with the error confined to the boundary strip. -/
theorem counting (o : Lattice) (s : ℕ) (hs : 0 < s) (hds : d.s = s)
    (hχ : ∀ x, core o s d.r x → d.χ x = 1 ∧
      (∀ i, d.χ (x + unitStep i) = 1) ∧ (∀ i, d.χ (x - unitStep i) = 1))
    (hsym : ∑ i : Fin 2, ‖d.phase (unitStep i) - 1‖ ^ 2 = (d.v / d.r) ^ 2) :
    |(∑ x ∈ planeBox o s, ‖d.c x‖ ^ 2) - d.α ^ 2| ≤
      36 * ((2 * (1 + 5 * d.K)) ^ 2 + 1) * d.r / s ∧
    |(∑ x ∈ planeBox o s, d.α ^ 2 * d.r ^ 2 *
        ∑ i : Fin 2, ‖delta (unitStep i) d.g x‖ ^ 2) - d.α ^ 2 * d.v ^ 2| ≤
      36 * (8 * (1 + d.K) ^ 2 + 1) * d.r / s := by
  constructor
  · refine strip_sum o hs d.r d.hr _ _ _ (by positivity) ?_ ?_
    · intro x _ hx
      obtain ⟨h0, hp, hm⟩ := hχ x hx
      simpa only [hds] using d.c_core_sq x h0 hp hm
    · intro x _
      simpa only [hds] using d.c_error x
  · refine strip_sum o hs d.r d.hr _ _ _ (by positivity) ?_ ?_
    · intro x _ hx
      obtain ⟨h0, hp, _⟩ := hχ x hx
      simpa only [hds] using d.edge_core x h0 hp hsym
    · intro x _
      simpa only [hds] using d.edge_error x

end WaveData

end

end SigmaModel.MobUpperProfile
