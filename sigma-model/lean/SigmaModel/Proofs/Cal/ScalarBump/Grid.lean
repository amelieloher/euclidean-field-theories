module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Tilt.PathBoxes.Children
public import SigmaModel.Proofs.Tilt.PathGain.Ancestors

/-!
# Bump averages on the reference grids, for `CalScalarBump` (P2:L5113–5124)

On a reference grid every side is `L` times the next one. The bump averages compose level by
level, have unit mass, commute with block translations, and their squared weights decay
geometrically in the number of levels.
-/

public section

namespace SigmaModel.CalScalarBump

open SigmaModel.Compact SigmaModel.Cal

variable {s : Schedule} (hs : s.Valid) (φ : ℝ → ℝ)

/-- The side of level `i` is the side of level `j` times a power of `L`. -/
theorem side_pow {i j : Fin (s.J+1)} (hij : i ≤ j) :
    s.sideAt true i = s.L^(j.val-i.val) * s.sideAt true j := by
  have h : i.val ≤ j.val := hij
  have hj := j.isLt
  have he : s.J - i.val = (j.val - i.val) + (s.J - j.val) := by omega
  simp only [Schedule.sideAt, ite_true, referenceSide]
  rw [he, pow_add]
  ring

include hs in
theorem anc_val_lt {i j : Fin (s.J+1)} (hij : i ≤ j) (x : ℕ) (hx : x < s.sideAt true i) :
    x / s.L^(j.val-i.val) < s.sideAt true j := by
  have hL : 0 < s.L := by have := hs.2.1; omega
  rw [Nat.div_lt_iff_lt_mul (pow_pos hL _), mul_comm, ← side_pow hij]
  exact hx

include hs in
theorem anc_self (i : Fin (s.J+1)) (x : s.LevelSite true i) :
    Cal.ancestor s true i i x = x := by
  have := s.levelNeZero hs true i
  rw [TiltPathGain.ancestor_reference s i i le_rfl]
  simp only [Nat.sub_self, pow_zero, Nat.div_one]
  exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

/-- The ancestor at the next level is the block index of the ancestor. -/
theorem anc_succ {i : Fin (s.J+1)} (k : Fin s.J) (hik : i ≤ k.castSucc)
    (x : s.LevelSite true i) :
    Cal.ancestor s true i k.succ x =
      (s.grid hs true k).index (Cal.ancestor s true i k.castSucc x) := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true k.castSucc
  have hik' : i.val ≤ k.val := hik
  have h1 : i ≤ k.succ := hik.trans (Fin.castSucc_lt_succ).le
  have hx1 : x.1.val < s.sideAt true i := ZMod.val_lt _
  have hx2 : x.2.val < s.sideAt true i := ZMod.val_lt _
  have v1 : (Cal.ancestor s true i k.castSucc x).1.val = x.1.val / s.L^(k.val-i.val) := by
    rw [TiltPathGain.ancestor_reference s i _ hik]
    exact ZMod.val_natCast_of_lt (anc_val_lt hs hik _ hx1)
  have v2 : (Cal.ancestor s true i k.castSucc x).2.val = x.2.val / s.L^(k.val-i.val) := by
    rw [TiltPathGain.ancestor_reference s i _ hik]
    exact ZMod.val_natCast_of_lt (anc_val_lt hs hik _ hx2)
  have hi := Tilt.PathBoxes.index_reference s hs k (Cal.ancestor s true i k.castSucc x)
  refine Eq.trans ?_ hi.symm
  rw [TiltPathGain.ancestor_reference s i _ h1]
  have he : k.succ.val - i.val = (k.val - i.val) + 1 := by
    rw [Fin.val_succ]
    omega
  rw [he, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact Prod.ext (congrArg (fun a => ((a / s.L : ℕ) : ZMod (s.sideAt true (k.val+1)))) v1.symm)
    (congrArg (fun a => ((a / s.L : ℕ) : ZMod (s.sideAt true (k.val+1)))) v2.symm)

theorem weight_self (i : Fin (s.J+1)) (y x : s.LevelSite true i) :
    bumpWeight s hs true φ i i y x = if x = y then 1 else 0 := by
  have he : (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < i.val) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ h => by omega
  unfold bumpWeight
  rw [anc_self hs, he, Finset.prod_empty]

/-- One more level multiplies the weight by the one-step weight. -/
theorem weight_succ {i : Fin (s.J+1)} (k : Fin s.J) (hik : i ≤ k.castSucc)
    (y : s.LevelSite true k.succ) (x : s.LevelSite true i) :
    bumpWeight s hs true φ i k.succ y x =
      (s.grid hs true k).Q φ y (Cal.ancestor s true i k.castSucc x) *
        bumpWeight s hs true φ i k.castSucc (Cal.ancestor s true i k.castSucc x) x := by
  have hik' : i.val ≤ k.val := hik
  have hset : (Finset.univ.filter fun l : Fin s.J => i.val ≤ l.val ∧ l.val < k.succ.val) =
      insert k (Finset.univ.filter fun l : Fin s.J => i.val ≤ l.val ∧ l.val < k.castSucc.val) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hk : k ∉ Finset.univ.filter fun l : Fin s.J => i.val ≤ l.val ∧ l.val < k.castSucc.val := by
    simp
  unfold bumpWeight
  rw [ite_eq_left (rfl : Cal.ancestor s true i k.castSucc x = Cal.ancestor s true i k.castSucc x),
    hset, Finset.prod_insert hk]
  have hp := anc_succ hs k hik x
  split_ifs with h
  · rw [h]
  · have hne : (s.grid hs true k).index (Cal.ancestor s true i k.castSucc x) ≠ y :=
      fun hc => h (hp.trans hc)
    have h0 : (s.grid hs true k).raw φ y (Cal.ancestor s true i k.castSucc x) = 0 :=
      ite_eq_right hne
    have hQ : (s.grid hs true k).Q φ y (Cal.ancestor s true i k.castSucc x) = 0 := by
      unfold Grid.Q
      rw [h0, zero_div]
    exact (mul_eq_zero_of_left hQ _).symm

theorem weight_of_ne {i j : Fin (s.J+1)} {y : s.LevelSite true j} {x : s.LevelSite true i}
    (h : Cal.ancestor s true i j x ≠ y) : bumpWeight s hs true φ i j y x = 0 :=
  ite_eq_right h

/-- The one-step composition of the weights. -/
theorem weight_step {i : Fin (s.J+1)} (k : Fin s.J) (hik : i ≤ k.castSucc)
    (y : s.LevelSite true k.succ) (x : s.LevelSite true i) :
    letI := s.levelNeZero hs true k.castSucc
    bumpWeight s hs true φ i k.succ y x =
      ∑ z : s.LevelSite true k.castSucc,
        (s.grid hs true k).Q φ y z * bumpWeight s hs true φ i k.castSucc z x := by
  let := s.levelNeZero hs true k.castSucc
  refine (weight_succ hs φ k hik y x).trans ?_
  symm
  refine Finset.sum_eq_single (Cal.ancestor s true i k.castSucc x) (fun z _ hz => ?_)
    (fun h => (h (Finset.mem_univ _)).elim)
  rw [weight_of_ne hs φ (Ne.symm hz), mul_zero]

theorem average_self (i : Fin (s.J+1)) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true i → E) (y : s.LevelSite true i) :
    bumpAverage s hs true φ i i f y = f y := by
  let := s.levelNeZero hs true i
  unfold bumpAverage
  simp only [weight_self, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem average_step {i : Fin (s.J+1)} (k : Fin s.J) (hik : i ≤ k.castSucc)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true i → E) (y : s.LevelSite true k.succ) :
    letI := s.levelNeZero hs true k.castSucc
    bumpAverage s hs true φ i k.succ f y =
      ∑ z : s.LevelSite true k.castSucc,
        (s.grid hs true k).Q φ y z • bumpAverage s hs true φ i k.castSucc f z := by
  let := s.levelNeZero hs true k.castSucc
  let := s.levelNeZero hs true i
  unfold bumpAverage
  simp only [weight_step hs φ k hik, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem average_one (k : Fin s.J) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true k.castSucc → E) (y : s.LevelSite true k.succ) :
    letI := s.levelNeZero hs true k.castSucc
    bumpAverage s hs true φ k.castSucc k.succ f y =
      ∑ z : s.LevelSite true k.castSucc, (s.grid hs true k).Q φ y z • f z := by
  let := s.levelNeZero hs true k.castSucc
  rw [average_step hs φ k le_rfl]
  simp only [average_self]

/-- Induction on the coarse level of an average. -/
theorem level_induction {i : Fin (s.J+1)} {P : ∀ j : Fin (s.J+1), i ≤ j → Prop}
    (base : P i le_rfl)
    (step : ∀ (k : Fin s.J) (hik : i ≤ k.castSucc), P k.castSucc hik →
      P k.succ (hik.trans (Fin.castSucc_lt_succ).le)) :
    ∀ j (hij : i ≤ j), P j hij := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hij
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
    exact base
  | succ k ih =>
    intro hij
    rcases hij.eq_or_lt with h | h
    · subst h
      exact base
    · have h' : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr h
      exact step k h' (ih h')

/-- Averages compose. -/
theorem average_comp {i k j : Fin (s.J+1)} (hik : i ≤ k) (hkj : k ≤ j)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true i → E) (y : s.LevelSite true j) :
    bumpAverage s hs true φ k j (fun z => bumpAverage s hs true φ i k f z) y =
      bumpAverage s hs true φ i j f y := by
  revert y
  refine level_induction (i := k) (P := fun j _ => ∀ y : s.LevelSite true j,
    bumpAverage s hs true φ k j (fun z => bumpAverage s hs true φ i k f z) y =
      bumpAverage s hs true φ i j f y) ?_ ?_ j hkj
  · intro y
    exact average_self hs φ k _ y
  · intro l hkl ih y
    rw [average_step hs φ l hkl, average_step hs φ l (hik.trans hkl)]
    simp only [ih]

theorem weight_nonneg (hφ : IsBump φ) (i j : Fin (s.J+1)) (y : s.LevelSite true j)
    (x : s.LevelSite true i) : 0 ≤ bumpWeight s hs true φ i j y x := by
  unfold bumpWeight
  split_ifs
  · exact Finset.prod_nonneg fun k _ => CompactGridFacts.Q_nonneg hφ _ _ _
  · exact le_rfl

theorem weight_sum (hφ : IsBump φ) (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    (hL : 10 ≤ s.L) {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    letI := s.levelNeZero hs true i
    ∑ x : s.LevelSite true i, bumpWeight s hs true φ i j y x = 1 := by
  let := s.levelNeZero hs true i
  revert y
  refine level_induction (i := i) (P := fun j _ => ∀ y : s.LevelSite true j,
    ∑ x : s.LevelSite true i, bumpWeight s hs true φ i j y x = 1) ?_ ?_ j hij
  · intro y
    simp only [weight_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro k hik ih y
    simp only [weight_step hs φ k hik]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact CompactGridFacts.Q_sum hφ (hleg k) hL y

theorem weight_sq_sum (hφ : IsBump φ) (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    (hL : 10 ≤ s.L) {θ : ℝ} (hθ : 0 ≤ θ)
    (hQ : ∀ k : Fin s.J, ∀ Y X, (s.grid hs true k).Q φ Y X ≤ θ)
    {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    letI := s.levelNeZero hs true i
    ∑ x : s.LevelSite true i, bumpWeight s hs true φ i j y x^2 ≤ θ^(j.val-i.val) := by
  let := s.levelNeZero hs true i
  revert y
  refine level_induction (i := i) (P := fun j _ => ∀ y : s.LevelSite true j,
    ∑ x : s.LevelSite true i, bumpWeight s hs true φ i j y x^2 ≤ θ^(j.val-i.val)) ?_ ?_ j hij
  · intro y
    simp only [weight_self, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Nat.sub_self, pow_zero, le_refl]
  · intro k hik ih y
    let := s.levelNeZero hs true k.castSucc
    have hsq (x : s.LevelSite true i) : bumpWeight s hs true φ i k.succ y x^2 =
        ∑ z : s.LevelSite true k.castSucc,
          (s.grid hs true k).Q φ y z^2 * bumpWeight s hs true φ i k.castSucc z x^2 := by
      have h1 : ∑ z : s.LevelSite true k.castSucc,
          (s.grid hs true k).Q φ y z^2 * bumpWeight s hs true φ i k.castSucc z x^2 =
          (s.grid hs true k).Q φ y (Cal.ancestor s true i k.castSucc x)^2 *
            bumpWeight s hs true φ i k.castSucc (Cal.ancestor s true i k.castSucc x) x^2 := by
        refine Finset.sum_eq_single (Cal.ancestor s true i k.castSucc x) (fun z _ hz => ?_)
          (fun h => (h (Finset.mem_univ _)).elim)
        rw [weight_of_ne hs φ (Ne.symm hz)]
        ring
      rw [h1, weight_succ hs φ k hik y x, mul_pow]
    have hk : k.succ.val - i.val = (k.castSucc.val - i.val) + 1 := by
      have : i.val ≤ k.val := hik
      rw [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [hsq]
    rw [Finset.sum_comm, hk, pow_succ]
    simp only [← Finset.mul_sum]
    have hQ0 (z : s.LevelSite true k.castSucc) : 0 ≤ (s.grid hs true k).Q φ y z :=
      CompactGridFacts.Q_nonneg hφ _ _ _
    calc _ ≤ ∑ z : s.LevelSite true k.castSucc,
          (s.grid hs true k).Q φ y z * (θ * θ^(k.castSucc.val-i.val)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [pow_two, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hQ0 z)
          exact mul_le_mul (hQ k y z) (ih z) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hθ
      _ = (∑ z : s.LevelSite true k.castSucc, (s.grid hs true k).Q φ y z) *
          (θ * θ^(k.castSucc.val-i.val)) := (Finset.sum_mul _ _ _).symm
      _ = _ := by
        have h1 : ∑ z : s.LevelSite true k.castSucc, (s.grid hs true k).Q φ y z = 1 :=
          CompactGridFacts.Q_sum hφ (hleg k) hL y
        rw [h1, one_mul, mul_comm]

/-- The level-`i` shift belonging to the level-`j` shift `a`. -/
@[expose] noncomputable def lift (s : Schedule) (i j : Fin (s.J+1)) (a : s.LevelSite true j) :
    s.LevelSite true i :=
  (((s.L^(j.val-i.val) * a.1.val : ℕ) : ZMod (s.sideAt true i)),
    ((s.L^(j.val-i.val) * a.2.val : ℕ) : ZMod (s.sideAt true i)))

include hs in
theorem lift_self (i : Fin (s.J+1)) (a : s.LevelSite true i) : lift s i i a = a := by
  have := s.levelNeZero hs true i
  simp only [lift, Nat.sub_self, pow_zero, one_mul]
  exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

include hs in
theorem lift_bound {i j : Fin (s.J+1)} (hij : i ≤ j) (a : ℕ) (ha : a < s.sideAt true j) :
    s.L^(j.val-i.val) * a < s.sideAt true i := by
  have hL : 0 < s.L := by have := hs.2.1; omega
  rw [side_pow hij]
  exact Nat.mul_lt_mul_of_pos_left ha (pow_pos hL _)

include hs in
theorem lift_comp {i j k : Fin (s.J+1)} (hij : i ≤ j) (hjk : j ≤ k) (a : s.LevelSite true k) :
    lift s i j (lift s j k a) = lift s i k a := by
  have := s.levelNeZero hs true k
  have := s.levelNeZero hs true j
  have h1 : i.val ≤ j.val := hij
  have h2 : j.val ≤ k.val := hjk
  have hv (b : ZMod (s.sideAt true k)) :
      ((s.L^(k.val-j.val) * b.val : ℕ) : ZMod (s.sideAt true j)).val =
        s.L^(k.val-j.val) * b.val :=
    ZMod.val_natCast_of_lt (lift_bound hs hjk _ (ZMod.val_lt _))
  have hp : s.L^(j.val-i.val) * s.L^(k.val-j.val) = s.L^(k.val-i.val) := by
    rw [← pow_add]
    congr 1
    omega
  unfold lift
  simp only [hv, ← mul_assoc, hp]

include hs in
theorem lift_add {i j : Fin (s.J+1)} (hij : i ≤ j) (a b : s.LevelSite true j) :
    lift s i j (a + b) = lift s i j a + lift s i j b := by
  have := s.levelNeZero hs true j
  have h (u v : ZMod (s.sideAt true j)) :
      ((s.L^(j.val-i.val) * (u+v).val : ℕ) : ZMod (s.sideAt true i)) =
        ((s.L^(j.val-i.val) * u.val : ℕ) : ZMod (s.sideAt true i)) +
          ((s.L^(j.val-i.val) * v.val : ℕ) : ZMod (s.sideAt true i)) := by
    rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff', side_pow hij,
      Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ZMod.val_add, Nat.mod_mod]
  exact Prod.ext (h a.1 b.1) (h a.2 b.2)

include hs in
theorem lift_zero (i j : Fin (s.J+1)) : lift s i j 0 = 0 := by
  have := s.levelNeZero hs true j
  simp only [lift, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero, mul_zero, Nat.cast_zero]
  rfl

include hs in
theorem lift_neg {i j : Fin (s.J+1)} (hij : i ≤ j) (a : s.LevelSite true j) :
    lift s i j (-a) = -lift s i j a := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← lift_add hs hij, neg_add_cancel, lift_zero hs]

private theorem shift_div {L c x a : ℕ} (hL : 0 < L) :
    ((x + L * a) % (L * c)) / L = (x / L + a) % c := by
  rw [Nat.mod_mul_right_div_self, Nat.add_mul_div_left _ _ hL]

/-- The block of a translated site, on a grid without remainder. -/
theorem index_add (g : Grid) (hr : g.remainder = 0) (hL : 0 < g.L)
    (hfine : g.fine = g.L * g.coarse) [NeZero g.coarse] [NeZero g.fine] (a : g.Y) (x : g.X) :
    g.index (x + (((g.L * a.1.val : ℕ) : ZMod g.fine), ((g.L * a.2.val : ℕ) : ZMod g.fine))) =
      g.index x + a := by
  have hax (n : ℕ) : axisIndex g.L 0 n = n / g.L := by simp [axisIndex]
  have hdiv (u : ZMod g.fine) (c : ZMod g.coarse) :
      ((axisIndex g.L g.remainder (u + ((g.L * c.val : ℕ) : ZMod g.fine)).val : ℕ) :
        ZMod g.coarse) = ((axisIndex g.L g.remainder u.val : ℕ) : ZMod g.coarse) + c := by
    have hv : ((g.L * c.val : ℕ) : ZMod g.fine).val = g.L * c.val := by
      refine ZMod.val_natCast_of_lt ?_
      rw [hfine]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hL
    rw [hr, hax, hax, ZMod.val_add, hv]
    have hm (n : ℕ) : n % g.fine / g.L = (n / g.L) % g.coarse := by
      rw [hfine, Nat.mod_mul_right_div_self]
    rw [hm, Nat.add_mul_div_left _ _ hL, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
  exact Prod.ext (hdiv x.1 a.1) (hdiv x.2 a.2)

/-- The one-step weights commute with block translations. -/
theorem Q_shift (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal) (k : Fin s.J)
    (a : s.LevelSite true k.succ) (Y : s.LevelSite true k.succ)
    (x : s.LevelSite true k.castSucc) :
    (s.grid hs true k).Q φ (Y + a) (x + lift s k.castSucc k.succ a) =
      (s.grid hs true k).Q φ Y x := by
  let := s.levelNeZero hs true k.castSucc
  let := s.levelNeZero hs true k.succ
  set g := s.grid hs true k with hg
  have hr : g.remainder = 0 := Nat.sub_eq_zero_of_le (Tilt.PathBoxes.sideAt_step s k).le
  have hL : 0 < g.L := by have := (hleg k).2.1; change 2 ≤ g.L at this; omega
  have hfine : g.fine = g.L * g.coarse := Tilt.PathBoxes.sideAt_step s k
  obtain ⟨a', ha'⟩ : ∃ a' : g.Y, a' = a := ⟨a, rfl⟩
  obtain ⟨Y', hY'⟩ : ∃ Y' : g.Y, Y' = Y := ⟨Y, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x' : g.X, x' = x := ⟨x, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : g.X, b = lift s k.castSucc k.succ a := ⟨_, rfl⟩
  suffices h : g.Q φ (Y' + a') (x' + b) = g.Q φ Y' x' by
    subst a' Y' x' b
    exact h
  have hle : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ).le
  have hone : k.succ.val - k.castSucc.val = 1 := by
    rw [Fin.val_succ, Fin.val_castSucc]
    omega
  have hbval (c : ZMod g.coarse) :
      ((g.L * c.val : ℕ) : ZMod g.fine).val = g.L * c.val := by
    refine ZMod.val_natCast_of_lt ?_
    rw [hfine]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) hL
  have hb1 : b.1 = ((g.L * a'.1.val : ℕ) : ZMod g.fine) := by
    rw [hb]
    subst a'
    unfold lift
    rw [hone, pow_one]
    rfl
  have hb2 : b.2 = ((g.L * a'.2.val : ℕ) : ZMod g.fine) := by
    rw [hb]
    subst a'
    unfold lift
    rw [hone, pow_one]
    rfl
  have hval (u : ZMod g.fine) (c : ZMod g.coarse) :
      (u + ((g.L * c.val : ℕ) : ZMod g.fine)).val = (u.val + g.L * c.val) % g.fine := by
    rw [ZMod.val_add, hbval]
  have hmod (u : ZMod g.fine) (c : ZMod g.coarse) :
      (u + ((g.L * c.val : ℕ) : ZMod g.fine)).val % g.L = u.val % g.L := by
    rw [hval, Nat.mod_mod_of_dvd _ ⟨g.coarse, hfine⟩, Nat.add_mul_mod_self_left]
  have hax (n : ℕ) : axisIndex g.L 0 n = n / g.L := by simp [axisIndex]
  have hidx (x : g.X) : g.index (x + b) = g.index x + a' := by
    have : NeZero g.coarse := s.levelNeZero hs true k.succ
    have : NeZero g.fine := s.levelNeZero hs true k.castSucc
    have h := index_add g hr hL hfine a' x
    rwa [show b = ((((g.L * a'.1.val : ℕ)) : ZMod g.fine), ((g.L * a'.2.val : ℕ) : ZMod g.fine))
      from Prod.ext hb1 hb2]
  let ψ (n : ℕ) : ℝ := φ (((n % g.L : ℕ) - ((g.L : ℝ)-1)/2) / g.L)
  have hco (y : ZMod g.coarse) (n : ℕ) (h : (n / g.L : ℕ) = y.val) :
      φ (g.coord y.val n) = ψ n := by
    have hw : g.width y.val = g.L := by simp [Grid.width, hr]
    have hst : axisStart g.L g.remainder y.val = g.L * y.val := by simp [axisStart, hr]
    have hn : (n : ℝ) = (g.L : ℝ) * (y.val : ℝ) + ((n % g.L : ℕ) : ℝ) := by
      rw [← h]
      exact_mod_cast (Nat.div_add_mod n g.L).symm
    simp only [Grid.coord, hw, hst, ψ]
    congr 2
    rw [Nat.cast_mul, hn]
    ring
  have hraw (Y : g.Y) (x : g.X) :
      g.raw φ Y x = if g.index x = Y then ψ x.1.val * ψ x.2.val else 0 := by
    unfold Grid.raw
    split_ifs with h
    · have hlt (u : ZMod g.fine) : u.val / g.L < g.coarse := by
        rw [Nat.div_lt_iff_lt_mul hL, mul_comm, ← hfine]
        exact ZMod.val_lt u
      have hy (u : ZMod g.fine) (c : ZMod g.coarse)
          (hc : ((axisIndex g.L g.remainder u.val : ℕ) : ZMod g.coarse) = c) :
          u.val / g.L = c.val := by
        rw [← hc, hr, hax, ZMod.val_natCast_of_lt (hlt u)]
      rw [hco Y.1 x.1.val (hy x.1 Y.1 (congrArg Prod.fst h)),
        hco Y.2 x.2.val (hy x.2 Y.2 (congrArg Prod.snd h))]
    · rfl
  have hraws (Y : g.Y) (x : g.X) : g.raw φ (Y + a') (x + b) = g.raw φ Y x := by
    rw [hraw, hraw, hidx]
    have h1 : ψ (x + b).1.val = ψ x.1.val := by
      change ψ (x.1 + b.1).val = _
      rw [hb1]
      simp only [ψ, hmod]
    have h2 : ψ (x + b).2.val = ψ x.2.val := by
      change ψ (x.2 + b.2).val = _
      rw [hb2]
      simp only [ψ, hmod]
    rw [h1, h2]
    simp only [add_left_inj]
  have hsum (Y : g.Y) : ∑ z : g.X, g.raw φ (Y + a') z = ∑ z : g.X, g.raw φ Y z := by
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun z => g.raw φ (Y + a') z)]
    exact Finset.sum_congr rfl fun z _ => hraws Y z
  change g.raw φ (Y' + a') (x' + b) / ∑ z : g.X, g.raw φ (Y' + a') z =
    g.raw φ Y' x' / ∑ z : g.X, g.raw φ Y' z
  rw [hraws, hsum]

/-- Ancestors commute with block translations. -/
theorem ancestor_shift (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    {i j : Fin (s.J+1)} (hij : i ≤ j) (a : s.LevelSite true j) (x : s.LevelSite true i) :
    Cal.ancestor s true i j (x + lift s i j a) = Cal.ancestor s true i j x + a := by
  revert a x
  refine level_induction (i := i) (P := fun j _ => ∀ (a : s.LevelSite true j)
    (x : s.LevelSite true i),
    Cal.ancestor s true i j (x + lift s i j a) = Cal.ancestor s true i j x + a) ?_ ?_ j hij
  · intro a x
    rw [anc_self hs, anc_self hs, lift_self hs]
  · intro k hik ih a x
    have hle : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ).le
    have hone : (k.succ : ℕ) - (k.castSucc : ℕ) = 1 := by simp
    have hcast (u : ℕ) : ((s.L^((k.succ : ℕ) - (k.castSucc : ℕ)) * u : ℕ) :
        ZMod (s.sideAt true k.castSucc)) = ((s.L * u : ℕ) : ZMod (s.sideAt true k.castSucc)) := by
      rw [hone, pow_one]
    have hcomp : lift s i k.succ a = lift s i k.castSucc (lift s k.castSucc k.succ a) :=
      (lift_comp hs hik hle a).symm
    rw [anc_succ hs k hik, anc_succ hs k hik, hcomp, ih]
    have hb : lift s k.castSucc k.succ a =
        (((s.L * a.1.val : ℕ) : ZMod (s.sideAt true k.castSucc)),
          ((s.L * a.2.val : ℕ) : ZMod (s.sideAt true k.castSucc))) :=
      Prod.ext (hcast _) (hcast _)
    have : NeZero (s.grid hs true k).coarse := s.levelNeZero hs true k.succ
    have : NeZero (s.grid hs true k).fine := s.levelNeZero hs true k.castSucc
    exact (congrArg (fun b : s.LevelSite true k.castSucc =>
      (s.grid hs true k).index (Cal.ancestor s true i k.castSucc x + b)) hb).trans
      (index_add (s.grid hs true k)
        (Nat.sub_eq_zero_of_le (Tilt.PathBoxes.sideAt_step s k).le)
        (by have := (hleg k).2.1; omega) (Tilt.PathBoxes.sideAt_step s k) a _)

/-- Arithmetic averages commute with block translations. -/
theorem mean_translate (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    {i j : Fin (s.J+1)} (hij : i ≤ j) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true i → E) (a y : s.LevelSite true j) :
    average s hs true i j (fun x => f (x + lift s i j a)) y =
      average s hs true i j f (y + a) := by
  let := s.levelNeZero hs true i
  have h : descendants s hs true i j {y + a} =
      (descendants s hs true i j {y}).map (Equiv.addRight (lift s i j a)).toEmbedding := by
    ext x
    have hx : Cal.ancestor s true i j x =
        Cal.ancestor s true i j (x + -lift s i j a) + a := by
      rw [← ancestor_shift hs hleg hij, neg_add_cancel_right]
    simp only [descendants, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Equiv.addRight_symm, Equiv.coe_addRight, hx, add_left_inj]
  simp only [average, h, Finset.card_map, Finset.sum_map]
  rfl

/-- Averages commute with block translations. -/
theorem average_shift (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal)
    {i j : Fin (s.J+1)} (hij : i ≤ j) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : s.LevelSite true i → E) (a y : s.LevelSite true j) :
    bumpAverage s hs true φ i j (fun x => f (x + lift s i j a)) y =
      bumpAverage s hs true φ i j f (y + a) := by
  revert a y
  refine level_induction (i := i) (P := fun j _ => ∀ a y : s.LevelSite true j,
    bumpAverage s hs true φ i j (fun x => f (x + lift s i j a)) y =
      bumpAverage s hs true φ i j f (y + a)) ?_ ?_ j hij
  · intro a y
    rw [average_self, average_self, lift_self hs]
  · intro k hik ih a y
    let := s.levelNeZero hs true k.castSucc
    have hle : k.castSucc ≤ k.succ := (Fin.castSucc_lt_succ).le
    set b := lift s k.castSucc k.succ a with hb
    have hcomp : lift s i k.succ a = lift s i k.castSucc b := (lift_comp hs hik hle a).symm
    rw [average_step hs φ k hik, average_step hs φ k hik]
    simp only [hcomp, ih]
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun z =>
      (s.grid hs true k).Q φ (y + a) z • bumpAverage s hs true φ i k.castSucc f z)]
    exact Finset.sum_congr rfl fun z _ => by
      rw [Equiv.coe_addRight, hb, Q_shift hs φ hleg k a y z]

end SigmaModel.CalScalarBump
