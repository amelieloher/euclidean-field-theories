module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid

/-!
# Arithmetic averages on the reference grids
For `CalScalarLong`, P2:L4819–4825 and L5041–5059. On the reference grids every side is the
next one times `L`, so the ancestor map is the division of both coordinates by a power of `L`.
The fibres have `L^{2(j-i)}` sites, averages compose, and one step of averaging commutes with
block translations.
-/

public section

namespace SigmaModel.CalScalarLong

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid}

/-- The reference side of a level is `L^(j-i)` times that of a coarser level. -/
theorem sideAt_true_mul (s : Schedule) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s.J) :
    s.sideAt true i = s.sideAt true j * s.L ^ (j - i) := by
  have h : s.J - i = (s.J - j) + (j - i) := by omega
  simp only [Schedule.sideAt, ite_true, referenceSide, h, pow_add, mul_assoc]

private theorem foldl_div (s : Schedule) (i N : ℕ) (hN : i + N ≤ s.J) (a : ℕ × ℕ) :
    (List.range N).foldl (fun a k =>
      (axisIndex s.L (s.sideAt true (i + k) - s.L * s.sideAt true (i + k + 1)) a.1,
        axisIndex s.L (s.sideAt true (i + k) - s.L * s.sideAt true (i + k + 1)) a.2)) a =
      (a.1 / s.L ^ N, a.2 / s.L ^ N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h : s.sideAt true (i + N) - s.L * s.sideAt true (i + N + 1) = 0 := by
      rw [sideAt_true_mul s (Nat.le_succ (i + N)) (by omega),
        show (i + N).succ - (i + N) = 1 by omega, pow_one, mul_comm]
      exact Nat.sub_self _
    have hA : ∀ x : ℕ, axisIndex s.L 0 x = x / s.L := fun x => by
      unfold axisIndex
      simp
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, h, hA, Nat.div_div_eq_div_mul, pow_succ]

/-- The ancestor in closed form. -/
theorem ancestor_true {i j : Fin (s.J+1)} (hij : i ≤ j) (x : s.LevelSite true i) :
    Cal.ancestor s true i j x =
      (((x.1.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j)),
        ((x.2.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j))) := by
  have hij' : i.val ≤ j.val := hij
  have h := foldl_div s i.val (j.val - i.val) (by omega) (x.1.val, x.2.val)
  unfold Cal.ancestor
  dsimp only
  rw [h]

private theorem val_div (hs : s.Valid) {i j : Fin (s.J+1)} (hij : i ≤ j)
    (x : ZMod (s.sideAt true i)) :
    ((x.val / s.L ^ (j.val - i.val) : ℕ) : ZMod (s.sideAt true j)).val =
      x.val / s.L ^ (j.val - i.val) := by
  have _ := s.levelNeZero hs true i
  have hij' : i.val ≤ j.val := hij
  have hL : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  refine ZMod.val_natCast_of_lt ?_
  rw [Nat.div_lt_iff_lt_mul (pow_pos hL _), ← sideAt_true_mul s hij' (by omega)]
  exact ZMod.val_lt x

/-- Ancestors compose. -/
theorem ancestor_trans (hs : s.Valid) {i w j : Fin (s.J+1)} (hiw : i ≤ w) (hwj : w ≤ j)
    (x : s.LevelSite true i) :
    Cal.ancestor s true w j (Cal.ancestor s true i w x) = Cal.ancestor s true i j x := by
  have h1 : i.val ≤ w.val := hiw
  have h2 : w.val ≤ j.val := hwj
  have h : j.val - i.val = (w.val - i.val) + (j.val - w.val) := by omega
  rw [ancestor_true hwj, ancestor_true hiw, ancestor_true (hiw.trans hwj)]
  simp only [val_div hs hiw, Nat.div_div_eq_div_mul, ← pow_add, ← h]

private theorem card_axis (N M K : ℕ) [NeZero N] [NeZero M] (hN : N = M * K) (y : ZMod M) :
    (Finset.univ.filter fun x : ZMod N => ((x.val / K : ℕ) : ZMod M) = y).card = K := by
  have hK : 0 < K := by
    refine Nat.pos_of_ne_zero fun h => NeZero.ne N ?_
    rw [hN, h, mul_zero]
  have hlt : ∀ x : ZMod N, x.val / K < M := fun x => by
    rw [Nat.div_lt_iff_lt_mul hK, ← hN]
    exact ZMod.val_lt x
  have hmem : ∀ x : ZMod N, ((x.val / K : ℕ) : ZMod M) = y ↔ x.val / K = y.val := fun x => by
    constructor
    · intro h
      rw [← h, ZMod.val_natCast_of_lt (hlt x)]
    · intro h
      rw [h, ZMod.natCast_zmod_val]
  have hsum : ∀ a < K, K * y.val + a < N := fun a ha => by
    have h1 : K * (y.val + 1) ≤ K * M := Nat.mul_le_mul_left K (ZMod.val_lt y)
    rw [Nat.mul_add, Nat.mul_one, mul_comm K M, ← hN] at h1
    omega
  conv_rhs => rw [← Finset.card_range K]
  symm
  refine Finset.card_bij (fun a _ => ((K * y.val + a : ℕ) : ZMod N)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (hmem _).mpr ?_⟩
    rw [ZMod.val_natCast_of_lt (hsum a ha), Nat.mul_add_div hK, Nat.div_eq_of_lt ha, add_zero]
  · intro a ha b hb h
    rw [Finset.mem_range] at ha hb
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (hsum a ha), ZMod.val_natCast_of_lt (hsum b hb)] at this
    omega
  · intro x hx
    rw [Finset.mem_filter] at hx
    have h := (hmem x).mp hx.2
    refine ⟨x.val % K, Finset.mem_range.mpr (Nat.mod_lt _ hK), ?_⟩
    rw [← h, Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- A site of level `j` has `L^(2(j-i))` descendants at level `i`. -/
theorem card_descendants {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    (descendants s hs true i j {y}).card = (s.L ^ (j.val - i.val)) ^ 2 := by
  have _ := s.levelNeZero hs true i
  have _ := s.levelNeZero hs true j
  have hij' : i.val ≤ j.val := hij
  set K := s.L ^ (j.val - i.val) with hK
  have hN : s.sideAt true i = s.sideAt true j * K := sideAt_true_mul s hij' (by omega)
  have h : descendants s hs true i j {y} =
      (Finset.univ.filter fun x : ZMod (s.sideAt true i) =>
          ((x.val / K : ℕ) : ZMod (s.sideAt true j)) = y.1) ×ˢ
        (Finset.univ.filter fun x : ZMod (s.sideAt true i) =>
          ((x.val / K : ℕ) : ZMod (s.sideAt true j)) = y.2) := by
    ext x
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_product, ancestor_true hij, ← hK, Prod.ext_iff]
  rw [h, Finset.card_product, card_axis _ _ K hN, card_axis _ _ K hN, sq]

theorem card_descendants_pos {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    0 < (descendants s hs true i j {y}).card := by
  have hL : 0 < s.L := lt_of_lt_of_le two_pos hs.2.1
  rw [card_descendants hij]
  exact pow_pos (pow_pos hL _) _

section Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Averaging over two steps is averaging twice. -/
theorem average_trans {i w j : Fin (s.J+1)} (hiw : i ≤ w) (hwj : w ≤ j)
    (f : s.LevelSite true i → E) (y : s.LevelSite true j) :
    average s hs true i j f y =
      average s hs true w j (fun x => average s hs true i w f x) y := by
  have _ := s.levelNeZero hs true i
  have _ := s.levelNeZero hs true w
  have h1 : i.val ≤ w.val := hiw
  have h2 : w.val ≤ j.val := hwj
  unfold average
  dsimp only
  have hmaps : ∀ x ∈ descendants s hs true i j {y},
      Cal.ancestor s true i w x ∈ descendants s hs true w j {y} := fun x hx => by
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rwa [ancestor_trans hs hiw hwj]
  have hfib : ∀ z ∈ descendants s hs true w j {y},
      ((descendants s hs true i j {y}).filter fun x => Cal.ancestor s true i w x = z) =
        descendants s hs true i w {z} := fun z hz => by
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hz
    ext x
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [← ancestor_trans hs hiw hwj, h, hz]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hfib z hz, smul_smul]
  congr 1
  rw [card_descendants (hiw.trans hwj), card_descendants hwj, card_descendants hiw, ← mul_inv,
    ← Nat.cast_mul, ← mul_pow, ← pow_add,
    show j.val - w.val + (w.val - i.val) = j.val - i.val by omega]

theorem average_self (i : Fin (s.J+1)) (f : s.LevelSite true i → E)
    (y : s.LevelSite true i) : average s hs true i i f y = f y := by
  have _ := s.levelNeZero hs true i
  have h : descendants s hs true i i {y} = {y} := by
    ext x
    have hx : Cal.ancestor s true i i x = x := by
      rw [ancestor_true le_rfl]
      simp
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      hx]
  unfold average
  rw [h]
  simp

theorem norm_average_le (i j : Fin (s.J+1)) (f : s.LevelSite true i → E)
    (y : s.LevelSite true j) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖average s hs true i j f y‖ ≤ B := by
  unfold average
  dsimp only
  set S := descendants s hs true i j {y}
  rw [norm_smul, norm_inv, Real.norm_natCast]
  rcases Nat.eq_zero_or_pos S.card with h | h
  · rw [h]
    simpa using hB
  · rw [inv_mul_le_iff₀ (by exact_mod_cast h)]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun x _ => hf x).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]

theorem average_sub_smul (i j : Fin (s.J+1)) (f g : s.LevelSite true i → E) (c : ℝ)
    (y : s.LevelSite true j) :
    average s hs true i j (fun x => f x - c • g x) y =
      average s hs true i j f y - c • average s hs true i j g y := by
  unfold average
  dsimp only
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_comm c]

theorem average_clm [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (i j : Fin (s.J+1))
    (f : s.LevelSite true i → E) (y : s.LevelSite true j) :
    average s hs true i j (fun x => T (f x)) y = T (average s hs true i j f y) := by
  unfold average
  dsimp only
  rw [map_smul, map_sum]

end Module

/-- The fine translation which lifts the coarse translation `a`. -/
@[expose] noncomputable def blockLift (i : Fin s.J) (a : s.LevelSite true i.succ) :
    s.LevelSite true i.castSucc :=
  (((s.L * a.1.val : ℕ) : ZMod (s.sideAt true i.castSucc)),
    ((s.L * a.2.val : ℕ) : ZMod (s.sideAt true i.castSucc)))

theorem remainder_true (i : Fin s.J) : (s.grid hs true i).remainder = 0 := by
  change s.sideAt true i.val - s.L * s.sideAt true (i.val + 1) = 0
  rw [sideAt_true_mul s (Nat.le_succ i.val) (by omega),
    show i.val.succ - i.val = 1 by omega, pow_one, mul_comm]
  exact Nat.sub_self _

/-- One step of the ancestor map commutes with block translations. -/
theorem ancestor_add_lift (i : Fin s.J) (hg : (s.grid hs true i).Legal)
    (a : s.LevelSite true i.succ) (x : s.LevelSite true i.castSucc) :
    Cal.ancestor s true i.castSucc i.succ (x + blockLift i a) =
      Cal.ancestor s true i.castSucc i.succ x + a := by
  have h1 : ∀ z : s.LevelSite true i.castSucc,
      Cal.ancestor s true i.castSucc i.succ z =
        (CompactLocalCentres.blockAxis (s.grid hs true i) z.1,
          CompactLocalCentres.blockAxis (s.grid hs true i) z.2) := fun z => by
    rw [ancestor_true (Fin.castSucc_lt_succ (i := i)).le]
    have h : i.succ.val - i.castSucc.val = 1 := by simp
    rw [h, pow_one]
    rfl
  have ha := (CompactLocalCentres.block_translate _ hg (remainder_true i) x.1 a.1).1
  have hb := (CompactLocalCentres.block_translate _ hg (remainder_true i) x.2 a.2).1
  rw [h1, h1]
  exact Prod.ext ha hb

/-- One step of averaging commutes with block translations. -/
theorem average_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin s.J)
    (hg : (s.grid hs true i).Legal) (a x : s.LevelSite true i.succ)
    (f : s.LevelSite true i.castSucc → E) :
    average s hs true i.castSucc i.succ f (x + a) =
      average s hs true i.castSucc i.succ (fun z => f (z + blockLift i a)) x := by
  have _ := s.levelNeZero hs true i.castSucc
  have h : descendants s hs true i.castSucc i.succ {x + a} =
      (descendants s hs true i.castSucc i.succ {x}).map
        (Equiv.addRight (blockLift i a)).toEmbedding := by
    ext z
    simp only [descendants, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.mem_map_equiv, Equiv.addRight_symm, Equiv.coe_addRight]
    have hz := ancestor_add_lift i hg a (z + -blockLift i a)
    rw [neg_add_cancel_right] at hz
    rw [hz, add_left_inj]
  unfold average
  dsimp only
  rw [h, Finset.card_map, Finset.sum_map]
  rfl

end SigmaModel.CalScalarLong
