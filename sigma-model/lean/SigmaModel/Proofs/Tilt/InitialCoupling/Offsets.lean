module

public import SigmaModel.Defs.Cal.Averages
public import SigmaModel.Proofs.Compact.GridFacts.Weights
public import SigmaModel.Proofs.Tilt.PathBoxes.Children
public import SigmaModel.Proofs.Tilt.PathGain.Ancestors

/-!
# The fine sites read by a block average (P2:L5622–5624)

For `TiltInitialCoupling`. On the reference grids the bump weights have unit mass, and a block
average at a block with offset `a` about `L^(k-m) x` reads only sites with offsets of size at
most `L^m (|a|+1)` about `L^k x`.
-/

public section

open SigmaModel.Compact SigmaModel.Cal SigmaModel.Tilt

namespace SigmaModel.TiltInitialCoupling

variable {s : Schedule} (hs : s.Valid)

/-- The side of level `i` is the side of level `j` times a power of `L`. -/
private theorem side_eq {i j : Fin (s.J+1)} (hij : i ≤ j) :
    s.sideAt true i = s.L^(j.val-i.val) * s.sideAt true j := by
  have h : i.val ≤ j.val := hij
  have hj := j.isLt
  have he : s.J - i.val = (j.val - i.val) + (s.J - j.val) := by omega
  simp only [Schedule.sideAt, ite_true, referenceSide]
  rw [he, pow_add]
  ring

include hs in
/-- A site below a block with offset at most `d` has offset at most `L^m (d+1)`. -/
theorem exists_offset_of_ancestor (x : s.LevelSite true (Fin.last s.J))
    {i j : Fin (s.J+1)} (hij : i ≤ j) {d : ℕ} {a : Site 0 0} (ha : a ∈ offsetBox d)
    (z : s.LevelSite true i)
    (h : Cal.ancestor s true i j z = placed s.L (s.J-j.val) x a) :
    ∃ b ∈ offsetBox (s.L^(j.val-i.val) * (d+1)), z = placed s.L (s.J-i.val) x b := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true j
  have hL : 0 < s.L := by have := hs.2.1; omega
  set m := j.val - i.val with hm
  have hP : 0 < s.L^m := pow_pos hL m
  have hk : s.J - i.val = m + (s.J - j.val) := by
    have h' : i.val ≤ j.val := hij
    have := j.isLt
    omega
  have hf : s.sideAt true i = s.L^m * s.sideAt true j := side_eq hij
  rw [TiltPathGain.ancestor_reference s i j hij, ← hm] at h
  replace ha := (PathBoxes.mem_offsetBox_iff d a.1 a.2).mp ha
  have coordinate : ∀ (w : ZMod (s.sideAt true i)) (y : ℕ) (c : ℤ),
      (-(d : ℤ) ≤ c ∧ c ≤ d) →
      ((w.val / s.L^m : ℕ) : ZMod (s.sideAt true j))
          = ((s.L^(s.J-j.val) * y : ℕ) : ZMod (s.sideAt true j)) + (c : ZMod _) →
      ∃ e : ℤ, (-((s.L^m * (d+1) : ℕ) : ℤ) ≤ e ∧ e ≤ ((s.L^m * (d+1) : ℕ) : ℤ)) ∧
        w = ((s.L^(s.J-i.val) * y : ℕ) : ZMod (s.sideAt true i)) + (e : ZMod _) := by
    intro w y c hc hw
    have hq : ((w.val / s.L^m : ℕ) : ZMod (s.sideAt true j))
        = ((((s.L^(s.J-j.val) * y : ℕ) : ℤ) + c : ℤ) : ZMod (s.sideAt true j)) := by
      rw [hw, Int.cast_add, Int.cast_natCast]
    refine ⟨(s.L^m : ℕ) * c + (w.val % s.L^m : ℕ), ?_, ?_⟩
    · have hr : ((w.val % s.L^m : ℕ) : ℤ) ≤ (s.L^m : ℕ) := by
        exact_mod_cast (Nat.mod_lt _ hP).le
      have h0 : (0 : ℤ) ≤ ((w.val % s.L^m : ℕ) : ℤ) := Int.natCast_nonneg _
      have hp0 : (0 : ℤ) ≤ ((s.L^m : ℕ) : ℤ) := Int.natCast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hc.1 hp0
      have h2 := mul_le_mul_of_nonneg_left hc.2 hp0
      rw [Nat.cast_mul (s.L^m) (d+1), Nat.cast_add_one]
      constructor <;> linarith
    · refine (PathBoxes.cast_eq_of_div hf w _ hq).trans ?_
      rw [hk, pow_add]
      push_cast
      ring
  obtain ⟨b₁, hb₁, h₁⟩ := coordinate z.1 x.1.val _ ha.1 (congrArg Prod.fst h)
  obtain ⟨b₂, hb₂, h₂⟩ := coordinate z.2 x.2.val _ ha.2 (congrArg Prod.snd h)
  exact ⟨(b₁, b₂), (PathBoxes.mem_offsetBox_iff _ _ _).mpr ⟨hb₁, hb₂⟩, Prod.ext h₁ h₂⟩

/-- The ancestor at the next level is the block index of the ancestor. -/
private theorem ancestor_succ {i : Fin (s.J+1)} (k : Fin s.J) (hik : i ≤ k.castSucc)
    (hs : s.Valid) (x : s.LevelSite true i) :
    Cal.ancestor s true i k.succ x =
      (s.grid hs true k).index (Cal.ancestor s true i k.castSucc x) := by
  have := s.levelNeZero hs true i
  have := s.levelNeZero hs true k.castSucc
  have hik' : i.val ≤ k.val := hik
  have h1 : i ≤ k.succ := hik.trans (Fin.castSucc_lt_succ).le
  have hL : 0 < s.L := by have := hs.2.1; omega
  have hlt : ∀ n < s.sideAt true i, n / s.L^(k.val-i.val) < s.sideAt true k.castSucc := by
    intro n hn
    rw [Nat.div_lt_iff_lt_mul (pow_pos hL _), mul_comm]
    exact hn.trans_eq (side_eq hik)
  have v1 : (Cal.ancestor s true i k.castSucc x).1.val = x.1.val / s.L^(k.val-i.val) := by
    rw [TiltPathGain.ancestor_reference s i _ hik]
    exact ZMod.val_natCast_of_lt (hlt _ (ZMod.val_lt _))
  have v2 : (Cal.ancestor s true i k.castSucc x).2.val = x.2.val / s.L^(k.val-i.val) := by
    rw [TiltPathGain.ancestor_reference s i _ hik]
    exact ZMod.val_natCast_of_lt (hlt _ (ZMod.val_lt _))
  have hi := PathBoxes.index_reference s hs k (Cal.ancestor s true i k.castSucc x)
  refine Eq.trans ?_ hi.symm
  rw [TiltPathGain.ancestor_reference s i _ h1]
  have he : k.succ.val - i.val = (k.val - i.val) + 1 := by
    rw [Fin.val_succ]
    omega
  rw [he, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact Prod.ext (congrArg (fun a => ((a / s.L : ℕ) : ZMod (s.sideAt true (k.val+1)))) v1.symm)
    (congrArg (fun a => ((a / s.L : ℕ) : ZMod (s.sideAt true (k.val+1)))) v2.symm)

/-- One more level multiplies the weight by the one-step weight. -/
private theorem bumpWeight_succ (φ : ℝ → ℝ) {i : Fin (s.J+1)} (k : Fin s.J)
    (hik : i ≤ k.castSucc) (y : s.LevelSite true k.succ) (x : s.LevelSite true i) :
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
  have hp := ancestor_succ k hik hs x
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

theorem bumpWeight_nonneg {φ : ℝ → ℝ} (hφ : IsBump φ) (i j : Fin (s.J+1))
    (y : s.LevelSite true j) (x : s.LevelSite true i) : 0 ≤ bumpWeight s hs true φ i j y x := by
  unfold bumpWeight
  split_ifs
  · exact Finset.prod_nonneg fun k _ => CompactGridFacts.Q_nonneg hφ _ _ _
  · exact le_rfl

/-- The bump weights of a block have unit mass. -/
theorem bumpWeight_sum {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal) (hL : 10 ≤ s.L)
    {i j : Fin (s.J+1)} (hij : i ≤ j) (y : s.LevelSite true j) :
    letI := s.levelNeZero hs true i
    ∑ x : s.LevelSite true i, bumpWeight s hs true φ i j y x = 1 := by
  let := s.levelNeZero hs true i
  have base : ∀ y : s.LevelSite true i,
      ∑ x : s.LevelSite true i, bumpWeight s hs true φ i i y x = 1 := by
    intro y
    have he : (Finset.univ.filter fun k : Fin s.J => i.val ≤ k.val ∧ k.val < i.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ h => by omega
    have ha : ∀ x : s.LevelSite true i, Cal.ancestor s true i i x = x := by
      intro x
      rw [TiltPathGain.ancestor_reference s i i le_rfl]
      simp only [Nat.sub_self, pow_zero, Nat.div_one]
      exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)
    simp only [bumpWeight, ha, he, Finset.prod_empty, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  induction j using Fin.induction with
  | zero =>
    obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
    exact base y
  | succ k ih =>
    rcases hij.eq_or_lt with h | h
    · subst h
      exact base y
    have hik : i ≤ k.castSucc := Fin.le_castSucc_iff.mpr h
    let := s.levelNeZero hs true k.castSucc
    have step : ∀ x : s.LevelSite true i, bumpWeight s hs true φ i k.succ y x =
        ∑ z : s.LevelSite true k.castSucc,
          (s.grid hs true k).Q φ y z * bumpWeight s hs true φ i k.castSucc z x := by
      intro x
      rw [bumpWeight_succ hs φ k hik]
      symm
      refine Finset.sum_eq_single (Cal.ancestor s true i k.castSucc x) (fun z _ hz => ?_)
        (fun h => (h (Finset.mem_univ _)).elim)
      have h0 : bumpWeight s hs true φ i k.castSucc z x = 0 := ite_eq_right (Ne.symm hz)
      rw [h0, mul_zero]
    simp only [step]
    rw [Finset.sum_comm]
    have hin : ∀ z : s.LevelSite true k.castSucc,
        ∑ x : s.LevelSite true i,
          (s.grid hs true k).Q φ y z * bumpWeight s hs true φ i k.castSucc z x
          = (s.grid hs true k).Q φ y z := by
      intro z
      rw [← Finset.mul_sum, ih hik z, mul_one]
    simp only [hin]
    exact CompactGridFacts.Q_sum hφ (hleg k) hL y

/-- A block average is bounded by a bound for the values at the sites below the block. -/
theorem norm_bumpAverage_le_of_ancestor {φ : ℝ → ℝ} (hφ : IsBump φ)
    (hleg : ∀ k : Fin s.J, (s.grid hs true k).Legal) (hL : 10 ≤ s.L)
    {i j : Fin (s.J+1)} (hij : i ≤ j) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : s.LevelSite true i → F) (y : s.LevelSite true j) {B : ℝ}
    (hf : ∀ x, Cal.ancestor s true i j x = y → ‖f x‖ ≤ B) :
    ‖bumpAverage s hs true φ i j f y‖ ≤ B := by
  let := s.levelNeZero hs true i
  unfold bumpAverage
  calc ‖∑ x, bumpWeight s hs true φ i j y x • f x‖
      ≤ ∑ x, bumpWeight s hs true φ i j y x * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        have h := bumpWeight_nonneg hs hφ i j y x
        rw [norm_smul, Real.norm_of_nonneg h]
        by_cases hx : Cal.ancestor s true i j x = y
        · exact mul_le_mul_of_nonneg_left (hf x hx) h
        · have h0 : bumpWeight s hs true φ i j y x = 0 := ite_eq_right hx
          rw [h0, zero_mul, zero_mul]
    _ = B := by rw [← Finset.sum_mul, bumpWeight_sum hs hφ hleg hL hij y, one_mul]

end SigmaModel.TiltInitialCoupling
