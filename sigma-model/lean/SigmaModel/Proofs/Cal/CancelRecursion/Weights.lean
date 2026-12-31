module

public import SigmaModel.Statements.Cal.Cancel
public import SigmaModel.Proofs.Cal.CancelRecursion.Step
import SigmaModel.Proofs.Compact.GridFacts.Weights

/-!
# The one-step block weights of `CalCancelRecursion`
The three propagations of P2:L4891 are averages over one block: a single child, the uniform
average `A` or the bump average `Q`.
-/

public section

namespace SigmaModel.CalCancelRecursion

open Compact Stiff Cal

variable {s : Schedule} {hs : s.Valid} (i : Fin s.J)

theorem ancestor_succ (x : s.LevelSite true i.castSucc) :
    Cal.ancestor s true i.castSucc i.succ x = (s.grid hs true i).index x := by
  have h : (i.succ : ℕ) - (i.castSucc : ℕ) = 1 := by simp
  unfold Cal.ancestor
  simp only [h, List.range_one, List.foldl_cons, List.foldl_nil, Nat.add_zero]
  rfl

theorem ancestor_self (k : Fin (s.J+1)) [NeZero (s.sideAt true k)] (x : s.LevelSite true k) :
    Cal.ancestor s true k k x = x := by
  unfold Cal.ancestor
  simp only [Nat.sub_self, List.range_zero, List.foldl_nil]
  exact Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)

theorem mem_block (y : (s.grid hs true i).Y) (x : (s.grid hs true i).X) :
    x ∈ (s.grid hs true i).block y ↔ (s.grid hs true i).index x = y := by
  classical
  simp [Grid.block]

theorem descendants_succ (y : s.LevelSite true i.succ) :
    descendants s hs true i.castSucc i.succ {y} = (s.grid hs true i).block y := by
  have := s.levelNeZero hs true i.castSucc
  refine Finset.ext fun x => ?_
  have h1 : x ∈ descendants s hs true i.castSucc i.succ {y} ↔
      Cal.ancestor s true i.castSucc i.succ x = y := by
    unfold descendants
    exact Finset.mem_filter.trans
      ((and_iff_right (Finset.mem_univ _)).trans Finset.mem_singleton)
  refine h1.trans ?_
  rw [ancestor_succ (hs := hs)]
  exact (mem_block i y x).symm

theorem bumpWeight_succ {φ : ℝ → ℝ} (y : s.LevelSite true i.succ)
    (x : s.LevelSite true i.castSucc) :
    bumpWeight s hs true φ i.castSucc i.succ y x = (s.grid hs true i).Q φ y x := by
  have := s.levelNeZero hs true i.castSucc
  have hf : (Finset.univ.filter fun k : Fin s.J =>
      (i.castSucc : ℕ) ≤ k.val ∧ k.val < (i.succ : ℕ)) = {i} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.val_castSucc,
      Fin.val_succ, Fin.ext_iff]
    omega
  unfold bumpWeight
  rw [hf, Finset.prod_singleton, ancestor_self, ancestor_succ (hs := hs)]
  split
  · rename_i h
    rw [h]
  · rename_i h
    have h0 : (s.grid hs true i).raw φ y x = 0 := ite_eq_right h
    unfold Grid.Q
    rw [h0, zero_div]

/-- The weights of the step, in the three modes. -/
@[expose] noncomputable def weight (s : Schedule) (hs : s.Valid) (φ : ℝ → ℝ) (mode : Option Bool)
    (child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc) (i : Fin s.J)
    (y : (s.grid hs true i).Y) (x : (s.grid hs true i).X) : ℝ := by
  classical
  exact match mode with
    | none => if x = child i y then 1 else 0
    | some false => if x ∈ (s.grid hs true i).block y then
        (((s.grid hs true i).block y).card : ℝ)⁻¹ else 0
    | some true => (s.grid hs true i).Q φ y x

variable {φ : ℝ → ℝ} {mode : Option Bool}
  {child : ∀ i : Fin s.J, s.LevelSite true i.succ → s.LevelSite true i.castSucc}

/-- The weighted sum is the propagation of the statement. -/
theorem weight_sum_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y : (s.grid hs true i).Y) (f : (s.grid hs true i).X → E) :
    (∑ x, weight s hs φ mode child i y x • f x) =
      match mode with
      | none => f (child i y)
      | some false => average s hs true i.castSucc i.succ f y
      | some true => bumpAverage s hs true φ i.castSucc i.succ f y := by
  classical
  have := s.levelNeZero hs true i.castSucc
  rcases mode with _ | _ | _
  · simp only [weight, ite_smul, one_smul, zero_smul]
    exact (Finset.sum_eq_single (child i y) (fun x _ hx => ite_eq_right hx)
      fun h => absurd (Finset.mem_univ _) h).trans (ite_eq_left rfl)
  · have hd : descendants s hs true i.castSucc i.succ {y} = (s.grid hs true i).block y :=
      descendants_succ i y
    refine Eq.trans ?_ (congrArg (fun D : Finset (s.grid hs true i).X =>
      (D.card : ℝ)⁻¹ • ∑ x ∈ D, f x) hd.symm)
    simp only [weight, ite_smul, zero_smul]
    rw [Finset.smul_sum]
    exact Fintype.sum_ite_mem ((s.grid hs true i).block y) fun x =>
      (((s.grid hs true i).block y).card : ℝ)⁻¹ • f x
  · unfold bumpAverage
    refine Finset.sum_congr
      (Finset.ext fun x => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) fun x _ => ?_
    exact congrArg (· • f x) (bumpWeight_succ i y x).symm

theorem block_nonempty (hφ : IsBump φ) (hg : (s.grid hs true i).Legal)
    (hL : 10 ≤ (s.grid hs true i).L) (y : (s.grid hs true i).Y) :
    ((s.grid hs true i).block y).Nonempty := by
  by_contra h
  have h0 : ∀ x, (s.grid hs true i).Q φ y x = 0 := by
    intro x
    have hx : (s.grid hs true i).index x ≠ y := fun hx =>
      h ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    have h1 : (s.grid hs true i).raw φ y x = 0 := ite_eq_right hx
    unfold Grid.Q
    rw [h1, zero_div]
  have h1 := CompactGridFacts.Q_sum hφ hg hL y
  simp only [h0, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

theorem weight_blocks (hφ : IsBump φ) (hg : (s.grid hs true i).Legal)
    (hr : (s.grid hs true i).remainder = 0) (hL : 10 ≤ (s.grid hs true i).L)
    (hchild : mode = none → ∀ i y, (s.grid hs true i).index (child i y) = y)
    {m : ℕ} (hm : 20 ≤ m) (Bs : (s.grid hs true i).Y → Finset (s.grid hs true i).Y)
    (hBs : Bs = (fun _ => Finset.univ) ∨ Bs = fun y => Compact.ball y (m / 2)) :
    Blocks (s.grid hs true i) m mode.isSome (weight s hs φ mode child i) Bs := by
  classical
  have := s.levelNeZero hs true i.castSucc
  have hsupp : ∀ y x, weight s hs φ mode child i y x ≠ 0 → (s.grid hs true i).index x = y := by
    intro y x h
    rcases mode with _ | _ | _
    · simp only [weight, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
      rw [h]
      exact hchild rfl i y
    · simp only [weight, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
      exact (Finset.mem_filter.1 h.1).2
    · by_contra hx
      have h1 : (s.grid hs true i).raw φ y x = 0 := ite_eq_right hx
      refine h ?_
      change (s.grid hs true i).Q φ y x = 0
      unfold Grid.Q
      rw [h1, zero_div]
  refine ⟨fun y x => ?_, fun y => ?_, fun y x h z hz => ?_, fun hτ a y x => ?_, fun a y => ?_⟩
  · rcases mode with _ | _ | _
    · simp only [weight]
      split <;> norm_num
    · simp only [weight]
      split <;> positivity
    · exact CompactGridFacts.Q_nonneg hφ _ _ _
  · rcases mode with _ | _ | _
    · simp only [weight]
      exact (Finset.sum_eq_single (child i y) (fun x _ hx => ite_eq_right hx)
        fun h => absurd (Finset.mem_univ _) h).trans (ite_eq_left rfl)
    · simp only [weight]
      rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      refine mul_inv_cancel₀ (Nat.cast_ne_zero.2 ?_)
      exact (Finset.card_pos.2 (block_nonempty i hφ hg hL y)).ne'
    · exact CompactGridFacts.Q_sum hφ hg hL y
  · rcases hBs with rfl | rfl
    · exact Finset.mem_univ _
    · exact index_mem_ball hg hL hm (hsupp y x h) hz
  · have hmem : ∀ y x, x + shift (s.grid hs true i) a ∈ (s.grid hs true i).block (y + a) ↔
        x ∈ (s.grid hs true i).block y := by
      intro y x
      simp only [Grid.block, Finset.mem_filter, Finset.mem_univ, true_and, index_add hg hr,
        add_left_inj]
    have hcard : ((s.grid hs true i).block (y + a)).card = ((s.grid hs true i).block y).card :=
      (Finset.card_equiv (Equiv.addRight (shift (s.grid hs true i) a))
        fun x => (hmem y x).symm).symm
    rcases mode with _ | _ | _
    · exact Bool.noConfusion hτ
    · simp only [weight, hmem, hcard]
    · exact Q_add φ hg hr a y x
  · rcases hBs with rfl | rfl
    · simp
    · have := (s.grid hs true i).coarse_pos
      ext Y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← sub_eq_add_neg, mem_ball_shift]

end SigmaModel.CalCancelRecursion
