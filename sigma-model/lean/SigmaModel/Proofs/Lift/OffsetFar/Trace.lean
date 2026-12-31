module

public import SigmaModel.Proofs.Lift.OffsetFar.LocalFields
public import SigmaModel.Proofs.Lift.Growth.Trace

/-! LiftOffsetFar. The local field expansion on the joint spin domain, L4106–L4109. -/

public section

namespace SigmaModel.LiftOffsetFar

open Bg Classical LiftGrowth
open scoped Matrix

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

private theorem plane_injective : Function.Injective (planeGenerator (n := n)) := by
  intro a b h
  have he := congrArg (fun G : Amb n →L[ℝ] Amb n =>
    G (EuclideanSpace.single a.val.1 1) a.val.2) h
  have ha := a.property
  have hb := b.property
  have hentry (c : RotPlane n) :
      planeGenerator c (EuclideanSpace.single a.val.1 1) a.val.2 =
        (if c.val.1 = a.val.1 ∧ c.val.2 = a.val.2 then 1 else 0) -
        (if c.val.2 = a.val.1 ∧ c.val.1 = a.val.2 then 1 else 0) := by
    simp [planeGenerator, spinGenerator, EuclideanSpace.inner_single_left,
      PiLp.single_apply, ite_and, eq_comm]
    split_ifs <;> simp_all [eq_comm]
  rw [hentry a, hentry b] at he
  simp only [true_and, ite_true, ha.ne', false_and, ite_false, sub_zero] at he
  split at he
  · rename_i hab
    exact Subtype.ext (Prod.ext hab.1.symm hab.2.symm)
  · split at he <;> norm_num at he

omit [Fintype X] [Fintype Y] in
private theorem left_injective : Function.Injective (leftLetter (X := X) (Y := Y) (n := n)) := by
  intro a b h
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst h))
    (plane_injective (congrArg Prod.snd h))

/-- Attach the left columns and the unit right coefficient to a joint rotation field. -/
@[expose] def jointFields (M : ColumnData X Y n) (pos : X ⊕ Y → ℝ)
    (centre : LiftLabel Y n → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hleft : ∀ a x, x ∈ M.support a → |pos (.inl x.1) - centre a| ≤ R)
    (hright : ∀ a, |pos (.inr a.1) - centre a| ≤ R)
    (hvan : ∀ a x (w : LocWord (X ⊕ Y) n),
      (∃ l ∈ w, R < |pos l.1 - centre a|) → rotWord w (M.coeff x a) = 0) :
    LocalFields (X ⊕ Y) (LiftLabel Y n) n where
  support a := rightLetter a :: (M.support a).toList.map leftLetter
  coeff a j := if h : ∃ x, leftLetter x = j then M.coeff (Classical.choose h) a else fun _ => 1
  smooth a j := by
    split
    · exact M.smooth _ _
    · exact contDiff_const
  unit a j hj := by
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList] at hj
    rcases hj with rfl | ⟨x, _, rfl⟩
    · exact plane_unit _
    · exact plane_unit _
  pos := pos
  centre := centre
  radius := R
  radius_nonneg := hR
  near a j hj := by
    simp only [List.mem_cons, List.mem_map, Finset.mem_toList] at hj
    rcases hj with rfl | ⟨x, hx, rfl⟩
    · exact hright a
    · exact hleft a x hx
  vanish a j w hw := by
    split
    · exact hvan _ _ _ hw
    · have hne : w ≠ [] := by rintro rfl; simp at hw
      induction w with
      | nil => contradiction
      | cons l w ih =>
        by_cases he : w = []
        · subst w
          funext v
          simp [rotWord, rotDeriv]
        · have h : rotWord w (fun _ : Joint X Y n => (1 : ℝ)) = 0 := by
            clear ih hw hne
            induction w with
            | nil => contradiction
            | cons l w ih =>
              by_cases he' : w = []
              · subst w; funext v; simp [rotWord, rotDeriv]
              · rw [rotWord, ih he']
                funext v
                simp [rotDeriv, show (0 : Joint X Y n → ℝ) = fun _ => 0 from rfl]
          rw [rotWord, h]
          funext v
          simp [rotDeriv, show (0 : Joint X Y n → ℝ) = fun _ => 0 from rfl]

variable (M : ColumnData X Y n) (pos : X ⊕ Y → ℝ) (centre : LiftLabel Y n → ℝ)
    (R : ℝ) (hR : 0 ≤ R)
    (hleft : ∀ a x, x ∈ M.support a → |pos (.inl x.1) - centre a| ≤ R)
    (hright : ∀ a, |pos (.inr a.1) - centre a| ≤ R)
    (hvan : ∀ a x (w : LocWord (X ⊕ Y) n),
      (∃ l ∈ w, R < |pos l.1 - centre a|) → rotWord w (M.coeff x a) = 0)

local notation "N" => jointFields M pos centre R hR hleft hright hvan

theorem joint_coeff_left (a : LiftLabel Y n) (x : LiftLabel X n) :
    (N).coeff a (leftLetter x) = M.coeff x a := by
  change (if h : ∃ y, leftLetter y = leftLetter x then M.coeff (Classical.choose h) a
    else fun _ => 1) = _
  have h : ∃ y, leftLetter (Y := Y) y = leftLetter x := ⟨x, rfl⟩
  rw [dite_eq_left h, left_injective (Classical.choose_spec h)]

theorem joint_coeff_right (a b : LiftLabel Y n) :
    (N).coeff a (rightLetter b) = fun _ => 1 := by
  change (if h : ∃ y, leftLetter y = rightLetter b then M.coeff (Classical.choose h) a
    else fun _ => 1) = _
  apply dite_eq_right
  rintro ⟨y, hy⟩
  have h : (Sum.inl y.1 : X ⊕ Y) = Sum.inr b.1 := congrArg Prod.fst hy
  cases h

theorem joint_along (a : LiftLabel Y n) (F : Joint X Y n → ℝ) :
    (N).along a F = M.along a F := by
  funext v
  simp only [LocalFields.along, jointFields, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def]
  -- Keep the two coefficient identifications folded.
  change (N).coeff a (rightLetter a) v * rotWord [rightLetter a] F v +
    ((M.support a).toList.map fun x => (N).coeff a (leftLetter x) v *
      rotWord [leftLetter x] F v).sum = _
  simp_rw [joint_coeff_left, joint_coeff_right, one_mul]
  rw [ColumnData.along, add_comm]
  congr 1
  exact Multiset.sum_map_toList _ _

theorem joint_divergence (a : LiftLabel Y n) : (N).divergence a = M.divergence a := by
  funext v
  simp only [LocalFields.divergence, jointFields, List.map_cons, List.sum_cons,
    List.map_map, Function.comp_def]
  change rotWord [rightLetter a] ((N).coeff a (rightLetter a)) v +
    ((M.support a).toList.map fun x =>
      rotWord [leftLetter x] ((N).coeff a (leftLetter x)) v).sum = _
  simp_rw [joint_coeff_left, joint_coeff_right]
  have hzero : rotWord [rightLetter a] (fun _ : Joint X Y n => (1 : ℝ)) v = 0 := by
    simp [rotWord, rotDeriv]
  rw [hzero, zero_add, ColumnData.divergence]
  exact Multiset.sum_map_toList _ _

theorem joint_alongWord (w : List (LiftLabel Y n)) (F : Joint X Y n → ℝ) :
    (N).alongWord F w = M.alongWord w F := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [LocalFields.alongWord, ColumnData.alongWord, ih, joint_along]

theorem joint_jet (r : ℕ) (P : ℝ) (hP : 1 ≤ P)
    (hjet : ∀ a x (u : LocWord (X ⊕ Y) n), u.length ≤ r → u.IsUnit →
      ∀ q : Config (X ⊕ Y) n, |rotWord u (M.coeff x a) (ambientConfig q)| ≤ P)
    (a : LiftLabel Y n) (j : Letter (X ⊕ Y) n) (u : LocWord (X ⊕ Y) n)
    (hu : u.length ≤ r) (hU : u.IsUnit) (q : Config (X ⊕ Y) n) :
    |rotWord u ((N).coeff a j) (ambientConfig q)| ≤ P := by
  change |rotWord u (if h : ∃ x, leftLetter x = j then M.coeff (Classical.choose h) a
    else fun _ => 1) (ambientConfig q)| ≤ P
  split
  · exact hjet _ _ _ hu hU q
  · induction u with
    | nil => simpa [rotWord] using hP
    | cons l u ih =>
      have h : rotWord (l :: u) (fun _ : Joint X Y n => (1 : ℝ)) = 0 := by
        clear ih hu hU
        induction u generalizing l with
        | nil => funext v; simp [rotWord, rotDeriv]
        | cons k u ih =>
          rw [rotWord, ih k]
          funext v
          simp [rotDeriv, show (0 : Joint X Y n → ℝ) = fun _ => 0 from rfl]
      rw [h]
      simp only [Pi.zero_apply, abs_zero]
      linarith

theorem joint_length (a : LiftLabel Y n) :
    ((N).support a).length = (M.support a).card + 1 := by
  simp [jointFields, Nat.add_comm]

theorem joint_error_word (F : Joint X Y n → ℝ) (hF : ContDiff ℝ (⊤ : ENat) F)
    (f : Config X n → Config Y n → ℝ)
    (he : ∀ q V, F (ambientConfig (Sum.elim q V)) = f q V)
    (U : LiftKernel X Y n)
    (hU : ∀ x a q V, M.coeff x a (ambientConfig (Sum.elim q V)) = U q V x a)
    (a : LiftLabel Y n) (w : List (LiftLabel Y n)) (q : Config X n) (V : Config Y n) :
    (N).alongWord (fun v => (N).along a F v - (N).divergence a v) w
      (ambientConfig (Sum.elim q V)) =
      liftAlongWord U w (liftJointDiv f U (Pi.single a 1)) q V := by
  rw [joint_alongWord, joint_along, joint_divergence]
  exact M.alongWord_trace hU w (M.error_smooth a hF)
    (M.error_trace hU a hF he) q V

end
end SigmaModel.LiftOffsetFar
