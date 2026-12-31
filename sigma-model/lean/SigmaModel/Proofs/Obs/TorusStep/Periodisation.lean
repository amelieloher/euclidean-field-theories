module

public import SigmaModel.Statements.Obs.Edges
public import SigmaModel.Proofs.Obs.Fold.KernelAlgebra
import SigmaModel.Proofs.Obs.Fold.FoldProduct
import SigmaModel.Proofs.Obs.Fold.FoldBound

/-!
# Periodisation on sites, edges and rows for TorusStep (L782, L1011)

All index spaces use free actions of the same period group. The two lattice actions can translate
by different vectors. Folding commutes with products, transposition and linear combinations.
-/

@[expose] public section

open scoped Matrix

namespace SigmaModel.ObsTorus

open ObsFold

/-- A quotient of an index space by a free period action, with chosen representatives. -/
structure PeriodQuotient (Γ X Y : Type) [AddGroup Γ] where
  lift : Y → X
  proj : X → Y
  shift : Γ → X → X
  zero_shift : ∀ x, shift 0 x = x
  add_shift : ∀ a b x, shift (a + b) x = shift a (shift b x)
  proj_lift : Function.RightInverse lift proj
  orbit : ∀ x y, proj x = proj y ↔ ∃ a, shift a x = y
  free : ∀ a x, shift a x = x → a = 0

namespace PeriodQuotient

variable {Γ X Y Z U V W : Type} [AddGroup Γ]

theorem proj_shift (P : PeriodQuotient Γ X U) (a : Γ) (x : X) :
    P.proj (P.shift a x) = P.proj x :=
  ((P.orbit _ _).mpr ⟨a, rfl⟩).symm

@[instance_reducible] private def action (P : PeriodQuotient Γ X U) : AddAction Γ X where
  vadd := P.shift
  zero_vadd := P.zero_shift
  add_vadd := P.add_shift

private def shiftEquiv (P : PeriodQuotient Γ X U) (a : Γ) : X ≃ X where
  toFun := P.shift a
  invFun := P.shift (-a)
  left_inv x := by rw [← P.add_shift, neg_add_cancel, P.zero_shift]
  right_inv x := by rw [← P.add_shift, add_neg_cancel, P.zero_shift]

private noncomputable def fibre (P : PeriodQuotient Γ X U) (u : U) :
    Γ ≃ {x : X // P.proj x = u} :=
  Equiv.ofBijective (fun a => ⟨P.shift a (P.lift u), (P.proj_shift _ _).trans (P.proj_lift _)⟩)
    ⟨by
      intro a b h
      have he := congrArg (fun z : {x // P.proj x = u} => P.shift (-b) z.val) h
      change P.shift (-b) (P.shift a (P.lift u)) = P.shift (-b) (P.shift b (P.lift u)) at he
      rw [← P.add_shift, ← P.add_shift, neg_add_cancel, P.zero_shift] at he
      have hf := P.free _ _ he
      exact (neg_add_eq_zero.mp hf).symm,
    by
      intro x
      obtain ⟨a, ha⟩ := (P.orbit (P.lift u) x.val).mp ((P.proj_lift _).trans x.property.symm)
      exact ⟨a, Subtype.ext ha⟩⟩

def sites {G : Type} [AddCommGroup G] (T : Periods G) (s : Γ →+ Lattice)
    (hs : ∀ x, T.proj x = 0 ↔ x ∈ Set.range s) (hi : Function.Injective s) :
    PeriodQuotient Γ Lattice G where
  lift := T.lift
  proj := T.proj
  shift a x := s a + x
  zero_shift x := by simp
  add_shift a b x := by rw [map_add, add_assoc]
  proj_lift := T.proj_lift
  orbit x y := by
    constructor
    · intro he
      have hz : T.proj (y - x) = 0 := by rw [map_sub, he, sub_self]
      obtain ⟨a, ha⟩ := (hs _).mp hz
      exact ⟨a, by rw [ha, sub_add_cancel]⟩
    · rintro ⟨a, rfl⟩
      rw [map_add, (hs _).mpr ⟨a, rfl⟩, zero_add]
  free a x h := hi (by rw [map_zero]; exact add_right_cancel (h.trans (zero_add x).symm))

def rightTag (P : PeriodQuotient Γ X U) (I : Type) :
    PeriodQuotient Γ (X × I) (U × I) where
  lift := Prod.map P.lift id
  proj := Prod.map P.proj id
  shift a := Prod.map (P.shift a) id
  zero_shift x := Prod.ext (P.zero_shift _) rfl
  add_shift a b x := Prod.ext (P.add_shift _ _ _) rfl
  proj_lift x := Prod.ext (P.proj_lift _) rfl
  orbit x y := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (P.orbit _ _).mp (congrArg Prod.fst h)
      exact ⟨a, Prod.ext ha (show x.2 = y.2 from congrArg (@Prod.snd U I) h)⟩
    · rintro ⟨a, rfl⟩
      exact Prod.ext (P.proj_shift _ _).symm rfl
  free a x h := P.free _ _ (congrArg Prod.fst h)

def leftTag (P : PeriodQuotient Γ X U) (I : Type) :
    PeriodQuotient Γ (I × X) (I × U) where
  lift := Prod.map id P.lift
  proj := Prod.map id P.proj
  shift a := Prod.map id (P.shift a)
  zero_shift x := Prod.ext rfl (P.zero_shift _)
  add_shift a b x := Prod.ext rfl (P.add_shift _ _ _)
  proj_lift x := Prod.ext rfl (P.proj_lift _)
  orbit x y := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (P.orbit _ _).mp (congrArg Prod.snd h)
      exact ⟨a, Prod.ext (show x.1 = y.1 from congrArg (@Prod.fst I U) h) ha⟩
    · rintro ⟨a, rfl⟩
      exact Prod.ext rfl (P.proj_shift _ _).symm
  free a x h := P.free _ _ (congrArg Prod.snd h)

def sum (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V) :
    PeriodQuotient Γ (X ⊕ Y) (U ⊕ V) where
  lift := Sum.map P.lift Q.lift
  proj := Sum.map P.proj Q.proj
  shift a := Sum.map (P.shift a) (Q.shift a)
  zero_shift x := by cases x <;> simp [P.zero_shift, Q.zero_shift]
  add_shift a b x := by cases x <;> simp [P.add_shift, Q.add_shift]
  proj_lift x := by
    cases x with
    | inl u => exact congrArg Sum.inl (P.proj_lift u)
    | inr v => exact congrArg Sum.inr (Q.proj_lift v)
  orbit x y := by cases x <;> cases y <;> simp [P.orbit, Q.orbit]
  free a x h := by
    cases x with
    | inl x => exact P.free a x (Sum.inl.inj h)
    | inr x => exact Q.free a x (Sum.inr.inj h)

noncomputable def fold (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    (A : X → Y → ℝ) : U → V → ℝ :=
  foldKernel P.lift Q.proj A

def Invariant (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    (A : X → Y → ℝ) : Prop :=
  ∀ a x y, A (P.shift a x) (Q.shift a y) = A x y

theorem Invariant.transpose {P : PeriodQuotient Γ X U} {Q : PeriodQuotient Γ Y V}
    {A : X → Y → ℝ} (h : P.Invariant Q A) : Q.Invariant P (kerT A) :=
  fun a y x => h a x y

theorem Invariant.mul {P : PeriodQuotient Γ X U} {Q : PeriodQuotient Γ Y V}
    {R : PeriodQuotient Γ Z W} {A : X → Y → ℝ} {B : Y → Z → ℝ}
    (hA : P.Invariant Q A) (hB : Q.Invariant R B) : P.Invariant R (kerMul A B) := by
  intro a x z
  unfold kerMul
  rw [← (Q.shiftEquiv a).tsum_eq]
  exact tsum_congr fun y => congrArg₂ (· * ·) (hA a x y) (hB a y z)

theorem fold_mul (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    (R : PeriodQuotient Γ Z W) {A : X → Y → ℝ} {B : Y → Z → ℝ}
    (hA : AbsBound A) (hB : AbsBound B) (hi : Q.Invariant R B) :
    P.fold R (kerMul A B) = kerMul (P.fold Q A) (Q.fold R B) :=
  @FoldProduct.proof Γ X Y Z U V W _ P.action Q.action R.action P.lift Q.lift Q.proj R.proj
    A B Q.proj_lift Q.orbit R.orbit hi (hA.rowProduct hB) hA.row hB.row

theorem fold_bound (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    {A : X → Y → ℝ} {d : X → Y → ℝ} {d' : U → V → ℝ} {a r c : ℝ}
    (ha : 0 ≤ a) (hi : P.Invariant Q A) (hd : ∀ x y, d' (P.proj x) (Q.proj y) ≤ d x y)
    (hb : KernelLe d a A r c) : KernelLe d' a (P.fold Q A) r c :=
  @FoldBound.proof Γ X Y U V _ P.action Q.action P.lift P.proj Q.proj A d d' a r c
    ha P.proj_lift P.orbit Q.orbit (fun y => ⟨Q.lift y, Q.proj_lift y⟩) P.free hi hd hb

theorem fold_transpose (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    {A : X → Y → ℝ} (hi : P.Invariant Q A) : Q.fold P (kerT A) = kerT (P.fold Q A) := by
  funext y x
  change (∑' z : {z // P.proj z = x}, A z.val (Q.lift y)) =
    ∑' z : {z // Q.proj z = y}, A (P.lift x) z.val
  rw [← (P.fibre x).tsum_eq, ← (Q.fibre y).tsum_eq]
  let e : Γ ≃ Γ := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  rw [← e.tsum_eq (fun a => A (P.lift x) (Q.fibre y a))]
  apply tsum_congr
  intro a
  change A (P.shift a (P.lift x)) (Q.lift y) = A (P.lift x) (Q.shift (-a) (Q.lift y))
  rw [← hi a (P.lift x) (Q.shift (-a) (Q.lift y)), ← Q.add_shift,
    add_neg_cancel, Q.zero_shift]

theorem fold_add (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    {A B : X → Y → ℝ} (hA : AbsBound A) (hB : AbsBound B) :
    P.fold Q (fun x y => A x y + B x y) = fun x y => P.fold Q A x y + P.fold Q B x y := by
  funext x y
  exact ((hA.row (P.lift x)).of_norm.subtype _).tsum_add ((hB.row (P.lift x)).of_norm.subtype _)

theorem fold_sub (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V)
    {A B : X → Y → ℝ} (hA : AbsBound A) (hB : AbsBound B) :
    P.fold Q (fun x y => A x y - B x y) = fun x y => P.fold Q A x y - P.fold Q B x y := by
  funext x y
  exact ((hA.row (P.lift x)).of_norm.subtype _).tsum_sub ((hB.row (P.lift x)).of_norm.subtype _)

theorem fold_zero (P : PeriodQuotient Γ X U) (Q : PeriodQuotient Γ Y V) :
    P.fold Q 0 = 0 := by
  funext x y
  exact tsum_zero

theorem sum_point {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : A → B) (x : A) (y : B) (t : ℝ) :
    (∑' z : {z // p z = y}, if z.val = x then t else 0) = if y = p x then t else 0 := by
  by_cases h : y = p x
  · subst y
    rw [tsum_eq_single ⟨x, rfl⟩]
    · simp
    · intro z hz
      exact ite_eq_right (fun he => hz (Subtype.ext he))
  · rw [ite_eq_right h]
    exact (tsum_congr (fun z => ite_eq_right
      (fun he => h (z.property.symm.trans (congrArg p he))))).trans tsum_zero

theorem fold_one (P : PeriodQuotient Γ X U) : P.fold P kerOne = kerOne := by
  classical
  funext x y
  have h := sum_point P.proj (P.lift x) y 1
  rw [P.proj_lift x] at h
  simpa only [fold, foldKernel, kerOne, eq_comm] using h

end PeriodQuotient

end SigmaModel.ObsTorus
