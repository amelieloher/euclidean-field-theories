module

public import SigmaModel.Statements.Cost.Copied
public import SigmaModel.Proofs.Cost.Tuples.Geometry
public import SigmaModel.Proofs.Obs.TorusStep.Distance

/-! Support for the primitive in CostCopiedBound, L4936–L4939. -/

public section

open scoped Matrix
namespace SigmaModel.CostCopied

private theorem product_path {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (q : X.LocHistory J n) (l m : ℕ)
    (a : LiftLabel (X.Grp l) n) (b : LiftLabel (X.Grp (l + m)) n)
    (hab : X.liftHistoryProduct R.lift l m q a b ≠ 0) :
    ∃ x : ∀ i, X.Grp i, X.PinPath R q l (l + m) x ∧ x l = a.1 ∧ x (l + m) = b.1 := by
  classical
  induction m with
  | zero =>
    have he : a = b := by
      by_contra h
      apply hab
      simp [TorusChain.liftHistoryProduct, TorusChain.liftProduct, h]
    subst b
    let x (i : ℕ) : X.Grp i := if h : l = i then cast (congrArg X.Grp h) a.1
      else (X.per i).proj 0
    refine ⟨x, ?_, by simp [x], by simp [x]⟩
    simp [TorusChain.PinPath]
  | succ m ih =>
    simp only [TorusChain.liftHistoryProduct, TorusChain.liftProduct, Matrix.mul_apply] at hab
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    obtain ⟨x, hx, hxl, hxm⟩ := ih c (left_ne_zero_of_mul hc)
    let y (i : ℕ) : X.Grp i := if h : l + (m + 1) = i then
      cast (congrArg X.Grp h) b.1 else x i
    refine ⟨y, ?_, ?_, by simp [y]⟩
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      by_cases he : i = l + m
      · subst i
        left
        refine ⟨c.2, b.2, ?_⟩
        simpa [y, hxm, Nat.add_assoc, show l + (m + 1) ≠ l + m by omega] using
          (right_ne_zero_of_mul hc)
      · have hi0 : l + (m + 1) ≠ i := by omega
        have hi1 : l + (m + 1) ≠ i + 1 := by omega
        simpa [y, hi0, hi1] using hx i (Finset.mem_Ico.mpr ⟨hi'.1, by omega⟩)
    · simp [y, hxl]

/-- Nonzero entries of the absolute-level lift have a path of microscopic descendants. -/
theorem pinProduct_path {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (q : X.LocHistory J n) (i : ℕ)
    (a : LiftLabel (X.Grp 0) n) (b : LiftLabel (X.Grp i) n)
    (hab : X.pinProduct R.lift 0 i q a b ≠ 0) :
    ∃ x : ∀ j, X.Grp j, X.PinPath R q 0 i x ∧ x 0 = a.1 ∧ x i = b.1 := by
  classical
  by_cases hi : i = 0
  · subst i
    have he : a = b := by
      by_contra h
      apply hab
      simp [TorusChain.pinProduct, h]
    subst b
    let x (j : ℕ) : X.Grp j := if h : 0 = j then cast (congrArg X.Grp h) a.1
      else (X.per j).proj 0
    exact ⟨x, by simp [TorusChain.PinPath], by simp [x], by simp [x]⟩
  · let b' : LiftLabel (X.Grp (0 + i)) n :=
      cast (congrArg (fun j => LiftLabel (X.Grp j) n) (Nat.zero_add i).symm) b
    have hh : X.liftHistoryProduct R.lift 0 i q a b' ≠ 0 := by
      simpa [TorusChain.pinProduct, hi, Ne.symm hi, b'] using hab
    obtain ⟨x, hx, h0, h1⟩ := product_path X R q 0 i a b' hh
    have hcast (j j' : ℕ) (h : j = j') (z : LiftLabel (X.Grp j) n) :
        (cast (congrArg (fun j => LiftLabel (X.Grp j) n) h) z).1 =
          cast (congrArg X.Grp h) z.1 := by subst j'; rfl
    refine ⟨x, by simpa using hx, h0, ?_⟩
    have he := congrArg (cast (congrArg X.Grp (Nat.zero_add i))) h1
    change cast (congrArg X.Grp (Nat.zero_add i)) (x (0 + i)) =
      cast (congrArg X.Grp (Nat.zero_add i)) b'.1 at he
    rw [show b'.1 = cast (congrArg X.Grp (Nat.zero_add i).symm) b.1 from
      hcast i (0 + i) (Nat.zero_add i).symm b] at he
    have hxcast (j j' : ℕ) (h : j = j') :
        cast (congrArg X.Grp h) (x j) = x j' := by subst j'; rfl
    rw [hxcast (0 + i) i (Nat.zero_add i)] at he
    simpa using he

private theorem lifted_one_support {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (q : X.LocHistory J n) (i : ℕ)
    (A : LiftLabel (X.Grp i) n → ℝ) (Q : Set (X.Grp 0))
    (h : ∀ a b, X.pinProduct R.lift 0 i q a b ≠ 0 → A b ≠ 0 → a.1 ∈ Q) :
    PinOneSupport Q (X.pinProduct R.lift 0 i q *ᵥ A) := by
  classical
  intro a ha
  by_contra hne
  rw [Matrix.mulVec, dotProduct] at hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ha (h a b (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb))

private theorem lifted_two_support {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (q : X.LocHistory J n) (i : ℕ)
    (C : Matrix (LiftLabel (X.Grp i) n) (LiftLabel (X.Grp i) n) ℝ)
    (Q : Set (X.Grp 0)) (halt : PinAlternating C)
    (h : ∀ a b c, X.pinProduct R.lift 0 i q a b ≠ 0 → C b c ≠ 0 → a.1 ∈ Q) :
    PinTwoSupport Q (liftTensor (X.pinProduct R.lift 0 i q) C) := by
  classical
  intro a a' ha
  by_contra hne
  simp only [liftTensor, Matrix.mul_apply, Matrix.transpose_apply] at hne
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hc)
  have hbc := right_ne_zero_of_mul hb
  have hcb : C c b ≠ 0 := by rw [halt c b]; exact neg_ne_zero.mpr hbc
  exact ha.elim (fun ha => ha (h a b c (left_ne_zero_of_mul hb) hbc))
    (fun ha' => ha' (h a' c b (right_ne_zero_of_mul hc) hcb))

/-- The microscopic support condition for conditional adjunction follows from the
primitive path bound once its collar is inside the test square. -/
theorem pinFits_of_range {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (B : ℕ → ℝ) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (S : Set (X.Grp k)) (C : ℝ) (Q : Set (X.Grp 0))
    (hA : PinStart X k S A) (hRange : PinRangeAt R X B k A S C)
    (hAlt : ∀ i : Fin J, i.val < k.val → ∀ q, PinAlternating (R.tensor X k A i q))
    (hQ : X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30) ⊆ Q) :
    PinFits R X k A Q := by
  intro q
  have hpath (i : ℕ) (hi : i ≤ k.val) (a : LiftLabel (X.Grp 0) n)
      (b : LiftLabel (X.Grp i) n)
      (hab : X.pinProduct R.lift 0 i q a b ≠ 0)
      (hend : if h : i = k.val then cast (congrArg X.Grp h) b.1 ∈ S else
        if hj : i < J then
          (∃ p, R.error X k A ⟨i, hj⟩ q (b.1, p) ≠ 0) ∨
          (∃ p p' t, R.tensor X k A ⟨i, hj⟩ q (b.1, p) (t, p') ≠ 0)
        else False) : a.1 ∈ Q := by
    obtain ⟨x, hx, hx0, hxi⟩ := pinProduct_path X R q i a b hab
    have h₀ := (hRange q).2 0 i (Nat.zero_le _) hi x hx (by rwa [hxi])
      0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
    apply hQ
    apply h₀
    rw [hx0]
    change cast (congrArg X.Grp (Nat.zero_add 0)) (X.liftAncestor R.grid 0 0 a.1) ∈
      ({a.1} : Set (X.Grp 0))
    simp [TorusChain.liftAncestor, ancestor, (X.per 0).proj_lift]
  refine ⟨lifted_one_support X R q k (A q) Q ?_, ?_⟩
  · intro a b hab hb
    apply hpath k le_rfl a b hab
    simp only [dite_true, cast_eq]
    by_contra h
    exact hb (hA.2.2.2 q b h)
  · intro i hi
    refine ⟨lifted_one_support X R q i (R.error X k A i q) Q ?_,
      lifted_two_support X R q i (R.tensor X k A i q) Q (hAlt i hi q) ?_⟩
    · intro a b hab hb
      apply hpath i hi.le a b hab
      simp only [dite_eq_right hi.ne, dite_eq_left i.isLt]
      exact Or.inl ⟨b.2, hb⟩
    · intro a b c hab hb
      apply hpath i hi.le a b hab
      simp only [dite_eq_right hi.ne, dite_eq_left i.isLt]
      exact Or.inr ⟨b.2, c.2, c.1, hb⟩

/-- A microscopic square eroded by w admits every periodic displacement of length
at most w into the square eroded by v, when v ≤ w. -/
theorem square_collar {R : ℕ} [NeZero R] {a x y : Site R R} {s v w : ℕ}
    (hy : y ∈ square (CostTuples.squareCorner a w w) (s - 2 * w))
    (hv : v ≤ w) (hd : (Periods.square R R).dist x y ≤ ((w - v : ℕ) : ℝ)) :
    x ∈ square (CostTuples.squareCorner a v v) (s - 2 * v) := by
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hy
  obtain ⟨z, hz, hlen⟩ := ObsTorus.exists_shortest (Periods.square R R) x
    (CostTuples.squareCorner (CostTuples.squareCorner a w w) i j)
  have hb (c : Fin 2) : |z c| ≤ ((w - v : ℕ) : ℤ) := by
    exact_mod_cast (ObsTorus.coord_abs_le z c).trans (hlen.le.trans hd)
  have h0 := abs_le.mp (hb 0)
  have h1 := abs_le.mp (hb 1)
  let I : ℤ := w + i - v - z 0
  let K : ℤ := w + j - v - z 1
  have hI : 0 ≤ I := by dsimp [I]; omega
  have hK : 0 ≤ K := by dsimp [K]; omega
  refine CostTuples.mem_square_coords.mpr ⟨I.toNat, by dsimp [I]; omega,
    K.toNat, by dsimp [K]; omega, ?_⟩
  -- The displacement from x to the given y is the lattice vector z.
  have he : x = CostTuples.squareCorner (CostTuples.squareCorner a w w) i j -
      (Periods.square R R).proj z := by
    rw [hz]
    abel
  rw [he]
  apply Prod.ext
  · change a.1 + (w : ZMod R) + (i : ZMod R) - (z 0 : ZMod R) =
      a.1 + (v : ZMod R) + (I.toNat : ZMod R)
    rw [show (I.toNat : ZMod R) = (I : ZMod R) by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod R))
        (Int.toNat_of_nonneg hI)]
    push_cast [I]
    ring
  · change a.2 + (w : ZMod R) + (j : ZMod R) - (z 1 : ZMod R) =
      a.2 + (v : ZMod R) + (K.toNat : ZMod R)
    rw [show (K.toNat : ZMod R) = (K : ZMod R) by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod R))
        (Int.toNat_of_nonneg hK)]
    push_cast [K]
    ring

/-- A square in the finite chart is the projection of an ordinary lattice square. -/
theorem square_project_subset {R : ℕ} [NeZero R] (a : Site R R) (s : ℕ) :
    ∃ o : Lattice, (square a s : Set (Site R R)) ⊆
      (Periods.square R R).proj '' {v | ∀ c : Fin 2, o c ≤ v c ∧ v c < o c + (s : ℤ)} := by
  let T := Periods.square R R
  let o := T.lift a
  refine ⟨o, ?_⟩
  intro x hx
  obtain ⟨i, hi, j, hj, rfl⟩ := CostTuples.mem_square_coords.mp hx
  let z : Lattice := ![(i : ℤ), (j : ℤ)]
  refine ⟨o + z, ?_, ?_⟩
  · intro c
    fin_cases c
    · simp [z]; omega
    · simp [z]; omega
  · rw [map_add, T.proj_lift]
    apply Prod.ext <;> simp [z, CostTuples.squareCorner, Periods.square]

/-- The range of an active primitive coefficient supplies the one-label collar. -/
theorem error_descendants {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (B : ℕ → ℝ) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (S : Set (X.Grp k)) (C : ℝ)
    (hRange : PinRangeAt R X B k A S C)
    (i : Fin J) (hi : i.val < k.val) (a : LiftLabel (X.Grp i) n) (q : X.LocHistory J n)
    (ha : R.error X k A i q a ≠ 0) :
    X.pinDescendants R.grid i {a.1} ⊆
      X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30) := by
  have h : a.1 ∈ X.pinInside R.grid i
      (X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30)) := by
    by_contra h
    exact ha ((hRange q).1 i hi |>.1 a h)
  exact h

/-- The range of an active primitive tensor supplies both label collars. -/
theorem tensor_descendants {n L J : ℕ} [NeZero L] (X : TorusChain)
    (R : PinRun n L) (B : ℕ → ℝ) (k : Fin (J + 1))
    (A : X.LocHistory J n → LiftLabel (X.Grp k) n → ℝ)
    (S : Set (X.Grp k)) (C : ℝ)
    (hRange : PinRangeAt R X B k A S C)
    (i : Fin J) (hi : i.val < k.val) (a c : LiftLabel (X.Grp i) n) (q : X.LocHistory J n)
    (ha : R.tensor X k A i q a c ≠ 0) :
    X.pinDescendants R.grid i {a.1, c.1} ⊆
      X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30) := by
  have h₁ : a.1 ∈ X.pinInside R.grid i
      (X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30)) := by
    by_contra h
    exact ha ((hRange q).1 i hi |>.2 a c (Or.inl h))
  have h₂ : c.1 ∈ X.pinInside R.grid i
      (X.pinNear R.grid k S (C * (L : ℝ) ^ k.val * (1 + Real.log (B k)) ^ 30)) := by
    by_contra h
    exact ha ((hRange q).1 i hi |>.2 a c (Or.inr h))
  intro x hx
  have he : X.pinDescendants R.grid i {a.1, c.1} =
      X.pinDescendants R.grid i {a.1} ∪ X.pinDescendants R.grid i {c.1} := by
    ext y
    change cast (congrArg X.Grp (Nat.zero_add i.val)) (X.liftAncestor R.grid 0 i.val y) ∈
      ({a.1, c.1} : Set (X.Grp i)) ↔
      _ ∈ ({a.1} : Set (X.Grp i)) ∨ _ ∈ ({c.1} : Set (X.Grp i))
    simp
  rw [he] at hx
  exact hx.elim (fun h => h₁ h) (fun h => h₂ h)

end SigmaModel.CostCopied
