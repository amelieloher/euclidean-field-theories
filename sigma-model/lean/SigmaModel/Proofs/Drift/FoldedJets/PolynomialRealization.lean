module

public import SigmaModel.Proofs.Drift.FoldedJets.FiniteRealization
public import SigmaModel.Proofs.Drift.FiniteSide.PolyCoefficients

/-!
# The old polynomial terms on finite quotients, L1917 and L2219–2236.
The labels of every monomial are collected before realizing the series.
-/

public section

namespace SigmaModel.DriftFoldedJets

open LowExpansionAux
open LowExpansionAux.FormalInput

noncomputable section

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y] {n : ℕ}
  (I : SigmaModel.FormalInput X Y) (φ : Leg X Y → Amb n)

def siteRelative (o x : X) (t : ℝ) : Amb n :=
  tang (pathFineSpin I φ o t) (pathFineSpin I φ x t)

def siteRelativeFormal (o x : X) : FormalVec X Y :=
  formalTang (I.fineSpin o) (I.fineSpin x)

variable (hM : LowExpansionAux.FormalInput.FieldMass I)
  (he : inner ℝ (φ Leg.pole) (φ Leg.pole) = 1)
  (ht : ∀ y, inner ℝ (φ Leg.pole) (φ (Leg.out y)) = 0)

include hM he ht in
theorem relative_site_taylor (o x : X) :
    VectorRealization φ 7 (siteRelative I φ o x) (siteRelativeFormal I o x) :=
  (fineSpin_taylor I φ (finite_stencils I) hM he ht o).tang
    (fineSpin_taylor I φ (finite_stencils I) hM he ht x) he ht

def siteGram (o x y : X) (t : ℝ) : ℝ :=
  inner ℝ (siteRelative I φ o x t) (siteRelative I φ o y t)

def siteGramFormal (o x y : X) : Formal X Y :=
  formalDot (siteRelativeFormal I o x) (siteRelativeFormal I o y)

include hM he ht in
theorem gram_site_taylor (o x y : X) :
    TaylorRealization φ 7 (siteGram I φ o x y) (siteGramFormal I o x y) :=
  (relative_site_taylor I φ hM he ht o x).dot
    (relative_site_taylor I φ hM he ht o y) he ht

def squarePath (o : X) (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) • ∑ i : Fin 2,
    (siteGram I φ o (o + I.fine.proj (toLattice (step 0 0 i)))
      (o + I.fine.proj (toLattice (step 0 0 i))) t +
     siteGram I φ o (o + I.fine.proj (toLattice (-step 0 0 i)))
      (o + I.fine.proj (toLattice (-step 0 0 i))) t)

include hM he ht in
theorem square_path_taylor (o : X) :
    TaylorRealization φ 7 (squarePath I φ o) (I.square o) := by
  have h (i : Fin 2) :=
    (gram_site_taylor I φ hM he ht o (o + I.fine.proj (toLattice (step 0 0 i)))
      (o + I.fine.proj (toLattice (step 0 0 i)))).add
    (gram_site_taylor I φ hM he ht o (o + I.fine.proj (toLattice (-step 0 0 i)))
      (o + I.fine.proj (toLattice (-step 0 0 i))))
  have hs := (TaylorRealization.sum Finset.univ _ _ fun i _ => h i).smul (1 / 4)
  convert hs using 1
  · funext t
    simp [squarePath, Finset.sum_apply]
  · rfl

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem realization_prod {Z : Type} {φ : Leg X Y → Amb n}
    (s : Finset Z) (f : Z → ℝ → ℝ) (F : Z → Formal X Y)
    (h : ∀ i ∈ s, TaylorRealization φ 7 (f i) (F i)) :
    TaylorRealization φ 7 (∏ i ∈ s, f i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TaylorRealization.one (φ := φ) (r := 7))
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using
      (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The product with a given tuple of projected sites. -/
def monomialPath (o : X) {m : ℕ} (l : Fin m → X × X) (t : ℝ) : ℝ :=
  ∏ i, siteGram I φ o (l i).1 (l i).2 t

def monomialFormal (o : X) {m : ℕ} (l : Fin m → X × X) : Formal X Y :=
  ∏ i, siteGramFormal I o (l i).1 (l i).2

include hM he ht in
theorem monomial_taylor (o : X) {m : ℕ} (l : Fin m → X × X) :
    TaylorRealization φ 7 (monomialPath I φ o l) (monomialFormal I o l) := by
  have h := realization_prod Finset.univ _ _
    (fun i _ => gram_site_taylor I φ hM he ht o (l i).1 (l i).2)
  convert h using 1
  · funext t
    simp [monomialPath, Finset.prod_apply]
  · rfl

private def templateCoeff {A J : Type} [DecidableEq A] [DecidableEq J]
    (s : Finset A) (l : A → J) (a c : ℝ) : Option (A × J) → ℝ
  | none => -(a * c)
  | some (g,j) => if g ∈ s ∧ j = l g then a * (s.card : ℝ)⁻¹ else 0

omit [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y] in
private theorem template_sum {A J M : Type} [Fintype A] [Fintype J]
    [DecidableEq A] [DecidableEq J] [AddCommGroup M] [Module ℝ M]
    (s : Finset A) (l : A → J) (a c : ℝ) (v : Option (A × J) → M) :
    (∑ j, templateCoeff s l a c j • v j) =
      a • ((s.card : ℝ)⁻¹ • ∑ g ∈ s, v (some (g,l g)) - c • v none) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [templateCoeff, neg_smul, smul_sub, smul_smul, Finset.smul_sum]
  have he (g : A) :
      (∑ j : J, (if g ∈ s ∧ j = l g then a * (s.card : ℝ)⁻¹ else 0) • v (some (g,j))) =
        if g ∈ s then (a * (s.card : ℝ)⁻¹) • v (some (g,l g)) else 0 := by
    by_cases hg : g ∈ s
    · simp only [hg, true_and, ite_true]
      simp_rw [ite_smul, zero_smul]
      simp
    · simp [hg]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, sub_eq_add_neg]
  abel

private def projected (o : X) (g : Bool × Bool × Bool) {m : ℕ}
    (r : Fin m → Site 0 0 × Site 0 0) : Fin m → X × X :=
  fun i => (o + I.fine.proj (toLattice (sqMap g (r i).1)),
    o + I.fine.proj (toLattice (sqMap g (r i).2)))

/-- The finite quotient of the old polynomial read on the parent chart. -/
def polyPath (o : X) {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) (t : ℝ) : ℝ :=
  (I.sym.card : ℝ)⁻¹ • ∑ g ∈ I.sym, monomialPath I φ o (projected I o g r) t -
    DriftFiniteSide.affineSubtraction r • squarePath I φ o t

omit [Fintype X] [Fintype Y] in
private theorem formal_poly_eq (o : X) {m : ℕ} (r : Fin m → Site 0 0 × Site 0 0) :
    I.polyAt o r = (I.sym.card : ℝ)⁻¹ •
      ∑ g ∈ I.sym, monomialFormal I o (projected I o g r) -
      DriftFiniteSide.affineSubtraction r • I.square o := by
  unfold SigmaModel.FormalInput.polyAt DriftFiniteSide.affineSubtraction
  split_ifs
  · rfl
  · rw [zero_smul]
    rfl

include hM he ht in
theorem old_family_taylor (o : X) (p : ℕ × ℕ) (hp : p ∈ polyOrders)
    {σ : ℕ → ℕ → ℝ} {K : ℝ} (ha : CoefBound I.poly σ K) :
    TaylorRealization φ 7 (fun t => ∑' r, I.poly p.1 p.2 r • polyPath I φ o r t)
      (formalSum fun r => I.poly p.1 p.2 r • I.polyAt o r) := by
  classical
  let R := Fin p.2 → Site 0 0 × Site 0 0
  let J := Option ((Bool × Bool × Bool) × (Fin p.2 → X × X))
  let a (r : R) (j : J) :=
    templateCoeff I.sym (fun g => projected I o g r) (I.poly p.1 p.2 r)
      (DriftFiniteSide.affineSubtraction r) j
  let f : J → ℝ → ℝ := fun j => j.elim (squarePath I φ o) (fun b => monomialPath I φ o b.2)
  let F : J → Formal X Y := fun j => j.elim (I.square o) (fun b => monomialFormal I o b.2)
  have hsum := DriftFiniteSide.poly_coef_summable ha p hp
  have hs (j : J) : Summable (fun r => |a r j|) := by
    cases j with
    | none => simpa [a, templateCoeff, R] using hsum.2
    | some j =>
      refine ((hsum.1).mul_right |(I.sym.card : ℝ)⁻¹|).of_nonneg_of_le
        (fun _ => abs_nonneg _) fun r => ?_
      simp only [a, templateCoeff]
      split_ifs
      · simp [abs_mul]
      · simp only [abs_zero]
        positivity
  have htay (j : J) : TaylorRealization φ 7 (f j) (F j) := by
    cases j with
    | none => exact square_path_taylor I φ hM he ht o
    | some j => exact monomial_taylor I φ hM he ht o j.2
  have h := realization_linear_family a hs f F htay
  convert h using 1
  · funext t
    apply tsum_congr
    intro r
    exact (template_sum I.sym (fun g => projected I o g r) (I.poly p.1 p.2 r)
      (DriftFiniteSide.affineSubtraction r) (fun j => f j t)).symm
  · apply congrArg formalSum
    funext r
    rw [formal_poly_eq]
    exact (template_sum I.sym (fun g => projected I o g r) (I.poly p.1 p.2 r)
      (DriftFiniteSide.affineSubtraction r) F).symm

end

end SigmaModel.DriftFoldedJets
