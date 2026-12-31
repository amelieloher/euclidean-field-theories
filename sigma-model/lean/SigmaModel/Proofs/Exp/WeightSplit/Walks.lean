module

public import SigmaModel.Proofs.Exp.WeightSplit.LocalData
public import SigmaModel.Proofs.Exp.WeightSplit.Factors

/-!
# Matrix and residual factors for WeightSplit (L1458–L1463, L1501–L1505)

The restricted matrices and their scalar walks depend only on the
free membership and the mean and covariance data at the retained indices.
-/

public section

namespace SigmaModel.ExpWeightSplit

open Classical Bg.Polymer ExpMarginals MeasureTheory

open scoped Matrix

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G'] (X : StepOn 𝕜 n G G')

private noncomputable def restricted (E : Finset G) (f : G → G → ℝ) :
    G → G → ℝ := fun x y => if x ∈ E ∧ y ∈ E then f x y else 0

private noncomputable def restrictedMean (E : Finset G) (f : G → Amb n) :
    G → Amb n := fun x => if x ∈ E then f x else 0

omit [AddCommGroup G] in
private theorem restricted_eq {E : Finset G} {f g : G → G → ℝ}
    (h : ∀ x ∈ E, ∀ y ∈ E, f x y = g x y) : restricted E f = restricted E g := by
  funext x y
  unfold restricted
  split
  · rename_i hp
    exact h x hp.1 y hp.2
  · rfl

omit [AddCommGroup G] in
private theorem restrictedMean_eq {E : Finset G} {f g : G → Amb n}
    (h : ∀ x ∈ E, f x = g x) : restrictedMean E f = restrictedMean E g := by
  funext x
  unfold restrictedMean
  split
  · exact h _ (by assumption)
  · rfl

omit [AddCommGroup G] in
private theorem walkDiag_eq (E : Finset G) {a b c d : G → G → ℝ}
    (ha : ∀ x ∈ E, ∀ y ∈ E, a x y = c x y)
    (hb : ∀ x ∈ E, ∀ y ∈ E, b x y = d x y) (j : ℕ) (x : G) :
    walkDiag E a b j x = walkDiag E c d j x := by
  have hA : (Matrix.of fun x y : E => a x y) = Matrix.of fun x y : E => c x y := by
    ext x y
    exact ha x x.property y y.property
  have hB : (Matrix.of fun x y : E => b x y) = Matrix.of fun x y : E => d x y := by
    ext x y
    exact hb x x.property y y.property
  unfold walkDiag
  rw [hA, hB]

private noncomputable def ordinary (E : Finset G) (cov : G → G → ℝ)
    (μ : G → Amb n) (V : Config G' n) (q : Config G n) (j : ℕ) (x : E) : ℝ :=
  let A : Matrix E E ℝ := fun x y => X.prec x y
  let T := fun x : E => X.parent V x
  let C : Matrix E E ℝ := fun x y => cov x y
  let N := chordMat A T
  let t := fun z : G → Amb n => tangentTerm X.b A C N T (fun y => z y) j x
  traceTerm C N j x + (t (X.coord V q) - t μ)

private theorem ordinary_restrict (s : StepState n G G') (R : Finset G') (j : ℕ)
    (x : X.freeIn s R) :
    X.matAt s R j x = ordinary X (X.freeIn s R)
      (restricted (X.freeIn s R) (X.covK s.B s.m))
      (restrictedMean (X.freeIn s R) (X.mu s)) s.V s.q j x := by
  have hc : (fun x y : X.freeIn s R => restricted (X.freeIn s R) (X.covK s.B s.m) x y) =
      X.walkC s R := by
    funext x y
    simp [restricted, StepOn.walkC]
  have hμ : (fun y : X.freeIn s R => restrictedMean (X.freeIn s R) (X.mu s) y) =
      fun y : X.freeIn s R => X.mu s y := by
    funext y
    simp [restrictedMean]
  unfold StepOn.matAt ordinary
  dsimp only
  rw [hc, hμ]
  rfl

private noncomputable def residual (E : Finset G) (cov defect : ℝ → G → G → ℝ)
    (μ : G → Amb n) (V : Config G' n) (q : Config G n) (x : E) : ℝ :=
  let A : Matrix E E ℝ := fun x y => X.prec x y
  let H := (1 + Matrix.of fun x y : E => defect 0 x y)⁻¹ * A
  let T := fun x : E => X.parent V x
  let C : Matrix E E ℝ := fun x y => cov 0 x y
  let N := chordMat H T
  let N' := chordMat A T
  let t := fun z : G → Amb n =>
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (z x) (z y) +
      ∑' j, (tangentTerm X.b H C N T (fun y => z y) j x -
        tangentTerm X.b A C N' T (fun y => z y) j x)
  ((n : ℝ) - 1) / 2 *
      ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag E kerOne (defect 0) (j + 1) x) +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          walkDiag E (cov v) (fun x y => -defect v x y) (j + 1) x) +
    ∑' j, (traceTerm C N j x - traceTerm C N' j x) +
    (t (X.coord V q) - t μ)

private theorem residual_restrict (s : StepState n G G') (R : Finset G') (x : X.freeIn s R) :
    X.resAt s R x = residual X (X.freeIn s R)
      (fun v => restricted (X.freeIn s R)
        (windowCov X.prec X.T.dist (X.free s.B s.m) X.range v))
      (fun v => restricted (X.freeIn s R)
        (windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v))
      (restrictedMean (X.freeIn s R) (X.mu s)) s.V s.q x := by
  let E := X.freeIn s R
  let cov := fun v => windowCov X.prec X.T.dist (X.free s.B s.m) X.range v
  let defect := fun v => windowDefect X.prec X.T.dist (X.free s.B s.m) X.range v
  have hc : (fun x y : E => restricted E (cov 0) x y) = X.walkC s R := by
    funext x y
    simp [restricted, cov, E, StepOn.walkC, StepOn.covK]
  have hd : (Matrix.of fun x y : E => restricted E (defect 0) x y) =
      Matrix.of fun x y : E => defect 0 x y := by
    ext x y
    simp [restricted]
  have hdiag₁ (j : ℕ) :
      walkDiag E kerOne (restricted E (defect 0)) j x = walkDiag E kerOne (defect 0) j x :=
    walkDiag_eq E (fun _ _ _ _ => rfl)
      (fun a ha b hb => by simp [restricted, ha, hb]) j x
  have hdiag₂ (j : ℕ) (v : ℝ) :
      walkDiag E (restricted E (cov v)) (fun x y => -restricted E (defect v) x y) j x =
        walkDiag E (cov v) (fun x y => -defect v x y) j x :=
    walkDiag_eq E (fun a ha b hb => by simp [restricted, ha, hb])
      (fun a ha b hb => by simp [restricted, ha, hb]) j x
  change _ = residual X E (fun v => restricted E (cov v))
    (fun v => restricted E (defect v)) (restrictedMean E (X.mu s)) s.V s.q x
  unfold residual
  dsimp only
  rw [hc, hd]
  have hμ (y : E) : restrictedMean E (X.mu s) y = X.mu s y := by simp [restrictedMean]
  simp only [hdiag₁, hdiag₂, hμ]
  unfold StepOn.resAt StepOn.walkH
  rfl

omit [AddCommGroup G] in
private theorem dependent_sum_eq {E F : Finset G} (hEF : E = F) (f : E → ℝ)
    (g : F → ℝ) (hfg : ∀ (x : E) (y : F), x.val = y.val → f x = g y) :
    ∑ x, f x = ∑ y, g y := by
  subst F
  exact Finset.sum_congr rfl fun x _ => hfg x x rfl

variable {X} {C D : Finset (StepLabel G G')} {U : Finset G'}
  (h : LocalData X C D U) (V : Config G' n) (q : Config G n)

local notation "B" => supportUnion X.supp C ∪ supportUnion X.supp D
local notation "s" => StepState.mk B (StepOn.patternOf (C ∪ D)) V q
local notation "t" => StepState.mk B (StepOn.patternOf C) V q

include h

private theorem freeIn_eq {R : Finset G'} (hR : R ⊆ U) :
    X.freeIn s R = X.freeIn t R := by
  ext x
  simp only [StepOn.freeIn, Finset.mem_inter]
  exact and_congr_left fun hx => h.free_eq (sites_mono X hR hx)

private theorem matAt_eq {R : Finset G'} (hR : R ⊆ U) (j : ℕ)
    (x : X.freeIn s R) (y : X.freeIn t R) (hxy : x.val = y.val) :
    X.matAt s R j x = X.matAt t R j y := by
  have hE := freeIn_eq h V q hR
  have hsite (z : G) (hz : z ∈ X.freeIn s R) : z ∈ X.sites U :=
    sites_mono X hR (Finset.mem_inter.mp hz).2
  have hC : restricted (X.freeIn s R) (X.covK (s).B (s).m) =
      restricted (X.freeIn t R) (X.covK (t).B (t).m) := by
    rw [← hE]
    exact restricted_eq fun a ha b hb => h.covariance_eq (hsite a ha) (hsite b hb) 0
  have hμ : restrictedMean (X.freeIn s R) (X.mu s) =
      restrictedMean (X.freeIn t R) (X.mu t) := by
    rw [← hE]
    exact restrictedMean_eq fun a ha => h.mean_eq (hsite a ha) V q
  rw [ordinary_restrict, ordinary_restrict, hC, hμ]
  let F (E : Finset G) := if hx : x.val ∈ E then ordinary X E
    (restricted (X.freeIn t R) (X.covK (t).B (t).m))
    (restrictedMean (X.freeIn t R) (X.mu t)) V q j ⟨x.val,hx⟩ else 0
  have hf := congrArg F hE
  have hy : x.val ∈ X.freeIn t R := hE ▸ x.property
  simp only [F, dite_eq_left x.property, dite_eq_left hy] at hf
  rwa [show (⟨x.val,hy⟩ : X.freeIn t R) = y from Subtype.ext hxy] at hf

theorem mat_union_eq {P : Finset G'} (hP : P ⊆ U) (j : Fin 3) (o : G') :
    X.matExp s j o P = X.matExp t j o P := by
  unfold StepOn.matExp StepOn.walkSum
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  have hRU := (Finset.mem_powerset.mp hR).trans hP
  apply dependent_sum_eq (freeIn_eq h V q hRU)
  intro x y hxy
  rw [show X.T.blockOf X.g X.T' x = X.T.blockOf X.g X.T' y from congrArg _ hxy]
  split_ifs
  · exact tsum_congr fun k => matAt_eq h V q hRU _ x y hxy
  · exact matAt_eq h V q hRU _ x y hxy
  · rfl

private theorem resAt_eq {R : Finset G'} (hR : R ⊆ U)
    (x : X.freeIn s R) (y : X.freeIn t R) (hxy : x.val = y.val) :
    X.resAt s R x = X.resAt t R y := by
  have hE := freeIn_eq h V q hR
  have hsite (z : G) (hz : z ∈ X.freeIn s R) : z ∈ X.sites U :=
    sites_mono X hR (Finset.mem_inter.mp hz).2
  let cov (a : StepState n G G') (v : ℝ) :=
    windowCov X.prec X.T.dist (X.free a.B a.m) X.range v
  let defect (a : StepState n G G') (v : ℝ) :=
    windowDefect X.prec X.T.dist (X.free a.B a.m) X.range v
  have hC : (fun v => restricted (X.freeIn s R) (cov s v)) =
      fun v => restricted (X.freeIn t R) (cov t v) := by
    rw [← hE]
    funext v
    exact restricted_eq fun a ha b hb => h.covariance_eq (hsite a ha) (hsite b hb) v
  have hD : (fun v => restricted (X.freeIn s R) (defect s v)) =
      fun v => restricted (X.freeIn t R) (defect t v) := by
    rw [← hE]
    funext v
    exact restricted_eq fun a ha b hb => h.defect_eq (hsite a ha) (hsite b hb) v
  have hμ : restrictedMean (X.freeIn s R) (X.mu s) =
      restrictedMean (X.freeIn t R) (X.mu t) := by
    rw [← hE]
    exact restrictedMean_eq fun a ha => h.mean_eq (hsite a ha) V q
  rw [residual_restrict, residual_restrict]
  change residual X (X.freeIn s R) (fun v => restricted (X.freeIn s R) (cov s v))
    (fun v => restricted (X.freeIn s R) (defect s v))
    (restrictedMean (X.freeIn s R) (X.mu s)) V q x = _
  rw [hC, hD, hμ]
  let F (E : Finset G) := if hx : x.val ∈ E then residual X E
    (fun v => restricted (X.freeIn t R) (cov t v))
    (fun v => restricted (X.freeIn t R) (defect t v))
    (restrictedMean (X.freeIn t R) (X.mu t)) V q ⟨x.val,hx⟩ else 0
  have hf := congrArg F hE
  have hy : x.val ∈ X.freeIn t R := hE ▸ x.property
  simp only [F, dite_eq_left x.property, dite_eq_left hy] at hf
  rwa [show (⟨x.val,hy⟩ : X.freeIn t R) = y from Subtype.ext hxy] at hf

theorem res_union_eq {P : Finset G'} (hP : P ⊆ U) (o : G') :
    X.resExp s o P = X.resExp t o P := by
  unfold StepOn.resExp StepOn.walkSum
  apply Finset.sum_congr rfl
  intro R hR
  congr 1
  have hRU := (Finset.mem_powerset.mp hR).trans hP
  apply dependent_sum_eq (freeIn_eq h V q hRU)
  intro x y hxy
  rw [show X.T.blockOf X.g X.T' x = X.T.blockOf X.g X.T' y from congrArg _ hxy]
  split
  · exact resAt_eq h V q hRU x y hxy
  · rfl

end SigmaModel.ExpWeightSplit
