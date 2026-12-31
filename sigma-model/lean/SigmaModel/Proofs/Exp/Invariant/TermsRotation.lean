module

public import SigmaModel.Proofs.Exp.Invariant.Rotation

/-!
# WeightInvariant: scalar exponents and optional factors (L1749–L1750)
-/

public section

open MeasureTheory
open scoped Matrix
namespace SigmaModel.ExpInvariant

variable {n : ℕ} (h : Amb n ≃ₗᵢ[ℝ] Amb n)
variable {G G' : Type} [AddCommGroup G] [AddCommGroup G']
variable {𝕜 : Type} [RCLike 𝕜] (X : StepOn 𝕜 n G G') (s : StepState n G G')

local notation "sr" => rotateState h s

theorem rowRest_rot (r : RowOf G ⊕ G') : X.rowRest sr r = X.rowRest s r := by
  have hc : X.coord (rotConfig h s.V) (rotConfig h s.q) =
      fun x => h (X.coord s.V s.q x) := funext (coord_rot h X s.V s.q)
  unfold StepOn.rowRest
  change (‖X.phys s.B (rotConfig h s.q) (rotConfig h s.V) r‖ ^ 2 -
    ‖X.affineAt sr (X.coord (rotConfig h s.V) (rotConfig h s.q)) r‖ ^ 2) / 2 = _
  rw [hc, affineAt_rot, phys_rot, h.norm_map, h.norm_map]

theorem rowStat_rot (r : RowOf G ⊕ G') : X.rowStat sr r = X.rowStat s r := by
  simp [StepOn.rowStat, resid_rot]

theorem rowFar_rot (r : RowOf G ⊕ G') : X.rowFar sr r = X.rowFar s r := by
  simp only [StepOn.rowFar, rowRest_rot, rowStat_rot]

theorem quad_rot :
    X.quad s.B (rotConfig h s.q) (rotConfig h s.V) =
    X.energyIn s.B false (rotConfig h s.q) (rotConfig h s.V)
      (fun Y => h (X.chosen (fun _ => none) s.q Y)) := by
  unfold StepOn.quad
  rw [show X.chosen (fun _ => none) (rotConfig h s.q) =
    (fun Y => h (X.chosen (fun _ => none) s.q Y)) from funext (chosen_rot h X _ s.q)]

theorem bondFar_rot (f : X.T'.bondsIn s.B) : X.bondFar sr f = X.bondFar s f := by
  change X.beyond s.m 5 _ ((X.quad s.B (rotConfig h s.q) (rotConfig h s.V)).U f +
    (X.quad s.B (rotConfig h s.q) (rotConfig h s.V)).Z f +
    ∑ i, (X.quad s.B (rotConfig h s.q) (rotConfig h s.V)).N (Sum.inl (i, f))) = _
  rw [quad_rot]
  simp only [energy_U_rot, energy_Z_rot, energy_N_rot]
  all_goals rfl

theorem plaquetteFar_rot (Y : X.T'.plaquettesIn s.B) :
    X.plaquetteFar sr Y = X.plaquetteFar s Y := by
  change X.beyond s.m 5 _ ((X.quad s.B (rotConfig h s.q) (rotConfig h s.V)).N (Sum.inr Y)) = _
  rw [quad_rot, energy_N_rot]
  all_goals rfl

theorem locExp_rot (o : G') : X.locExp sr o = X.locExp s o := by
  classical
  simp only [StepOn.locExp, rowFar_rot, bondFar_rot, plaquetteFar_rot, StepOn.parent,
    spin_rot, h.inner_map_map]

section MatrixTerms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem chordMat_rot (A : Matrix ι ι ℝ) (T : Config ι n) :
    chordMat A (rotConfig h T) = chordMat A T := by
  ext x y
  simp [chordMat, ← map_sub]

theorem tangentTerm_rot (b : ℝ) (A C N : Matrix ι ι ℝ) (T : Config ι n)
    (z : ι → Amb n) (j : ℕ) (x : ι) :
    tangentTerm b A C N (rotConfig h T) (fun y => h (z y)) j x =
      tangentTerm b A C N T z j x := by
  simp only [tangentTerm, spin_rot, tang_rot, ← map_smul, h.inner_map_map]

end MatrixTerms

theorem matAt_rot (R : Finset G') (j : ℕ) (x : X.freeIn s R) :
    X.matAt sr R j x = X.matAt s R j x := by
  classical
  let A := X.walkA s R
  let C := X.walkC s R
  let T := X.walkT s R
  let z (y : X.freeIn s R) := X.coord s.V s.q y
  let μ (y : X.freeIn s R) := X.mu s y
  let f (U : Config (X.freeIn s R) n) (v w : X.freeIn s R → Amb n) :=
    traceTerm C (chordMat A U) j x +
      (tangentTerm X.b A C (chordMat A U) U v j x -
       tangentTerm X.b A C (chordMat A U) U w j x)
  have he : X.matAt sr R j x =
      f (rotConfig h T) (fun y => h (z y)) (fun y => h (μ y)) := by
    unfold StepOn.matAt
    change f (rotConfig h T) (fun y => X.coord (rotConfig h s.V) (rotConfig h s.q) y)
      (fun y => X.mu sr y) = _
    simp only [coord_rot, mu_rot, z, μ]
  rw [he]
  change f (rotConfig h T) (fun y => h (z y)) (fun y => h (μ y)) = f T z μ
  simp only [f, chordMat_rot, tangentTerm_rot]

theorem resAt_rot (R : Finset G') (x : X.freeIn s R) :
    X.resAt sr R x = X.resAt s R x := by
  classical
  let A := X.walkA s R
  let H := X.walkH s R
  let C := X.walkC s R
  let T := X.walkT s R
  let z (y : X.freeIn s R) := X.coord s.V s.q y
  let μ (y : X.freeIn s R) := X.mu s y
  let E := X.free s.B s.m
  let U := fun v => windowDefect X.prec X.T.dist E X.range v
  let K := ((n : ℝ) - 1) / 2 *
      ((∑' j : ℕ, (-1 : ℝ) ^ j / (j + 1) * walkDiag (X.freeIn s R) kerOne (U 0)
        (j + 1) x) +
        ∑' j : ℕ, ∫ v in Set.Ioi (0 : ℝ),
          walkDiag (X.freeIn s R) (windowCov X.prec X.T.dist E X.range v)
            (fun x y => -U v x y) (j + 1) x)
  let t (Q : Config (X.freeIn s R) n) (v : X.freeIn s R → Amb n) :=
    X.b / 2 * ∑ y, (H - A) x y * inner ℝ (v x) (v y) +
      ∑' j, (tangentTerm X.b H C (chordMat H Q) Q v j x -
        tangentTerm X.b A C (chordMat A Q) Q v j x)
  let f (Q : Config (X.freeIn s R) n) (v w : X.freeIn s R → Amb n) :=
    K + (∑' j, (traceTerm C (chordMat H Q) j x - traceTerm C (chordMat A Q) j x)) +
      (t Q v - t Q w)
  have he : X.resAt sr R x =
      f (rotConfig h T) (fun y => h (z y)) (fun y => h (μ y)) := by
    change f (rotConfig h T) (fun y => X.coord (rotConfig h s.V) (rotConfig h s.q) y)
      (fun y => X.mu sr y) = _
    simp only [coord_rot, mu_rot, z, μ]
  rw [he]
  change f (rotConfig h T) (fun y => h (z y)) (fun y => h (μ y)) = f T z μ
  simp only [f, t, chordMat_rot, tangentTerm_rot, h.inner_map_map]

theorem matExp_rot (j : Fin 3) (o : G') (P : Finset G') :
    X.matExp sr j o P = X.matExp s j o P := by
  unfold StepOn.matExp
  change X.walkSum s (fun R x => if j = 2 then ∑' l, X.matAt sr R (l+2) x
    else X.matAt sr R j x) o P = _
  apply congrArg (fun f => X.walkSum s f o P)
  funext R x
  by_cases hj : j = 2
  · simp only [hj, ite_true]
    exact tsum_congr fun l => matAt_rot h X s R (l + 2) x
  · simp only [hj, ite_false]
    exact matAt_rot h X s R j x

theorem resExp_rot (o : G') (P : Finset G') : X.resExp sr o P = X.resExp s o P := by
  unfold StepOn.resExp
  change X.walkSum s (fun R x => X.resAt sr R x) o P = _
  exact congrArg (fun f => X.walkSum s f o P) (funext fun R =>
    funext (resAt_rot h X s R))

theorem tailInSummand_rot (P : Finset G') (e : EdgeOf G)
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailInSummand sr P e f = X.tailInSummand s P e f := by
  simp [StepOn.tailInSummand, diff_rot, h.inner_map_map]

theorem tailOutSummand_rot (P : Finset G') (e : EdgeOf G')
    (f : EdgeOf Lattice × EdgeOf Lattice) :
    X.tailOutSummand sr P e f = X.tailOutSummand s P e f := by
  simp [StepOn.tailOutSummand, diff_rot, h.inner_map_map]

theorem tailIn_rot (o : G') (P : Finset G') : X.tailIn sr o P = X.tailIn s o P := by
  simp only [StepOn.tailIn, tailInSummand_rot]
  simp only [mask_rot]

theorem tailOut_rot (o : G') (P : Finset G') : X.tailOut sr o P = X.tailOut s o P := by
  simp only [StepOn.tailOut, tailOutSummand_rot]
  simp only [mask_rot]

theorem graphMask_rot (E : Finset (EdgeOf G)) : X.graphMask sr E = X.graphMask s E := by
  classical
  have hs : X.T.Short X.u E (rotConfig h s.q) ↔ X.T.Short X.u E s.q := by
    unfold Periods.Short
    apply forall_congr'
    intro e
    rw [diff_rot, h.norm_map]
  unfold StepOn.graphMask
  by_cases hb : ∀ e ∈ E, ¬ X.Near s.m 14 (X.T.bondPlace e)
  · rw [ite_eq_left hb, ite_eq_left hb]
    simp only [diff_rot, LinearIsometryEquiv.norm_map]
  · simp only [hb, ite_false]
    exact if_congr hs rfl rfl

theorem polyTermOn_rot (sym : Finset (Bool × Bool × Bool)) {k : ℕ}
    (d : Fin k → Site 0 0 × Site 0 0) (o : Site 0 0) (q : Config (Site 0 0) n) :
    polyTermOn sym d o (rotConfig h q) = polyTermOn sym d o q := by
  simp [polyTermOn, tangAt, unitSquare, tang_rot, h.inner_map_map]

theorem polyExp_rot (j : ℕ) (o : G') (P : Finset G') :
    X.polyExp sr j o P = X.polyExp s j o P := by
  simp only [StepOn.polyExp, graphMask_rot]
  simp only [extend_rot, polyTermOn_rot]

theorem smoothExp_rot {r : ℕ} {δ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ) (o : G') (P : Finset G') :
    X.smoothExp sr o P = X.smoothExp s o P := by
  simp only [StepOn.smoothExp, graphMask_rot, hf.invariant]

theorem expo_rot {r : ℕ} {δ : ℝ}
    (hf : X.F.IsRegular X.T r X.M X.u 32 δ) (κ : TermKind) (o : G') (P : Finset G') :
    X.expo sr κ o P = X.expo s κ o P := by
  cases κ <;> simp [StepOn.expo, locExp_rot, matExp_rot, resExp_rot,
    tailIn_rot, tailOut_rot, polyExp_rot, smoothExp_rot h X s hf]

end SigmaModel.ExpInvariant






