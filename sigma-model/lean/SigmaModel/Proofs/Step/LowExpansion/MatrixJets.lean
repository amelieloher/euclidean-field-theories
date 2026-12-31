module

public import SigmaModel.Proofs.Step.LowExpansion.PrimitiveJets

/-! Row-majorant derivative estimates for the trace and tangent corrections (L2038). -/

@[expose] public section

namespace SigmaModel.LowExpansionAux

/-- Absolute value preserves the finite support of a kernel row. -/
theorem FiniteKernelRows.abs {A B : Type} {K : A → B → ℝ} (hK : FiniteKernelRows K) :
    FiniteKernelRows (fun i j => |K i j|) := by
  intro i
  exact (hK i).subset fun j hj => abs_ne_zero.mp hj

namespace FormalInput

open Classical LiftFlatScore

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)

/-- Positive convolution of the covariance and precision, used only as an
absolute row majorant of the radial error. -/
noncomputable def covPrecAbs (y z : X) : ℝ :=
  kerMul (fun i j => |I.ops.cov i j|) (fun i j => |I.prec i j|) y z

theorem covPrecAbs_nonneg (y z : X) : 0 ≤ covPrecAbs I y z :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

include D in
theorem covPrecAbs_rows (y : X) : ∑' z, covPrecAbs I y z ≤ R^2 := by
  simpa only [covPrecAbs, pow_two] using
    abs_convolution_rows I.ops.cov I.prec D.stencil.cov D.stencil.prec
      D.mass.cov D.mass.prec (show 0 ≤ R by linarith [D.composition.two]) y

include D in
private theorem radial_jet (i j : X) :
    LiftFlatScore.JetAt 16 (fun z => pathRadial I (φ z) i j (τ z)) x
      (|I.prec i j| * R^267) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hd := jet_pow_sub (ref_jet I φ τ x R D i) (ref_jet I φ τ x R D j)
    D.composition.two
  have h := (jet_pow_inner hd hd hR D.composition.binom).smul (-I.prec i j / 2)
  apply h.mono
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact div_le_self (abs_nonneg _) (by norm_num)

include D in
theorem covRadial_jet (i j : X) :
    LiftFlatScore.JetAt 16 (fun z => pathCovRadial I (φ z) i j (τ z)) x
      (covPrecAbs I i j * R^267) := by
  classical
  let S := (D.stencil.cov i).toFinset
  have hz (k : X) (hk : k ∉ S) : I.ops.cov i k = 0 := by
    by_contra hn
    exact hk ((Set.Finite.mem_toFinset (D.stencil.cov i)).mpr hn)
  have he : covPrecAbs I i j = ∑ k ∈ S, |I.ops.cov i k| * |I.prec k j| :=
    tsum_eq_sum fun k hk => by simp [hz k hk]
  rw [he]
  apply jet_weighted_sum S (fun k z => I.ops.cov i k • pathRadial I (φ z) k j (τ z))
    (fun k => |I.ops.cov i k| * |I.prec k j|) (R^267)
  · intro k hk
    funext z
    simp [hz k hk]
  · intro k hk
    simpa only [Real.norm_eq_abs, mul_assoc] using
      (radial_jet I φ τ x R D k j).smul (I.ops.cov i k)

include D in
private theorem covPrecAbs_entry (i j : X) : covPrecAbs I i j ≤ R^2 := by
  have hK : FiniteKernelRows (fun x y => |I.ops.cov x y|) := D.stencil.cov.abs
  have hP : FiniteKernelRows (fun x y => |I.prec x y|) := D.stencil.prec.abs
  have h := finite_row_entry (covPrecAbs I) (hK.mul hP) (R^2)
    (fun i => by simpa only [abs_of_nonneg (covPrecAbs_nonneg I _ _)] using
      covPrecAbs_rows I φ τ x R D i) i j
  simpa only [abs_of_nonneg (covPrecAbs_nonneg I i j)] using h

include D in
theorem covRadial_entry_jet (j i : X) : LiftFlatScore.JetAt 16
    (fun z => pathCovRadial I (φ z) j i (τ z)) x (R ^ 269) := by
  apply (covRadial_jet I φ τ x R D j i).mono
  calc
    _ ≤ R^2 * R^267 := mul_le_mul_of_nonneg_right
      (covPrecAbs_entry I φ τ x R D j i)
      (pow_nonneg (by linarith [D.composition.two]) _)
    _ = _ := by rw [← pow_add]

include D in
theorem trace_square_jet (i : X) :
    LiftFlatScore.JetAt 16 (fun z => ∑' j, pathCovRadial I (φ z) i j (τ z) *
      pathCovRadial I (φ z) j i (τ z)) x (R ^ 539) := by
  classical
  have hR : 1 ≤ R := by linarith [D.composition.two]
  -- The support proof depends on the kernel rows and gives the same set for every leg field.
  let U := (D.stencil.cov i).toFinset.biUnion fun j => (D.stencil.prec j).toFinset
  have hz (j : X) (hj : j ∉ U) (v : E) : pathCovRadial I (φ v) i j (τ v) = 0 := by
    have hh (k : X) : I.ops.cov i k = 0 ∨ I.prec k j = 0 := by
      by_cases h : I.ops.cov i k = 0
      · exact Or.inl h
      · right
        by_contra hn
        exact hj (Finset.mem_biUnion.mpr
          ⟨k,(Set.Finite.mem_toFinset (D.stencil.cov i)).mpr h,
            (Set.Finite.mem_toFinset (D.stencil.prec k)).mpr hn⟩)
    exact congrFun (covRadial_zero I (φ v) hh).1 (τ v)
  have hbase := fun j => covRadial_entry_jet I φ τ x R D j i
  have hsum := jet_weighted_sum U
    (fun j z => pathCovRadial I (φ z) i j (τ z) * pathCovRadial I (φ z) j i (τ z))
    (covPrecAbs I i) (R^537)
    (fun j hj => by funext v; simp [hz j hj v]) (fun j _ => by
      have h := (covRadial_jet I φ τ x R D i j).mul (hbase j)
      apply h.mono
      calc
        _ ≤ R * (covPrecAbs I i j * R^267) * R^269 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.composition.binom
            (mul_nonneg (covPrecAbs_nonneg I i j) (by positivity))) (by positivity)
        _ = _ := by ring)
  have hU : (∑ j ∈ U, covPrecAbs I i j) ≤ R^2 := by
    have hK : FiniteKernelRows (fun x y => |I.ops.cov x y|) := D.stencil.cov.abs
    have hP : FiniteKernelRows (fun x y => |I.prec x y|) := D.stencil.prec.abs
    have hA : FiniteKernelRows (covPrecAbs I) := hK.mul hP
    have hs : Summable (covPrecAbs I i) := summable_of_ne_finset_zero
      (s := (hA i).toFinset) fun j hj => by
        by_contra hn
        exact hj ((Set.Finite.mem_toFinset (hA i)).mpr hn)
    exact (hs.sum_le_tsum U (fun j _ => covPrecAbs_nonneg I i j)).trans
      (covPrecAbs_rows I φ τ x R D i)
  apply hsum.mono
  calc
    _ ≤ R^2*R^537 := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = _ := by rw [← pow_add]

include D in
theorem trace_jet (i : X) :
    LiftFlatScore.JetAt 16 (fun z => pathTrace I (φ z) i (τ z)) x (R ^ 540) := by
  have hsq := trace_square_jet I φ τ x R D i
  have hbase := covRadial_entry_jet I φ τ x R D i i
  have hh := (hsq.smul (1/2)).mono
    (mul_le_of_le_one_left (pow_nonneg (by linarith [D.composition.two]) 539)
        (by norm_num : ‖(1/2:ℝ)‖ ≤ 1))
  exact jet_pow_sub hbase hh D.composition.two

end FormalInput

end SigmaModel.LowExpansionAux
