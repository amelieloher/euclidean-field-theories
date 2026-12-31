module

public import SigmaModel.Proofs.Step.LowExpansion.MatrixJets

/-! The two tangent matrix readouts, with each covariance and precision row summed
before taking the uniform derivative bound (L2038). -/

public section

namespace SigmaModel.LowExpansionAux

open Classical

/-- Finite rows permit regrouping the nested scalar contractions. -/
theorem finite_reassoc_sub {X : Type} (K : X → X → ℝ) (hK : FiniteKernelRows K)
    (a : X → ℝ) (S : Finset X) (ha : ∀ i ∉ S, a i = 0)
    (w : X) (f : X → ℝ) :
    (∑' z, (K w z * f z - ∑' u, a u * (K u z * f z))) =
      (∑' z, K w z * f z) - ∑' u, a u * ∑' z, K u z * f z := by
  classical
  let T := (hK w).toFinset ∪ S.biUnion fun u => (hK u).toFinset
  have hzero (u : X) (hu : u = w ∨ u ∈ S) (z : X) (hz : z ∉ T) : K u z = 0 := by
    by_contra hn
    rcases hu with rfl | hu
    · exact hz (Finset.mem_union_left _ ((Set.Finite.mem_toFinset (hK u)).mpr hn))
    · exact hz (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨u,hu,(Set.Finite.mem_toFinset (hK u)).mpr hn⟩))
  have he (z : X) : (∑' u, a u * (K u z * f z)) = ∑ u ∈ S, a u * (K u z * f z) :=
    tsum_eq_sum fun u hu => by simp [ha u hu]
  have hT (u : X) (hu : u = w ∨ u ∈ S) :
      (∑' z, K u z * f z) = ∑ z ∈ T, K u z * f z :=
    tsum_eq_sum fun z hz => by simp [hzero u hu z hz]
  rw [tsum_eq_sum (s := T)]
  · simp only [he, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := T) (t := S), hT w (Or.inl rfl)]
    rw [tsum_eq_sum (s := S) (fun u hu => by simp [ha u hu])]
    congr 1
    apply Finset.sum_congr rfl
    intro u hu
    rw [hT u (Or.inr hu), Finset.mul_sum]
  · intro z hz
    rw [hzero w (Or.inl rfl) z hz, zero_mul, zero_sub, he]
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro u hu
    simp [hzero u (Or.inr hu) z hz]

namespace FormalInput

variable {E X X' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup X] [AddCommGroup X'] {n : ℕ}
  (I : SigmaModel.FormalInput X X') (φ : E → Leg X X' → Amb n) (τ : E → ℝ)
  (x : E) (R : ℝ) (D : ParameterData (r := 16) I φ τ x R)
  (U : E → X → ℝ → Amb n)
  {a : ℕ} (hU : ∀ i, LiftFlatScore.JetAt 16 (fun z => U z i (τ z)) x (R^a))

include D hU in
theorem mixed_jet (w : X) :
    LiftFlatScore.JetAt 16 (fun z => pathMixed I (φ z) (U z) w (τ z)) x (R^(a+134)) := by
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hi (i : X) := jet_pow_inner (a := 132) (b := a)
    (ref_jet I φ τ x R D w) (hU i) hR D.composition.binom
  exact jet_pow_mono (jet_pow_kernel (kerT I.prec) D.stencil.precT w _
    (D.mass.precT w) hi hR) hR (by omega)

include D hU in
private theorem cov_mixed_jet (w : X) :
    LiftFlatScore.JetAt 16 (fun z => ∑' j, I.ops.cov w j • pathMixed I (φ z) (U z) j (τ z))
      x (R^(a+135)) :=
  jet_pow_kernel I.ops.cov D.stencil.cov w _ (D.mass.cov w)
    (mixed_jet I φ τ x R D U hU) (by linarith [D.composition.two])

include D hU in
theorem radial_mixed_jet (w : X) :
    LiftFlatScore.JetAt 16 (fun z => ∑' w', pathCovRadial I (φ z) w w' (τ z) *
      ∑' j, I.ops.cov w' j • pathMixed I (φ z) (U z) j (τ z)) x (R^(a+405)) := by
  classical
  have hR : 1 ≤ R := by linarith [D.composition.two]
  let S := (D.stencil.cov w).toFinset.biUnion fun j => (D.stencil.prec j).toFinset
  have hz (w' : X) (hw' : w' ∉ S) (v : E) : pathCovRadial I (φ v) w w' (τ v) = 0 := by
    have hh (k : X) : I.ops.cov w k = 0 ∨ I.prec k w' = 0 := by
      by_cases h : I.ops.cov w k = 0
      · exact Or.inl h
      · right
        by_contra hn
        exact hw' (Finset.mem_biUnion.mpr
          ⟨k,(Set.Finite.mem_toFinset (D.stencil.cov w)).mpr h,
            (Set.Finite.mem_toFinset (D.stencil.prec k)).mpr hn⟩)
    exact congrFun (covRadial_zero I (φ v) hh).1 (τ v)
  have hsum := jet_weighted_sum S
    (fun w' z => pathCovRadial I (φ z) w w' (τ z) *
      ∑' j, I.ops.cov w' j • pathMixed I (φ z) (U z) j (τ z))
    (covPrecAbs I w) (R^(a+403))
    (fun w' hw' => by funext z; simp [hz w' hw' z]) (fun w' _ => by
      have h := (covRadial_jet I φ τ x R D w w').mul
        (cov_mixed_jet I φ τ x R D U hU w')
      apply h.mono
      calc
        _ ≤ R * (covPrecAbs I w w' * R^267) * R^(a+135) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right D.composition.binom
          (mul_nonneg (covPrecAbs_nonneg I w w') (by positivity))) (by positivity)
        _ = _ := by
          rw [show R^(a+135) = R^a*R^135 by rw [pow_add],
            show R^(a+403) = R^a*R^403 by rw [pow_add]]
          ring)
  have hS : (∑ w' ∈ S, covPrecAbs I w w') ≤ R^2 := by
    have hK : FiniteKernelRows (fun x y => |I.ops.cov x y|) := D.stencil.cov.abs
    have hP : FiniteKernelRows (fun x y => |I.prec x y|) := D.stencil.prec.abs
    have hA : FiniteKernelRows (covPrecAbs I) := hK.mul hP
    have hs : Summable (covPrecAbs I w) := summable_of_ne_finset_zero
      (s := (hA w).toFinset) fun j hj => by
        by_contra hn
        exact hj ((Set.Finite.mem_toFinset (hA w)).mpr hn)
    exact (hs.sum_le_tsum S (fun j _ => covPrecAbs_nonneg I w j)).trans
      (covPrecAbs_rows I φ τ x R D w)
  have hsum' := hsum.mono (show (∑ w' ∈ S, covPrecAbs I w w') * R^(a+403) ≤ R^(a+405) by
    calc
      _ ≤ R^2*R^(a+403) := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = _ := by rw [← pow_add, show 2+(a+403) = a+405 by omega])
  exact hsum'

include D hU in
theorem tangent_jet (i : X) :
    LiftFlatScore.JetAt 16 (fun z => pathTangent I (φ z) (U z) i (τ z)) x (R^(2*a+541)) := by
  classical
  have hR : 1 ≤ R := by linarith [D.composition.two]
  have hmiddle (w : X) : LiftFlatScore.JetAt 16
      (fun z => ∑' j, (I.ops.cov w j • pathMixed I (φ z) (U z) j (τ z) -
        ∑' w', pathCovRadial I (φ z) w w' (τ z) *
          (I.ops.cov w' j • pathMixed I (φ z) (U z) j (τ z)))) x (R^(a+406)) := by
    let S := (D.stencil.cov w).toFinset.biUnion fun j => (D.stencil.prec j).toFinset
    have hz (w' : X) (hw' : w' ∉ S) (v : E) : pathCovRadial I (φ v) w w' (τ v) = 0 := by
      have hh (k : X) : I.ops.cov w k = 0 ∨ I.prec k w' = 0 := by
        by_cases h : I.ops.cov w k = 0
        · exact Or.inl h
        · right
          by_contra hn
          exact hw' (Finset.mem_biUnion.mpr
            ⟨k,(Set.Finite.mem_toFinset (D.stencil.cov w)).mpr h,
              (Set.Finite.mem_toFinset (D.stencil.prec k)).mpr hn⟩)
      exact congrFun (covRadial_zero I (φ v) hh).1 (τ v)
    have hsum' := radial_mixed_jet I φ τ x R D U hU w
    have hh := jet_pow_sub (cov_mixed_jet I φ τ x R D U hU w) hsum' D.composition.two
    apply (jet_pow_mono hh hR (by omega)).congr
    filter_upwards [] with z
    simpa only [smul_eq_mul] using finite_reassoc_sub I.ops.cov D.stencil.cov
      (fun w' => pathCovRadial I (φ z) w w' (τ z)) S (fun w' hw' => hz w' hw' z) w
      (fun j => pathMixed I (φ z) (U z) j (τ z))
  have hpre (w : X) := jet_pow_inner (a := 132) (b := a)
    (ref_jet I φ τ x R D w) (hU i) hR D.composition.binom
  have hterm (w : X) := jet_pow_mul (hpre w) (hmiddle w) hR D.composition.binom
  have hh := jet_pow_kernel I.prec D.stencil.prec i _ (D.mass.prec i) hterm hR
  apply (jet_pow_mono hh hR (by omega)).congr
  filter_upwards [] with z
  unfold pathTangent
  apply tsum_congr
  intro w
  simp only [smul_eq_mul]
  ring

end FormalInput

end SigmaModel.LowExpansionAux
