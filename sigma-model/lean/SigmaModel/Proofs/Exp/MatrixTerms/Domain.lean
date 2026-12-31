module

public import SigmaModel.Proofs.Exp.MatrixTerms.Degree
public import SigmaModel.Statements.Exp.Scales
import SigmaModel.Proofs.Exp.MatrixDomain.Geometry
import SigmaModel.Proofs.Exp.CentreChords.MeanLocal
import SigmaModel.Proofs.Exp.CentreChords.AffineLocal
import SigmaModel.Proofs.Exp.LocalTerms.Geometry

/-!
# The local matrix-word domain (L1244–L1248, L1604–L1614)

The windows are independent of the spins. The parent path estimate applies on
the one-M buffer of visited blocks, and the small-chart condition bounds the
tangent endpoints.
-/

public section

namespace SigmaModel.ExpMatrixTerms

open Classical
open scoped Matrix

variable {𝕜 G G' : Type} [RCLike 𝕜] [AddCommGroup G] [AddCommGroup G']
  {n : ℕ} (X : StepOn 𝕜 n G G') (s : StepState n G G')

private theorem kernel_entry_bound {I : Type} [Fintype I] {D : I → I → ℝ}
    {d : I → I → ℝ} {a K : ℝ} (ha : 0 ≤ a) (hd : ∀ x y, 0 ≤ d x y)
    (h : Bg.KernelBound d a D K K) (x y : I) : |D x y| ≤ K := by
  have hr := (h.1 x).2
  rw [tsum_fintype] at hr
  have he := (Finset.single_le_sum
    (f := fun z => Real.exp (a * d x z) * ‖D x z‖)
    (fun z _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (Finset.mem_univ y)).trans hr
  rw [Real.norm_eq_abs] at he
  have h₁ : 1 ≤ Real.exp (a * d x y) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg ha (hd x y))
  exact (le_mul_of_one_le_left (abs_nonneg _) h₁).trans he

private theorem wide_mono (hg : X.g.IsLawful) {P Q : Finset G'} {t t' : ℝ}
    (hP : P ⊆ Q) (ht : t ≤ t') : wide X.g X.T' X.M t P ⊆ wide X.g X.T' X.M t' Q := by
  intro Y hY
  obtain ⟨Z, hZ, hY⟩ := Finset.mem_biUnion.mp hY
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hY
  have hs : (0 : ℝ) < X.g.side := by exact_mod_cast hg.side_pos
  refine Finset.mem_biUnion.mpr ⟨Z, hP hZ, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
  apply (ExpLocalTerms.mem_ball_iff _ _ _).mpr
  refine ((ExpLocalTerms.mem_ball_iff _ _ _).mp hz).trans ?_
  gcongr

private theorem good_mono {P Q : Finset G'} (hP : P ⊆ Q) (hQ : X.IsGood s Q) :
    X.IsGood s P := by
  intro f hf hm
  obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hf
  exact hQ f (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hP (Finset.mem_product.mp ha).1, Finset.mem_univ _⟩, hP hb⟩) hm

/-- All numerical domain conditions on a fixed label are supplied by the window, parent,
chart, and centre estimates. -/
theorem linkDomain_of_bounds {D K Q : ℝ} {m : ℕ} (hK : 1 ≤ K) (hQ : 2 ≤ Q)
    (hQ' : 3 * X.Kc ≤ Q) (hKc : 0 ≤ X.Kc) (hg : X.g.IsLawful) (hc : X.T.IsCoarse X.g X.T')
    (hd : IsSiteDist X.T.dist D) (hM : 100 * (X.g.side : ℝ) ≤ X.M)
    (hu : 0 < X.u) (hu' : X.u ≤ X.u') (hu'' : X.u' ≤ 2 * X.u) (hu₁ : X.u' ≤ 1)
    (hbig : 1 + (X.M : ℝ) ≤ X.big)
    (hArange : ∀ x y, X.prec x y ≠ 0 → X.T.dist x y ≤ X.range)
    (o : G') (P : Finset G') (j : Fin 3)
    (hA : Bg.KernelBound (fun x y : X.freeIn s P => X.T.dist x y) K⁻¹ (X.walkA s P) K K)
    (hC : Bg.KernelBound (fun x y : X.freeIn s P => X.T.dist x y) K⁻¹ (X.walkC s P) K K)
    (hmean : ∀ Y : G', wide X.g X.T' X.M 1 {Y} ⊆ s.B →
      X.IsGood s (wide X.g X.T' X.M 1 {Y}) →
      ∀ x ∈ X.free s.B s.m, X.T.blockOf X.g X.T' x = Y →
        JetAt 8 X.u' (fun W => X.mu {s with V := W} x) s.V (Q * X.big ^ m * X.u))
    (hB : X.supp (.term (.mat j) o P 0) ⊆ s.B)
    (hgood : X.IsGood s (X.supp (.term (.mat j) o P 0)))
    (hsmall : X.IsSmall s (wide X.g X.T' X.M 10 (insert o P))) :
    LinkDomain X s P K (32 * X.big * X.u) (Q * X.big ^ m * X.u) := by
  have hb : 1 ≤ X.big := by linarith [Nat.cast_nonneg (α := ℝ) X.M]
  have hbpow : 1 ≤ X.big ^ m := one_le_pow₀ hb
  have hzu : X.u' ≤ Q * X.big ^ m * X.u :=
    hu''.trans (mul_le_mul_of_nonneg_right
      (hQ.trans (le_mul_of_one_le_right (by linarith) hbpow)) hu.le)
  have hbu : X.u' ≤ 32 * X.big * X.u :=
    hu''.trans (mul_le_mul_of_nonneg_right (by linarith) hu.le)
  have hwide : wide X.g X.T' X.M 1 P ⊆ X.supp (.term (.mat j) o P 0) := by
    simp only [StepOn.supp, StepLabel.IsMark, StepOn.place]
    exact wide_mono X hg (Finset.subset_insert o P) (by norm_num)
  refine ⟨hK, ⟨hu.le.trans hu', hu₁, hbu, hzu⟩, ?_, ?_, ?_, ?_, hd.symm, ?_, ?_, ?_⟩
  · intro x y
    exact kernel_entry_bound (I := X.freeIn s P) (inv_nonneg.mpr (by linarith))
      (fun x y => hd.nonneg x y) hA x y
  · intro x y
    exact kernel_entry_bound (I := X.freeIn s P) (inv_nonneg.mpr (by linarith))
      (fun x y => hd.nonneg x y) hC x y
  · intro x y hxy
    exact not_not.mp (fun h => (not_le_of_gt hxy) (hArange x y h))
  · exact fun x y hxy => CentreChords.covK_far X s hxy
  · intro x y hxy
    exact (ExpMatrixDomain.parent_chord X s P hg hc hM hu''
      (good_mono X s hwide hgood) x y hxy).trans (by gcongr)
  · intro x
    have hp := (CentreChords.mem_sites_iff X hg hc P x).mp
      (Finset.mem_inter.mp x.property).2
    have hm : X.T.blockOf X.g X.T' x ∈ wide X.g X.T' X.M 10 (insert o P) := by
      refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_insert_of_mem hp, ?_⟩
      exact Finset.mem_image.mpr ⟨_, ExpLocalTerms.centre_mem_ball _ (by positivity),
        X.T'.proj_lift _⟩
    have hs := hsmall x (Finset.mem_inter.mp x.property).1 hm
    have hpos : 0 ≤ 3 * X.Kc * X.u := by positivity
    have hcq : ‖(s.q x : Amb n) - X.parent s.V x‖ ≤ 3 * X.Kc * X.u := by
      unfold StepOn.turnSq at hs
      exact nonneg_le_nonneg_of_sq_le_sq hpos (by simpa only [pow_two] using hs)
    exact hcq.trans (mul_le_mul_of_nonneg_right
      (hQ'.trans (le_mul_of_one_le_right (by linarith) hbpow)) hu.le)
  · intro x
    let Y := X.T.blockOf X.g X.T' x
    have hp := (CentreChords.mem_sites_iff X hg hc P x).mp
      (Finset.mem_inter.mp x.property).2
    have hy : {Y} ⊆ P := by simpa [Y] using hp
    have hlocal := (wide_mono X hg hy (le_refl (1 : ℝ))).trans hwide
    exact hmean Y (hlocal.trans hB) (good_mono X s hlocal hgood) x
      (Finset.mem_inter.mp x.property).1 rfl

end SigmaModel.ExpMatrixTerms
