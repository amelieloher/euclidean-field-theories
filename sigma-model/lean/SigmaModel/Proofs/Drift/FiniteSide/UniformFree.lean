module

public import SigmaModel.Proofs.Drift.FiniteSide.EdgeTail
import SigmaModel.Proofs.Drift.MapRegularity.Localization
import SigmaModel.Proofs.Obs.Classes.SquareTorus
import SigmaModel.Proofs.Obs.Loads.Distance
import SigmaModel.Proofs.Drift.FiniteSide.FreeForms
public import SigmaModel.Statements.Obs.Scalar
import SigmaModel.Proofs.Model.Free.FreeInverse
import SigmaModel.Proofs.Drift.FiniteSide.Support
import SigmaModel.Proofs.Drift.PlaneMap.ScalarLimit

/-!
# Uniform decay of the free forms in `DriftFiniteSide`

The kinetic displacement tail in L2666 is uniform in the level because
the two edge rows in the Gram form satisfy L946.
-/

public section

namespace SigmaModel.DriftFiniteSide

open ObsLoads

theorem euclNorm_lift_le_graphDist {w : ℕ} (x : Site w w) :
    euclNorm ((Periods.square w w).lift x) ≤ (Periods.square w w).graphDist x 0 := by
  have hstep : stepNorm ((Periods.square w w).lift x) = siteDist x 0 := by
    simp [Periods.square, stepNorm, siteDist]
  rw [SquareTorus.graphDist_eq, ← hstep]
  exact euclNorm_le_stepNorm _

theorem torus_exponential_sum {a : ℝ} (ha : 0 < a) (w : ℕ) [NeZero w] :
    (∑ x : Site w w, Real.exp (-a * ((Periods.square w w).graphDist x 0 : ℝ))) ≤
      ∑' z : Lattice, Real.exp (-a * euclNorm z) := by
  classical
  let T := Periods.square w w
  let W (z : Lattice) := Real.exp (-a * euclNorm z)
  have hi : Function.Injective T.lift := Function.LeftInverse.injective T.proj_lift
  have hs := DriftMapRegularity.summable_exp_lattice ha
  calc
    _ ≤ ∑ x, W (T.lift x) := Finset.sum_le_sum fun x _ => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (euclNorm_lift_le_graphDist x) (neg_nonpos.mpr ha.le))
    _ = ∑ z ∈ Finset.univ.image T.lift, W z :=
      (Finset.sum_image (fun _ _ _ _ h => hi h)).symm
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => Real.exp_nonneg _)

open Classical in
private theorem delta_gradient_le {G : Type} [AddCommGroup G] [DecidableEq G] (T : Periods G)
    (f : EdgeOf G) (x : G) {a : ℝ} (ha : 0 ≤ a) :
    |(Pi.single x (1 : ℝ) : G → ℝ) (T.tip f) - (Pi.single x (1 : ℝ) : G → ℝ) f.1| ≤
      Real.exp (a * (1 - (T.graphDist f.1 x : ℝ))) := by
  by_cases h : T.tip f = x ∨ f.1 = x
  · have hd : T.graphDist f.1 x ≤ 1 := by
      rcases h with h | h
      · rw [← h, ← stepNorm_unit f.2]
        exact graphDist_le T (by simp [Periods.tip, Periods.step])
      · rw [← h, graphDist_self]
        omega
    have hd' : (T.graphDist f.1 x : ℝ) ≤ 1 := by exact_mod_cast hd
    have hle : 1 ≤ Real.exp (a * (1 - (T.graphDist f.1 x : ℝ))) :=
      Real.one_le_exp (mul_nonneg ha (sub_nonneg.mpr hd'))
    refine (show |(Pi.single x (1 : ℝ) : G → ℝ) (T.tip f) -
        (Pi.single x (1 : ℝ) : G → ℝ) f.1| ≤ 1 by
      simp only [Pi.single_apply]
      split_ifs <;> norm_num).trans hle
  · have hh := not_or.mp h
    simp [hh.1, hh.2, Real.exp_nonneg]

theorem finite_kernel_pointwise {L : ℕ} [NeZero L] {φ : ℝ → ℝ} {S : StepGeometry} {C : ℝ}
    (hS : S.IsValid φ L C) :
    ∃ B : ℝ, 0 < B ∧ ∀ (w : ℕ) [NeZero w] (i : ℕ), 3 ≤ w →
      (∀ x y, freeKernel φ L w i x y = freeKernel φ L w i y x) →
      ∀ x : Site w w, |freeKernel φ L w i 0 x| ≤
        B * Real.exp (-(1 / S.rStar) * ((Periods.square w w).graphDist 0 x : ℝ)) := by
  classical
  let a := 2 / S.rStar
  have ha : 0 < a := div_pos (by norm_num) hS.pos.2.2
  let C₁ := (|S.c₀| + C ^ 2) * Real.exp (2 * a)
  let Q := ∑' z : Lattice, Real.exp (-(a / 2) * euclNorm z)
  have hQ : 0 ≤ Q := tsum_nonneg fun _ => Real.exp_nonneg _
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨1 + 2 * Q * C₁, by positivity, ?_⟩
  intro w _ i hw hSymm x
  let T := Periods.square w w
  let u : Site w w → ℝ := Pi.single 0 1
  let v : Site w w → ℝ := Pi.single x 1
  let K := freeKernel φ L w i
  have hC : 0 ≤ C := by simpa using hS.bound i 0 ∅
  let D := Real.exp (-(a / 2) * (T.graphDist 0 x : ℝ))
  let E (f : Bond w) := Real.exp (-(a / 2) * (T.graphDist f.1 0 : ℝ))
  have hR : 0 ≤ D := Real.exp_nonneg _
  have hsumE : ∑ f : Bond w, E f ≤ 2 * Q := by
    rw [Fintype.sum_prod_type]
    simp only [E, Fin.sum_univ_two, ← two_mul]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (torus_exponential_sum (half_pos ha) w) (by norm_num)
  have ht (f : Bond w) :
      |S.c₀ * (u f.tip - u f.1) * (v f.tip - v f.1) +
        scalarRoot T S i u f * scalarRoot T S i v f| ≤ C₁ * D * E f := by
    let t₀ := (T.graphDist f.1 0 : ℝ)
    let tx := (T.graphDist f.1 x : ℝ)
    let U := Real.exp (a * (1 - t₀))
    let V := Real.exp (a * (1 - tx))
    have hU : 0 ≤ U := Real.exp_nonneg _
    have hV : 0 ≤ V := Real.exp_nonneg _
    have huu : |u f.tip - u f.1| ≤ U := by
      rw [← SquareTorus.tip_eq f]
      exact delta_gradient_le T f 0 ha.le
    have hvv : |v f.tip - v f.1| ≤ V := by
      rw [← SquareTorus.tip_eq f]
      exact delta_gradient_le T f x ha.le
    have hur : |scalarRoot T S i u f| ≤ C * U := scalarRoot_delta_le hS T i f 0
    have hvr : |scalarRoot T S i v f| ≤ C * V := scalarRoot_delta_le hS T i f x
    have hUV : U * V ≤ Real.exp (2 * a) * D * E f := by
      dsimp only [U, V, D, E]
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri := graphDist_triangle T 0 f.1 x
      rw [graphDist_symm T 0 f.1] at htri
      have ht : (T.graphDist 0 x : ℝ) ≤ t₀ + tx := by
        dsimp only [t₀, tx]
        exact_mod_cast htri
      have hz : 0 ≤ tx := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left ht ha.le, mul_nonneg ha.le hz]
    calc
      _ ≤ |S.c₀| * |u f.tip - u f.1| * |v f.tip - v f.1| +
          |scalarRoot T S i u f| * |scalarRoot T S i v f| := by
        simpa only [abs_mul] using abs_add_le
          (S.c₀ * (u f.tip - u f.1) * (v f.tip - v f.1))
          (scalarRoot T S i u f * scalarRoot T S i v f)
      _ ≤ |S.c₀| * U * V + (C * U) * (C * V) := by
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left huu (abs_nonneg _)) hvv (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) hU))
          (mul_le_mul hur hvr (abs_nonneg _) (mul_nonneg hC hU))
      _ = (|S.c₀| + C ^ 2) * (U * V) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hUV (by positivity)).trans_eq (by dsimp [C₁]; ring)
  rw [freeKernel_entry_eq_edges hS i hw hSymm]
  change |∑ f : Bond w, (S.c₀ * (u f.tip - u f.1) * (v f.tip - v f.1) +
    scalarRoot T S i u f * scalarRoot T S i v f)| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun f _ => ht f).trans ?_)
  rw [← Finset.mul_sum]
  have he : -(1 / S.rStar) = -(a / 2) := by dsimp [a]; ring
  rw [he]
  change (C₁ * D) * ∑ f, E f ≤ (1 + 2 * Q * C₁) * D
  refine (mul_le_mul_of_nonneg_left hsumE (mul_nonneg hC₁ hR)).trans ?_
  rw [show C₁ * D * (2 * Q) = (2 * Q * C₁) * D by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) hR

open Filter in
open scoped Topology in
theorem uniform_free_forms (hCov : Covariance.Stmt) {L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hφ : IsBump φ) (hL : 8 ≤ L) {S : StepGeometry} {C : ℝ} (hS : S.IsValid φ L C) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧ ∀ i,
      ∃ F : FormClass, ∃ κ : Lattice → ℝ, IsForm F κ ∧
        (∀ S₀ : Finset Lattice, ∑ x ∈ S₀, |κ x| * Real.exp (a * euclNorm x) ≤ B) ∧
        ∀ (w : ℕ) [NeZero w], freeKernel φ L w i =
          foldKernel (Periods.square w w).lift (Periods.square w w).proj (convKer κ) := by
  let a := 1 / S.rStar / 2
  have ha : 0 < a := half_pos (one_div_pos.mpr hS.pos.2.2)
  obtain ⟨B₀, hB₀, hfinite⟩ := finite_kernel_pointwise hS
  let W (x : Lattice) := Real.exp (-a * euclNorm x)
  have hW := DriftMapRegularity.summable_exp_lattice ha
  have hWpos : 0 ≤ ∑' x, W x := tsum_nonneg fun x => Real.exp_nonneg _
  refine ⟨a, 1 + B₀ * ∑' x, W x, ha, by positivity, fun i => ?_⟩
  obtain ⟨F, κ, hκ, hfold⟩ := exists_level_form hCov hφ hL i
  have hpoint (x : Lattice) : |κ x| ≤ B₀ * Real.exp (-(1 / S.rStar) * euclNorm x) := by
    have habs := FreeStep.summable_abs_of_decay F.rate_pos.le hκ.decay
    have ht := (DriftPlaneMap.tendsto_fold_convKernel κ habs 0 x).abs
    simp only [sub_zero, map_zero, ← hfold] at ht
    obtain ⟨M, hM⟩ := exists_nat_ge (2 * euclNorm x)
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop M] with s hs
    let w := s + 3
    let T := Periods.square w w
    have hw : 3 ≤ w := by dsimp [w]; omega
    have hs' : (M : ℝ) ≤ (w : ℝ) := by exact_mod_cast hs.trans (Nat.le_add_right s 3)
    have hx : euclNorm x ≤ (w : ℝ) / 2 := by linarith only [hM, hs']
    have hsym (y z : Site w w) : freeKernel φ L w i y z = freeKernel φ L w i z y :=
      (FreeInverse.proof φ hφ L hL w (NeZero.pos w) i).1.isHermitian.apply z y
    have hdist : euclNorm x ≤ T.graphDist 0 (T.proj x) := by
      have he : euclNorm (T.lift (T.proj x)) = euclNorm x := by
        apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp
        calc
          _ = sqNorm (T.proj x) := Real.sq_sqrt (by unfold sqNorm; positivity)
          _ = _ := sqNorm_proj_eq_of_near x hx
      rw [← he, graphDist_symm T]
      exact euclNorm_lift_le_graphDist (T.proj x)
    exact (hfinite w i hw hsym (T.proj x)).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdist (by
        exact neg_nonpos.mpr (one_div_nonneg.mpr hS.pos.2.2.le)))) hB₀.le)
  refine ⟨F, κ, hκ, fun S₀ => ?_, hfold⟩
  calc
    _ ≤ ∑ x ∈ S₀, B₀ * W x := by
      apply Finset.sum_le_sum
      intro x _
      refine (mul_le_mul_of_nonneg_right (hpoint x) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [a]
      ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (hW.sum_le_tsum S₀ (fun _ _ => Real.exp_nonneg _)) hB₀.le
      linarith only [h]

end SigmaModel.DriftFiniteSide
