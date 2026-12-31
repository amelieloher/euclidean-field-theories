module

public import SigmaModel.Defs.Stiff.Input
public import SigmaModel.Statements.Stiff.Regular
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.PoleSecond
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Gaussian
public import SigmaModel.Proofs.Stiff.RegularJetEstimate.Scaling
import SigmaModel.Proofs.Bg.Lattice.Paths.Geometry
import SigmaModel.Proofs.Euclid.Parameters.CoordinateJets
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `RegularJetEstimate`: the two bounds on the error

P2:L2731–2737. The distance between the pole jets and the finite map is bounded in two ways: by
a negative power of `b` through the Gaussian free energy, and by exponential decay in the
diameter through the decay of each term. The two are interpolated.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Pred
open scoped Matrix

namespace SigmaModel.RegularJetEstimate

/-- A bound by a power of `b` and a bound by decay give both, with a loss of `b^(1/4)` and a
rate divided by 24. -/
theorem interpolate_bounds {x C₁ C₂ b e ρ D : ℝ} (hx : 0 ≤ x) (hC₁ : 1 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hb : 1 ≤ b) (he : e ≤ 3) (h2 : C₂ ≤ b^3) (hA : x ≤ C₁ * b ^ (-e))
    (hB : x ≤ C₂ * Real.exp (-ρ * D)) :
    x ≤ C₁ * b ^ (-e + 1/4) * Real.exp (-(ρ/24) * D) := by
  have hb0 : 0 < b := lt_of_lt_of_le one_pos hb
  have hC10 : 0 ≤ C₁ := zero_le_one.trans hC₁
  have hsplit : x = x ^ (23/24 : ℝ) * x ^ (1/24 : ℝ) := by
    rw [← Real.rpow_add' hx (by norm_num)]
    norm_num
  have h3 : x ^ (23/24 : ℝ) ≤ C₁ * b ^ (-e * (23/24)) := by
    refine (Real.rpow_le_rpow hx hA (by norm_num)).trans ?_
    rw [Real.mul_rpow hC10 (Real.rpow_nonneg hb0.le _), ← Real.rpow_mul hb0.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hb0.le _)
    exact (Real.rpow_le_rpow_of_exponent_le hC₁ (by norm_num : (23/24 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have h4 : x ^ (1/24 : ℝ) ≤ b ^ (1/8 : ℝ) * Real.exp (-(ρ/24) * D) := by
    refine (Real.rpow_le_rpow hx hB (by norm_num)).trans ?_
    rw [Real.mul_rpow hC₂ (Real.exp_nonneg _), ← Real.exp_mul]
    have h5 : C₂ ^ (1/24 : ℝ) ≤ b ^ (1/8 : ℝ) := by
      refine (Real.rpow_le_rpow hC₂ h2 (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hb0.le]
      norm_num
    exact mul_le_mul h5 (Real.exp_le_exp.mpr (le_of_eq (by ring))) (Real.exp_nonneg _)
      (Real.rpow_nonneg hb0.le _)
  rw [hsplit]
  refine (mul_le_mul h3 h4 (Real.rpow_nonneg hx _)
    (mul_nonneg hC10 (Real.rpow_nonneg hb0.le _))).trans ?_
  have h6 : b ^ (-e * (23/24)) * b ^ (1/8 : ℝ) ≤ b ^ (-e + 1/4) := by
    rw [← Real.rpow_add hb0]
    exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
  calc C₁ * b ^ (-e * (23/24)) * (b ^ (1/8 : ℝ) * Real.exp (-(ρ/24) * D))
      = C₁ * (b ^ (-e * (23/24)) * b ^ (1/8 : ℝ)) * Real.exp (-(ρ/24) * D) := by ring
    _ ≤ C₁ * b ^ (-e + 1/4) * Real.exp (-(ρ/24) * D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hC10) (Real.exp_nonneg _)

/-- The diameter of two sites is at most their distance. -/
theorem diameter_two_le {R : ℕ} (I : Fin 2 → Site R R) : diameter I ≤ siteDist (I 0) (I 1) := by
  have h0 (x : Site R R) : siteDist x x = 0 := by simp [siteDist]
  refine ciSup_le' fun i => ciSup_le' fun k => ?_
  fin_cases i <;> fin_cases k
  · simp [h0]
  · simp
  · exact (Bg.PathGeometry.dist_comm _ _).le
  · simp [h0]

variable {g : Grid} {d : ℕ}

/-- The complement of the prediction is symmetric. -/
theorem gridSchur_symm (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (hA : (g.A φ K).transpose = g.A φ K) (x y : g.Y) :
    GridSchur g φ K x y = GridSchur g φ K y x := by
  have h : (GridSchur g φ K).transpose = GridSchur g φ K := by
    unfold GridSchur Grid.P Grid.C
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, hA, Matrix.mul_assoc]
  exact congrFun (congrFun h y) x

theorem gridSchur_eq (D : ConditionalData g d) :
    GridSchur g D.φ D.incoming.K =
      1 - g.Q D.φ * (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ * (g.Q D.φ)ᵀ := by
  rw [Matrix.mul_assoc]
  rfl

/-- The finite map decays, by the decay of the Schur matrix and of the two corrections. -/
theorem abs_driftFiniteMap_le (D : ConditionalData g d) (hb : 1 ≤ D.b)
    (G1 G2 : (g.Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms (g.Q D.φ) D.tensors
      (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ v =
        (G1 ((fieldEquiv g.Y d).symm v), G2 ((fieldEquiv g.Y d).symm v)))
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hS : ∀ Y Z, |GridSchur g D.φ D.incoming.K Y Z| ≤ C * Real.exp (-ρ * siteDist Y Z))
    (m : ℕ) (I : Fin m → g.Y) (v : Fin m → Amb d) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hm : m = 2 ∨ m = 4 ∨ m = 6)
    (hc : |(driftFiniteCorrections (g.Q D.φ) D.tensors m).1 I v| +
      |(driftFiniteCorrections (g.Q D.φ) D.tensors m).2 I v| ≤
        C * Real.exp (-ρ * diameter I)) :
    |driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ m I v| ≤ 2 * C * Real.exp (-ρ * diameter I) := by
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  have ht : 0 ≤ D.b⁻¹ := inv_nonneg.mpr hb0.le
  have ht1 : D.b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  rw [driftFiniteMap_decomp (g.Q D.φ) D.tensors D.b⁻¹ G1 G2 h1 h2 hG m I v]
  set c1 := (driftFiniteCorrections (g.Q D.φ) D.tensors m).1 I v with hc1
  set c2 := (driftFiniteCorrections (g.Q D.φ) D.tensors m).2 I v with hc2
  have hw : |mapWeight D.b⁻¹ m * c1| ≤ |c1| := by
    rw [abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    unfold mapWeight
    split
    · rwa [abs_of_nonneg ht]
    · split <;> simp
  have hp : |D.b⁻¹ ^ (3 - m/2) * c2| ≤ |c2| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht ht1)
  have hq : |iteratedFDeriv ℝ m (fun w : g.Y → Amb d => if m = 2 then fieldQuad d
        (1 - g.Q D.φ * (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ * (g.Q D.φ)ᵀ) w
        else 0) 0 (fun i => Pi.single (I i) (v i))| ≤ C * Real.exp (-ρ * diameter I) := by
    rw [← gridSchur_eq]
    rcases eq_or_ne m 2 with rfl | hm2
    · simp only [ite_true]
      rw [iteratedFDeriv_two_fieldQuad, ← gridSchur_symm _ _ hA (I 0) (I 1), add_self_div_two,
        abs_mul]
      have hin : |inner ℝ (v 0) (v 1)| ≤ (1 : ℝ) :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hv 0) (hv 1) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      refine (mul_le_of_le_one_right (abs_nonneg _) hin).trans ((hS _ _).trans ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have h3 : (diameter I : ℝ) ≤ siteDist (I 0) (I 1) := by
        exact_mod_cast diameter_two_le I
      exact mul_le_mul_of_nonpos_left h3 (neg_nonpos.mpr hρ)
    · simp only [ite_eq_right hm2, iteratedFDeriv_fun_zero, Pi.zero_apply,
        zero_apply, abs_zero]
      exact mul_nonneg hC (Real.exp_nonneg _)
  have h3 := abs_add_three
    (iteratedFDeriv ℝ m (fun w : g.Y → Amb d => if m = 2 then fieldQuad d
      (1 - g.Q D.φ * (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ * (g.Q D.φ)ᵀ) w else 0) 0
      (fun i => Pi.single (I i) (v i)))
    (mapWeight D.b⁻¹ m * c1) (D.b⁻¹ ^ (3 - m/2) * c2)
  linarith

/-- At order two the finite map is the Schur matrix up to `1/b`. -/
theorem abs_driftFiniteMap_two_sub (D : ConditionalData g d) (hb : 1 ≤ D.b)
    (G1 G2 : (g.Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms (g.Q D.φ) D.tensors
      (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ v =
        (G1 ((fieldEquiv g.Y d).symm v), G2 ((fieldEquiv g.Y d).symm v)))
    (hA : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    (I : Fin 2 → g.Y) (e : Amb d) (he : ‖e‖ = 1) {B : ℝ}
    (hc : |(driftFiniteCorrections (g.Q D.φ) D.tensors 2).1 I (fun _ => e)| +
      |(driftFiniteCorrections (g.Q D.φ) D.tensors 2).2 I (fun _ => e)| ≤ B) :
    |driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ 2 I (fun _ => e) -
      GridSchur g D.φ D.incoming.K (I 0) (I 1)| ≤ D.b⁻¹ * B := by
  have hb0 : 0 < D.b := lt_of_lt_of_le one_pos hb
  have ht : 0 ≤ D.b⁻¹ := inv_nonneg.mpr hb0.le
  have ht1 : D.b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  rw [driftFiniteMap_decomp (g.Q D.φ) D.tensors D.b⁻¹ G1 G2 h1 h2 hG 2 I (fun _ => e)]
  simp only [ite_true]
  rw [← gridSchur_eq, iteratedFDeriv_two_fieldQuad,
    ← gridSchur_symm _ _ hA (I 0) (I 1), add_self_div_two, real_inner_self_eq_norm_sq, he]
  set c1 := (driftFiniteCorrections (g.Q D.φ) D.tensors 2).1 I (fun _ => e)
  set c2 := (driftFiniteCorrections (g.Q D.φ) D.tensors 2).2 I (fun _ => e)
  have hw : mapWeight D.b⁻¹ 2 = D.b⁻¹ := by simp [mapWeight]
  have h2' : D.b⁻¹ ^ (3 - 2/2) = D.b⁻¹ * D.b⁻¹ := by norm_num [sq]
  rw [hw, h2']
  have h3 : GridSchur g D.φ D.incoming.K (I 0) (I 1) * 1 ^ 2 + D.b⁻¹ * c1 +
      D.b⁻¹ * D.b⁻¹ * c2 - GridSchur g D.φ D.incoming.K (I 0) (I 1) =
      D.b⁻¹ * (c1 + D.b⁻¹ * c2) := by ring
  rw [h3, abs_mul, abs_of_nonneg ht]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (le_trans ?_ hc)) ht
  refine add_le_add le_rfl ?_
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (abs_nonneg _) ht1

/-- The Gaussian free energy of the scaled potential gives the power of `b` for the difference
of the pole jets of the free energy and the finite map. -/
theorem abs_sub_driftFiniteMap (D : ConditionalData g d) (hb : 0 < D.b)
    {U : Set (g.Y × Fin d → ℝ)} {γ : ℝ} (hfam : EuclidFamily U D.scaledW γ) (h0 : 0 ∈ U)
    (G1 G2 : (g.Y × Fin d → ℝ) → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G1)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G2)
    (hG : ∀ v, driftGaussianTerms (g.Q D.φ) D.tensors
      (Matrix.of D.tensors.K + (g.Q D.φ)ᵀ * g.Q D.φ)⁻¹ v =
        (G1 ((fieldEquiv g.Y d).symm v), G2 ((fieldEquiv g.Y d).symm v)))
    (h6 : iteratedFDeriv ℝ 6 G1 0 = 0) {C : ℝ}
    (hF : ∀ m : ℕ, 1 ≤ m → m ≤ 6 → ∀ label : Fin m → g.Y × Fin d,
      |euclidParamPartial (fun θ => euclidFreeEnergy 1 (D.scaledW θ)) (List.ofFn label) 0 -
        euclidParamPartial (fun θ => (∑ k, ∑ l, θ k * D.schurMatrix k l * θ l)/2 +
          D.b⁻¹ * G1 θ + D.b⁻¹^2 * G2 θ) (List.ofFn label) 0| ≤ C * D.b⁻¹^3)
    (k : ℕ) (hk : 1 ≤ k) (hk3 : k ≤ 3) (I : Fin (2*k) → g.Y) (v : Fin (2*k) → Amb d)
    (hv : ∀ i, ‖v i‖ ≤ 1) :
    |poleJet (D.logIntegral (fun _ => poleSpin d) (poleFrame d g.X) none) I v -
      driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ (2*k) I v| ≤
        (d : ℝ)^(2*k) * C * (D.b^(k-1) * D.b⁻¹^3) := by
  obtain ⟨_, hfs, hjet⟩ := freeEnergy_pole D hb hfam h0
  have hm : ((2*k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  set f := fun θ => euclidFreeEnergy 1 (D.scaledW θ) with hf
  set h := fun θ : g.Y × Fin d → ℝ => (∑ k, ∑ l, θ k * D.schurMatrix k l * θ l)/2 +
    D.b⁻¹ * G1 θ + D.b⁻¹^2 * G2 θ with hh
  have hhs : ContDiff ℝ (⊤ : ℕ∞) h := by
    refine ((ContDiff.div_const ?_ _).add (contDiff_const.mul h1)).add (contDiff_const.mul h2)
    exact ContDiff.sum fun a _ => ContDiff.sum fun c _ =>
      ((contDiff_apply ℝ ℝ a).mul contDiff_const).mul (contDiff_apply ℝ ℝ c)
  have hU : IsOpen U := hfam.1.1
  have hM : driftFiniteMap (g.Q D.φ) D.tensors D.b⁻¹ (2*k) I v =
      D.b^(k-1) * iteratedFDeriv ℝ (2*k) h 0
        (fun i => (fieldEquiv g.Y d).symm (Pi.single (I i) (v i))) := by
    have he := driftFiniteMap_eq (g.Q D.φ) D.tensors (inv_pos.mpr hb) G1 G2 h1 h2 hG h6
      D.schurMatrix (fun x y => by
        unfold ConditionalData.schurMatrix
        rw [gridSchur_eq]) (2*k) (by omega) I v
    rw [he, inv_inv, show 2*k/2 - 1 = k - 1 by omega]
  have hbk : D.b⁻¹ * D.b^k = D.b^(k-1) := by
    conv_lhs => rw [show k = (k-1) + 1 by omega, pow_succ]
    field_simp
  rw [hjet k hk I v, hbk, hM, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hb.le _)]
  have hT := abs_apply_single_le
    (iteratedFDeriv ℝ (2*k) f 0 - iteratedFDeriv ℝ (2*k) h 0) I v hv
    (B := C * D.b⁻¹^3) fun label => by
      have e1 := EuclidParameters.partial_eq_iterated hU (r := 2*k) (hfs.of_le hm) (2*k) le_rfl
        label 0 h0
      have e2 := EuclidParameters.partial_eq_iterated isOpen_univ (r := 2*k)
        (hhs.of_le hm).contDiffOn (2*k) le_rfl label 0 (Set.mem_univ _)
      rw [sub_apply, ← e1, ← e2]
      exact hF (2*k) (by omega) (by omega) label
  rw [sub_apply] at hT
  refine (mul_le_mul_of_nonneg_left hT (pow_nonneg hb.le _)).trans_eq ?_
  ring

end SigmaModel.RegularJetEstimate
