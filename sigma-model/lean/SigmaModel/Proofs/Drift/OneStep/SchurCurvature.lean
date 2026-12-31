module

public import SigmaModel.Proofs.Drift.OneStep.SchurInsertionFormula
public import SigmaModel.Proofs.Drift.OneStep.CurvatureMatrix
import SigmaModel.Proofs.Drift.OneStep.CurvatureArithmetic
public import SigmaModel.Proofs.Drift.OneStep.ScalarMatrixBounds
import SigmaModel.Proofs.Drift.MapRegularity.ScalarEnvironment
import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
# Uniform square Schur curvature estimates

L2406–L2408, L2418. Two precision insertions are bounded in
the weighted matrix norm. Their change charges the base
precision and the first scalar coefficient.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftMapOneStepBounds

open DriftWard DriftMapRegularity FreeStep Bg

theorem square_schur_curvature_bounds (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ U : ℝ, 0 < U → ∃ A : ℝ, 0 < A ∧
        ∀ k k' v v' : Lattice → ℝ, IsDriftScalar F h 0 k → IsDriftScalar F h 0 k' →
          Summable (fun x => |v x| * Real.exp (h*latticeSize x)) →
          Summable (fun x => |v' x| * Real.exp (h*latticeSize x)) →
          (∀ x, v (-x) = v x) → (∀ x, v' (-x) = v' x) →
          driftStripNorm v h ≤ ENNReal.ofReal U → driftStripNorm v' h ≤ ENNReal.ofReal U →
          ∀ s x, let V := squarePeriods s
            |squareSchurDirection φ L s k v 2 x / 2| ≤ A*Real.exp (-c*V.dist 0 x) ∧
            |squareSchurDirection φ L s k' v' 2 x / 2 -
              squareSchurDirection φ L s k v 2 x / 2| ≤
              A*((driftStripNorm (k'-k) h).toReal+(driftStripNorm (v'-v) h).toReal) *
                Real.exp (-c*V.dist 0 x) := by
  obtain ⟨a,h₀,ha,hh₀,_,setup⟩ := scalar_parameters φ hφ F
  refine ⟨a/4,h₀,by positivity,hh₀,fun h hh hr => ?_⟩
  obtain ⟨ε,R,hε,hR,L₁,setup⟩ := setup h hh hr
  obtain ⟨n,hn⟩ := exists_nat_ge (2*a/h)
  refine ⟨max L₁ n,fun L _ hL U hU => ?_⟩
  obtain ⟨Ag,hg,setup⟩ := setup L ((le_max_left _ _).trans hL)
  let g := ordinaryGrid φ L
  let b := a/(4*(L:ℝ))
  have hLp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hb : 0 < b := by dsimp [b]; positivity
  have hbh : b < h/4 := by
    have hn' : 2*a/h ≤ (L:ℝ) := hn.trans (by exact_mod_cast (le_max_right L₁ n).trans hL)
    have ht := (div_le_iff₀ hh).mp hn'
    dsimp [b]
    apply (div_lt_iff₀ (by positivity : 0 < 4*(L:ℝ))).mpr
    nlinarith
  let M := R*(L:ℝ)^2*latticeExpSum (a/L/2)*latticeExpSum (a/L/2-b)
  let D := foldFactor 1 (h/2)*latticeExpSum (h/4-b)
  let B := D*U
  let W := averageWeightBound g b
  have hM : 0 ≤ M := by
    have h₁ := latticeExpSum_nonneg (a/L/2)
    have h₂ := latticeExpSum_nonneg (a/L/2-b)
    dsimp [M]
    positivity
  have hD : 0 ≤ D := mul_nonneg (foldFactor_nonneg _ _) (latticeExpSum_nonneg _)
  have hB : 0 ≤ B := mul_nonneg hD hU.le
  have hW : 0 ≤ W := averageWeightBound_nonneg g b
  let A := curvatureConstant M B D W
  have hA : 0 < A := curvatureConstant_pos hM hB hD hW
  refine ⟨A,hA,?_⟩
  intro k k' v v' hk hk' hv hv' he he' hvN hvN' s x V
  let P := Periods.square (L*(s+3)) (L*(s+3))
  let Q := driftAverageMatrix g P V
  let K (k : Lattice → ℝ) := Matrix.of (foldKernel P.lift P.proj (convKer k))
  let H (k : Lattice → ℝ) := K k + Qᵀ*Q
  let C (k : Lattice → ℝ) : Matrix (Site (L*(s+3)) (L*(s+3))) _ ℝ := (H k)⁻¹
  have hPV : P.IsCoarse g V := ObsFold.square_coarse φ L (s+3)
  have hSetup (q : Lattice → ℝ) (hq : IsDriftScalar F h 0 q) :
      IsUnit (H q) ∧ KernelBound P.dist b (C q) M M := by
    have hq' := scalar_radius_mono hε.le hq
    obtain ⟨hn,C₀,hC₀,hC₀b⟩ := setup q hq'
    have h := finite_scalar_setup hg hh (div_pos ha hLp)
      (show 0 ≤ R*(L:ℝ)^2 by positivity) hq' hn C₀ hC₀ hC₀b P V hPV
    refine ⟨h.1,?_⟩
    have hs : b < a/L/2 := by dsimp [b]; field_simp; linarith
    have hR' : 0 ≤ R*(L:ℝ)^2*latticeExpSum (a/L/2) := by
      have := latticeExpSum_nonneg (a/L/2)
      positivity
    exact quotient_kernel_bound P hs hR' h.2.2
  obtain ⟨hH,hC⟩ := hSetup k hk
  obtain ⟨hH',hC'⟩ := hSetup k' hk'
  have hV : KernelBound P.dist b (K v) B B :=
    folded_scalar_matrix_bound P hh hbh hU.le hv he hvN
  have hV' : KernelBound P.dist b (K v') B B :=
    folded_scalar_matrix_bound P hh hbh hU.le hv' he' hvN'
  let E := (driftStripNorm (k'-k) h).toReal
  let N := (driftStripNorm (v'-v) h).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hplain {q : Lattice → ℝ}
      (hq : Summable (fun x => |q x| * Real.exp (h*latticeSize x))) :
      Summable (fun x => |q x|) :=
    hq.of_nonneg_of_le (fun _ => abs_nonneg _) fun x => le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hDiff (q q' : Lattice → ℝ)
      (hsq : Summable (fun x => |q x| * Real.exp (h*latticeSize x)))
      (hsq' : Summable (fun x => |q' x| * Real.exp (h*latticeSize x)))
      (heq : ∀ x, q (-x) = q x) (heq' : ∀ x, q' (-x) = q' x) :
      KernelBound P.dist b (K q'-K q) (D*(driftStripNorm (q'-q) h).toReal)
        (D*(driftStripNorm (q'-q) h).toReal) := by
    have he' : K q'-K q = K (q'-q) := by
      ext x y
      simp only [K, fold_conv_sub P (hplain hsq') (hplain hsq),Matrix.of_apply,Matrix.sub_apply,
        Pi.sub_apply]
    rw [he']
    have hs := DriftSchur.weighted_sub hsq' hsq
    have he (x : Lattice) : (q'-q) (-x) = (q'-q) x := congrArg₂ (· - ·) (heq' x) (heq x)
    exact folded_scalar_matrix_bound P hh hbh ENNReal.toReal_nonneg hs he
      (ENNReal.ofReal_toReal (DriftSchur.stripNorm_finite hh hs he)).ge
  have hKδ := hDiff k k' hk.1 hk'.1 (even_of_turn fun x => (hk.2.2.1 x).1)
    (even_of_turn fun x => (hk'.2.2.1 x).1)
  have hHδ : H k'-H k = K k'-K k := by dsimp [H]; abel
  have hMat := averaged_curvature_bounds hg P V hPV hb.le hM hB hD hE hN
    (H k) (H k') (K v) (K v') hH hH' hC hC' hV hV'
    (hHδ.symm ▸ hKδ) (hDiff v v' hv hv' he he') 0 x
  let Z (k v : Lattice → ℝ) := C k*K v*C k*K v*C k
  have hEq (q w : Lattice → ℝ) (hq : Summable (fun x => |q x|))
      (hw : Summable (fun x => |w x|)) (hu : IsUnit (H q)) :
      squareSchurDirection φ L s q w 2 x / 2 = -(Q*Z q w*Qᵀ) 0 x :=
    square_schur_second_insertion s q w hq hw x hu
  have hscale : b * (g.side:ℝ) = a/4 := by
    change a/(4*(L:ℝ))*(L:ℝ) = a/4
    field_simp
  rw [hEq k v (hplain hk.1) (hplain hv) hH,
    hEq k' v' (hplain hk'.1) (hplain hv') hH']
  have hMat₁ : |(Q*Z k v*Qᵀ) 0 x| ≤ W*(M^3*B^2)*Real.exp (-(a/4)*V.dist 0 x) := by
    have h := hMat.1
    change |(Q*Z k v*Qᵀ) 0 x| ≤ W*(M^3*B^2)*Real.exp (-(b*g.side)*V.dist 0 x) at h
    rwa [hscale] at h
  have hMat₂ : |(Q*Z k' v'*Qᵀ) 0 x-(Q*Z k v*Qᵀ) 0 x| ≤
      W*(3*M^4*B^2*D*E+2*M^3*B*D*N)*Real.exp (-(a/4)*V.dist 0 x) := by
    have h := hMat.2
    change |(Q*Z k' v'*Qᵀ) 0 x-(Q*Z k v*Qᵀ) 0 x| ≤
      W*(3*M^4*B^2*D*E+2*M^3*B*D*N)*Real.exp (-(b*g.side)*V.dist 0 x) at h
    rwa [hscale] at h
  constructor
  · rw [abs_neg]
    exact hMat₁.trans (mul_le_mul_of_nonneg_right
      (curvatureConstant_upper hM hB hD hW) (Real.exp_nonneg _))
  · rw [neg_sub_neg,abs_sub_comm]
    exact hMat₂.trans (mul_le_mul_of_nonneg_right
      (curvatureConstant_difference hM hB hD hW hE hN) (Real.exp_nonneg _))

end SigmaModel.DriftMapOneStepBounds
