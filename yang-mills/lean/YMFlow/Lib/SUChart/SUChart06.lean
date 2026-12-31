module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Probability.ProductMeasure
public import YMFlow.M1.Statements.Basics
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M1.Statements.Energy
public import YMFlow.M1.Statements.Facts
public import YMFlow.M1.Statements.OneStep
public import YMFlow.Lib.Misc.Misc02
public import YMFlow.Lib.Misc.Misc08
public import YMFlow.Lib.Misc.Misc09
public import YMFlow.Lib.Resolvent.Resolvent01
public import YMFlow.Lib.SUChart.SUChart01
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03

/-!
# YMFlow.Lib.SUChart.SUChart06

Library subject `SUChart`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.SU.Diag`
- `YMFlow.M1.Proofs.TreePoly.Log`
- `YMFlow.M2.Proofs.FieldDensity.Psi`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Link`
- `YMFlow.M1.Proofs.Covariance.Real`
- `YMFlow.M1.Proofs.DerivNorm.TorusChart`
- `YMFlow.M1.Proofs.F2_5.Chart`
- `YMFlow.M3.Proofs.Spin.Log`
- `YMFlow.M3.Proofs.Ward.Log`
- `YMFlow.M1.Proofs.Mixed.Mat`
- `YMFlow.M1.Proofs.PerRule.Log`
- `YMFlow.M1.Proofs.Pointwise.Mat`
- `YMFlow.M1.Proofs.Fe.Lie`
- `YMFlow.M1.Proofs.Fluctuation.MatT`
- `YMFlow.M1.Proofs.Lift.Hvec`
- `YMFlow.M1.Proofs.Mixed.LogProd`
- `YMFlow.M1.Proofs.PerRule.Psi`
- `YMFlow.M1.Proofs.Pointwise.Log`
- `YMFlow.M1.Proofs.SU.Decomp`
- `YMFlow.M1.Proofs.SmoothEnergy.Basic`
- `YMFlow.M2.Proofs.LaplaceAsymp.CV.Coord`
- `YMFlow.M1.Proofs.Covariance.Step`
- `YMFlow.M1.Proofs.F2_5.Jac`
- `YMFlow.M1.Proofs.F2_6.LieExp`
- `YMFlow.M1.Proofs.SU.Norm`
- `YMFlow.M1.Proofs.Kcompare.Event`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}
variable {W : Matrix (Fin N) (Fin N) ℂ}

theorem cd_mul (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (a b : Fin N → ℂ) : cd W a * cd W b = cd W (a * b) := by
  have h := Unitary.star_mul_self_of_mem hW
  unfold cd
  calc W * diagonal a * star W * (W * diagonal b * star W)
      = W * diagonal a * (star W * W) * diagonal b * star W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one, diag_mul, Matrix.mul_assoc]; simp only [Matrix.mul_assoc]

theorem cd_one (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) : cd W 1 = 1 := by
  unfold cd
  rw [diag_one, Matrix.mul_one]
  exact Unitary.mul_star_self_of_mem hW

theorem cd_add (a b : Fin N → ℂ) : cd W (a + b) = cd W a + cd W b := by
  simp only [cd, diag_add, Matrix.mul_add, Matrix.add_mul]

theorem cd_neg (a : Fin N → ℂ) : cd W (-a) = -cd W a := by
  simp only [cd, diag_neg, Matrix.mul_neg, Matrix.neg_mul]

theorem cd_sub (a b : Fin N → ℂ) : cd W (a - b) = cd W a - cd W b := by
  rw [sub_eq_add_neg, cd_add, cd_neg, ← sub_eq_add_neg]

theorem cd_smul (c : ℂ) (a : Fin N → ℂ) : cd W (c • a) = c • cd W a := by
  simp only [cd, diag_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem cd_trace (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (a : Fin N → ℂ) : (cd W a).trace = ∑ j, a j := by
  have h := Unitary.star_mul_self_of_mem hW
  unfold cd
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul, Matrix.trace_diagonal]

theorem cd_star (a : Fin N → ℂ) : star (cd W a) = cd W (star a) := by
  unfold cd
  rw [star_mul, star_mul, star_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_assoc]

theorem cd_pow (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (a : Fin N → ℂ) (k : ℕ) : cd W a ^ k = cd W (a ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, cd_one hW]
  | succ k ih => rw [pow_succ, ih, cd_mul hW, pow_succ]

theorem cd_det (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (a : Fin N → ℂ) : (cd W a).det = ∏ j, a j := by
  have h := Unitary.star_mul_self_of_mem hW
  unfold cd
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, h,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

theorem cd_exp (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) (a : Fin N → ℂ) :
    NormedSpace.exp (cd W a) = cd W (fun j => NormedSpace.exp (a j)) := by
  let U : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    ⟨W, star W, Unitary.mul_star_self_of_mem hW, Unitary.star_mul_self_of_mem hW⟩
  have h := Matrix.exp_units_conj U (diagonal a)
  have e : NormedSpace.exp (diagonal a) = diagonal (fun j => NormedSpace.exp (a j)) := by
    rw [Matrix.exp_diagonal, Pi.exp_def]
  rw [e] at h
  exact h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem real_exp_hasSum (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp t

theorem absSU_one' (hN : 0 < N) : absSU (1 : SU N) = 0 := by
  rw [YMFlow.Lib.SUChart.absSU_eq_TreePoly hN]
  simp

theorem lie_mat_sub (A B : Lie N) : (A - B).mat = A.mat - B.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Filter Topology NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The matrix of `expSU (F z)` is `C^∞` when `F` is. -/
theorem contDiff_expSU_mat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → Lie N}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ((expSU (F z) : SU N) : Matrix (Fin N) (Fin N) ℂ)) :=
  YMFlow.Lib.SUChart.contDiff_exp_mat_Lowest.comp ((YMFlow.Lib.Misc.matL N).contDiff.comp hF)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem expSU_injOn_ball (H : HaarChart N) : InjOn (expSU : Lie N → SU N) (ball 0 H.r) :=
  fun X hX Y hY h => by rw [← H.inv_left X hX, ← H.inv_left Y hY, h]

/-- The measure `J(X) dX` on the closed ball of radius `ρ`. -/
def jMeas (H : HaarChart N) (ρ : ℝ) : Measure (Lie N) :=
  (volume.restrict (closedBall (0 : Lie N) ρ)).withDensity fun X => ENNReal.ofReal (H.J X)

theorem continuousOn_J (H : HaarChart N) {ρ : ℝ} (hρ : ρ < H.r) :
    ContinuousOn H.J (closedBall 0 ρ) :=
  H.J_smooth.continuousOn.mono (closedBall_subset_ball hρ)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory ProbabilityTheory YMFlow
open scoped Matrix
variable {N : ℕ}

/-- The covariance on `Link ℤ × ℕ`: `Γ(e,e')` when the second coordinates agree. -/
def covLN (Γ : Kern) : Link ℤ × ℕ → Link ℤ × ℕ → ℝ :=
  fun s t => if s.2 = t.2 then Γ s.1 t.1 else 0

/-- The positive semidefiniteness hypothesis on a kernel, for families of links. -/
def KernPsd (Γ : Kern) : Prop :=
  (∀ e f, Γ e f = Γ f e) ∧ ∀ (n : ℕ) (g : ℕ → Link ℤ) (c : ℕ → ℝ),
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * Γ (g i) (g j)

theorem covLN_psd {Γ : Kern} (hΓ : KernPsd Γ) (n : ℕ) (g : ℕ → Link ℤ × ℕ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c i * c j * covLN Γ (g i) (g j) := by
  classical
  set B : Finset ℕ := (Finset.range n).image fun i => (g i).2 with hB
  have key : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n,
      c i * c j * covLN Γ (g i) (g j) = ∑ b ∈ B, (if (g i).2 = b then c i else 0) *
        (if (g j).2 = b then c j else 0) * Γ (g i).1 (g j).1 := by
    intro i hi j hj
    unfold covLN
    by_cases h : (g i).2 = (g j).2
    · rw [if_pos h, Finset.sum_eq_single (g i).2]
      · simp [h]
      · intro b _ hb
        simp [Ne.symm hb]
      · intro hb
        exact absurd (Finset.mem_image.2 ⟨i, hi, rfl⟩) hb
    · rw [if_neg h, mul_zero]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : (g i).2 = b
      · have : (g j).2 ≠ b := fun h' => h (hb.trans h'.symm)
        simp [this]
      · simp [hb]
  calc (0 : ℝ) ≤ ∑ b ∈ B, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (if (g i).2 = b then c i else 0) * (if (g j).2 = b then c j else 0) * Γ (g i).1 (g j).1 :=
        Finset.sum_nonneg fun b _ => hΓ.2 n (fun i => (g i).1) (fun i => if (g i).2 = b then c i else 0)
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ b ∈ B,
        (if (g i).2 = b then c i else 0) * (if (g j).2 = b then c j else 0) * Γ (g i).1 (g j).1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [key i hi j hj]

/-- The Lie algebra valued field with the coordinate process `ξ`. -/
def lieField (ξ : Link ℤ × ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → ℝ) : Field ℤ (Lie N) :=
  fun e => ∑ a : LieIdx N, ξ (e, a) ω • lieBasis N a

theorem inner_lieBasis_sum (x : LieIdx N → ℝ) (b : LieIdx N) :
    inner ℝ (lieBasis N b) (∑ a : LieIdx N, x a • lieBasis N a) = x b := by
  rw [inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.1 (lieBasis N).orthonormal]
  simp

theorem coordVec_lieField (ξ : Link ℤ × ℕ → (ℕ → ℝ) → ℝ) (ω : ℕ → ℝ) {l : ℕ} (es : Fin l → Link ℤ) :
    coordVec (lieField (N := N) ξ ω) es =
      (WithLp.toLp 2 fun p : Fin l × LieIdx N => ξ (es p.1, p.2) ω : EuclideanSpace ℝ _) := by
  ext p
  exact inner_lieBasis_sum (fun a => ξ (es p.1, a) ω) p.2

/-- A centred Gaussian field with the covariance `Γ(e,e')δ_{ab}` on `ℕ → ℝ`. -/
theorem exists_lieField {Γ : Kern} (hΓ : KernPsd Γ) :
    ∃ X : (ℕ → ℝ) → Field ℤ (Lie N),
      IsCentredGaussianField (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) X (scalarCov Γ) := by
  classical
  obtain ⟨e⟩ : Nonempty (Link ℤ × ℕ ≃ ℕ) := nonempty_equiv_of_countable
  obtain ⟨ξ, hξm, hξ⟩ := gauss_process e (covLN Γ)
    (fun s t => by unfold covLN; simp only [eq_comm (a := s.2)]; split_ifs <;> simp [hΓ.1 s.1 t.1])
    (fun n g c => covLN_psd hΓ n g c)
  refine ⟨lieField ξ, ?_, fun l es => ?_⟩
  · exact measurable_pi_lambda _ fun e =>
      Finset.measurable_sum _ fun a _ => (hξm _).smul_const _
  · obtain ⟨hpsd, hlaw⟩ := hξ (Fin l × LieIdx N) (fun p => (es p.1, (p.2 : ℕ)))
    have hmat : covMatGen (scalarCov (N := N) Γ) es =
        Matrix.of fun p q : Fin l × LieIdx N => covLN Γ (es p.1, (p.2 : ℕ)) (es q.1, (q.2 : ℕ)) := by
      ext p q
      simp [covMatGen, scalarCov, covLN, Fin.val_inj]
    simp only [coordVec_lieField]
    rw [hmat]
    exact ⟨hpsd, hlaw⟩

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ENNReal NNReal
variable {N : ℕ} {L : ℕ+}

/-- The link of the torus below the link `e + x` of `ℤ⁴`. -/
def tau (L : ℕ+) (x : Pt (Torus L)) (e : Link ℤ) : Link (Torus L) :=
  projLink L (e.1 + liftPt x, e.2)

/-- The field `θ_x per U` of `ℤ⁴`. -/
def W_DerivNorm (L : ℕ+) (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) : Field ℤ (SU N) :=
  translate (liftPt x) (periodic L U)

theorem W_apply (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) (e : Link ℤ) :
    YMFlow.Lib.SUChart.W_DerivNorm L x U e = U (tau L x e) := rfl

theorem norm_derivX_le_toReal {R : Type} [CommRing R] [DecidableEq R] (f : Field R (SU N) → ℝ)
    (X : Finset (Link R)) (V : Field R (SU N)) {i j : ℕ} (hij : i ≤ j) (h : cNorm f X j ≠ ⊤) :
    ‖derivX f X V i‖ ≤ (cNorm f X j).toReal := by
  have := ENNReal.toReal_mono h (YMFlow.Lib.Resolvent.nnnorm_derivX_le_cNorm f X V hij)
  simpa using this

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The inclusion of the Lie algebra in the matrices. -/
def iota (N : ℕ) : Lie N →L[ℝ] Mat N :=
  LinearMap.toContinuousLinearMap
    { toFun := Lie.mat, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem contDiff_expProd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun p : Lie N × Lie N => NormedSpace.exp p.1.mat * NormedSpace.exp p.2.mat) :=
  ((contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst)).mul
    (contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_snd)))

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}

theorem eventually_logSU_expSU : ∀ᶠ A in 𝓝 (0 : Lie N), logSU (expSU A) = A := by
  have hc : Tendsto (fun A : Lie N => A.mat) (𝓝 0) (𝓝 0) := by
    have h := (YMFlow.Lib.SUChart.iota N).continuous.tendsto 0
    rw [map_zero] at h
    exact h
  filter_upwards [hc.eventually eventually_logSeries_exp] with A hA
  show skewPart (logSeries (NormedSpace.exp A.mat)) = A
  rw [hA]
  exact Subtype.ext (skewPart_of_mem A.2)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

/-- The projection `𝔤𝔩(N,ℂ) → 𝔰𝔲(N)` as a continuous real linear map. -/
noncomputable def skewL (N : ℕ) : Mat N →L[ℝ] Lie N :=
  LinearMap.toContinuousLinearMap
    { toFun := skewPart
      map_add' := skewPart_add
      map_smul' := skewPart_smul }

/-- The local logarithm `Mat N → Lie N`. -/
def lg (N : ℕ) (M : Mat N) : Lie N := skewL N (lmat N M)

theorem contDiffAt_lg : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (lg N) 1 :=
  (skewL N).contDiff.contDiffAt.comp (1 : Mat N) contDiffAt_lmat

theorem eventually_expSU_lg : ∀ᶠ M in nhds (1 : Mat N), ∀ h : M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ,
    expSU (lg N M) = ⟨M, h⟩ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Filter.Eventually.of_forall fun M h => Subsingleton.elim _ _
  have t0 : Filter.Tendsto (fun M => lmat N M) (nhds 1) (nhds 0) := by
    have := (continuousAt_lmat (N := N)).tendsto
    rwa [lmat_one] at this
  have e2 : ∀ᶠ M in nhds (1 : Mat N), lmat N (NormedSpace.exp (star (lmat N M))) = star (lmat N M) := by
    have : Filter.Tendsto (fun M => star (lmat N M)) (nhds 1) (nhds 0) := by
      have := ((continuous_star (R := Mat N)).tendsto 0).comp t0
      rwa [star_zero] at this
    exact this.eventually eventually_lmat_exp
  have e3 : ∀ᶠ M in nhds (1 : Mat N), lmat N (NormedSpace.exp (-lmat N M)) = -lmat N M := by
    have : Filter.Tendsto (fun M => -lmat N M) (nhds 1) (nhds 0) := by
      have := t0.neg
      rwa [neg_zero] at this
    exact this.eventually eventually_lmat_exp
  have e4 : ∀ᶠ M in nhds (1 : Mat N), ‖(lmat N M).trace‖ < 2 * Real.pi := by
    have hc : Continuous fun A : Mat N => ‖A.trace‖ :=
      continuous_norm.comp (continuous_id.matrix_trace)
    have : Filter.Tendsto (fun M => ‖(lmat N M).trace‖) (nhds 1) (nhds 0) := by
      have := (hc.tendsto 0).comp t0
      simp only [Matrix.trace_zero, norm_zero] at this
      exact this
    exact this.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_exp_lmat, e2, e3, e4] with M h1 h2 h3 h4 hM
  have hs := star_lmat_eq_neg hM h1 h2 h3
  have ht := trace_lmat_eq_zero hN hM h1 hs h4
  have hmem : lmat N M ∈ lieSub N := ⟨hs, ht⟩
  apply Subtype.ext
  show NormedSpace.exp (lg N M).mat = M
  have : (lg N M).mat = lmat N M := skewPart_of_mem hmem
  rw [this, h1]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius
open YMFlow
variable {N : ℕ}

theorem skewL_of_mem {X : Mat N} (h : X ∈ lieSub N) : (skewL N X).mat = X := skewPart_of_mem h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem skewL_apply_Mixed (X : Mat N) : skewL N X = skewPart X := rfl

theorem skewL_matL (X : Lie N) : skewL N (YMFlow.Lib.SUChart.iota N X) = X :=
  lie_ext (skewPart_of_mem X.2)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}

/-- `M ↦ N⁻¹ Re tr M`, a continuous real linear functional. -/
noncomputable def trL (N : ℕ) : Mat N →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M.trace).re / N
      map_add' := fun _ _ => by simp [add_div]
      map_smul' := fun r M => by simp [Matrix.trace_smul, mul_div_assoc] }

theorem trL_apply (M : Mat N) : trL N M = (M.trace).re / N := rfl

/-- `ρ(exp(Y) W)` as a function of `Y` for an arbitrary matrix `W`. -/
noncomputable def rrM (N : ℕ) (M : Mat N) (Y : Lie N) : ℝ :=
  1 - trL N (NormedSpace.exp (YMFlow.Lib.SUChart.iota N Y) * M)

theorem rho_expSU_mul (W : SU N) (Y : Lie N) : rho (expSU Y * W) = rrM N (W : Mat N) Y := by
  simp only [rho, rrM, trL_apply]
  rfl

theorem contDiff_rrM : ContDiff ℝ ∞ (fun p : Lie N × Mat N => rrM N p.2 p.1) := by
  have h1 : ContDiff ℝ ∞ (fun p : Lie N × Mat N => NormedSpace.exp (YMFlow.Lib.SUChart.iota N p.1)) :=
    contDiff_exp_mat.comp ((YMFlow.Lib.SUChart.iota N).contDiff.comp contDiff_fst)
  exact contDiff_const.sub ((trL N).contDiff.comp (h1.mul contDiff_snd))

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem iota_apply (X : Lie N) : iota N X = X.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem contDiff_PM {k : ℕ} {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : (Fin k → Lie N) × (Fin k → ℝ) => PM p.1 p.2) := by
  have h := contDiff_listProd (n := n) (A := Mat N) (ι := Fin k)
    (E := (Fin k → Lie N) × (Fin k → ℝ))
    (fun i p => NormedSpace.exp (p.2 (Fin.rev i) • (YMFlow.Lib.SUChart.iota N (p.1 (Fin.rev i))))) (fun i => by
      have hs : ContDiff ℝ n (fun p : (Fin k → Lie N) × (Fin k → ℝ) =>
          p.2 (Fin.rev i) • (YMFlow.Lib.SUChart.iota N (p.1 (Fin.rev i)))) :=
        ContDiff.smul ((contDiff_apply ℝ ℝ (Fin.rev i)).comp contDiff_snd)
          ((YMFlow.Lib.SUChart.iota N).contDiff.comp ((contDiff_apply ℝ (Lie N) (Fin.rev i)).comp contDiff_fst))
      exact contDiff_exp_mat.comp hs)
    (List.finRange k)
  have e : (fun p : (Fin k → Lie N) × (Fin k → ℝ) => PM p.1 p.2) = fun x =>
      ((List.finRange k).map fun i =>
        NormedSpace.exp (x.2 (Fin.rev i) • (YMFlow.Lib.SUChart.iota N (x.1 (Fin.rev i))))).prod := by
    funext p; simp [PM, List.ofFn_eq_map, YMFlow.Lib.SUChart.iota_apply]; rfl
  rw [e]
  exact h

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem exists_proj (N : ℕ) : ∃ π : Mat N →L[ℝ] Lie N, ∀ X, π (iota N X) = X := by
  have hinj : LinearMap.ker (iota N : Lie N →ₗ[ℝ] Mat N) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro X Y h
    exact Subtype.ext h
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (iota N : Lie N →ₗ[ℝ] Mat N) hinj
  refine ⟨LinearMap.toContinuousLinearMap g, fun X => ?_⟩
  exact LinearMap.congr_fun hg X

/-- The data of the exponential chart, before the density. -/
structure Pre (N : ℕ) where
  r : ℝ
  r_pos : 0 < r
  T : Set (Mat N)
  T_open : IsOpen T
  inv : Mat N → Lie N
  inv_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) inv T
  mem_T : ∀ X : Lie N, ‖X‖ < r → ((expSU X : SU N) : Mat N) ∈ T
  inv_exp : ∀ X : Lie N, ‖X‖ < r → inv (expSU X : SU N) = X
  exists_exp : ∀ U : SU N, (U : Mat N) ∈ T → ∃ X : Lie N, ‖X‖ < r ∧ expSU X = U

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow
variable {N : ℕ} {b : ℕ} {Lc Lf : ℕ+}

theorem inner_fieldOfCoord (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) (e : Link (Torus Lf))
    (a : LieIdx N) : inner ℝ (lieBasis N a) (fieldOfCoord x e) = x (e, a) := by
  classical
  unfold fieldOfCoord
  rw [inner_sum]
  simp_rw [inner_smul_right]
  simp [(lieBasis N).inner_eq_ite, Finset.sum_ite_eq]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Matrix
open scoped ComplexOrder

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow Matrix

/-- `(h*h)⁻¹ h* v`, the coefficient of `h` in `P_h v`. -/
def gcoef (k : Dir → ℝ) (v : Dir → ℂ) : ℂ := ((hsq k : ℂ)⁻¹) * (star (hvec k) ⬝ᵥ v)

theorem normSq_hvec_le (k : Dir → ℝ) (i : Dir) : Complex.normSq (hvec k i) ≤ hsq k :=
  Finset.single_le_sum (f := fun i => Complex.normSq (hvec k i)) (fun _ _ => Complex.normSq_nonneg _)
    (Finset.mem_univ i)

theorem hvec_eq_zero_of_hsq {k : Dir → ℝ} (h : hsq k = 0) : hvec k = 0 := by
  funext i
  have := normSq_hvec_le k i
  rw [h] at this
  exact Complex.normSq_eq_zero.1 (le_antisymm this (Complex.normSq_nonneg _))

theorem piK_apply (k : Dir → ℝ) (v : Dir → ℂ) (i : Dir) :
    (piK k *ᵥ v) i = v i - hvec k i * gcoef k v := by
  unfold piK piOf projOf gcoef
  rw [YMFlow.Lib.Misc.hsq_dot]
  simp only [sub_mulVec, one_mulVec, Pi.sub_apply, smul_mulVec, vecMulVec_mulVec, Pi.smul_apply,
    smul_eq_mul]
  simp only [op_smul_eq_smul, smul_eq_mul]
  ring

theorem star_hvec_dot_piK (k : Dir → ℝ) (v : Dir → ℂ) : star (hvec k) ⬝ᵥ (piK k *ᵥ v) = 0 := by
  by_cases h : hsq k = 0
  · have := hvec_eq_zero_of_hsq h
    simp [this]
  · have h' : (hsq k : ℂ) ≠ 0 := by exact_mod_cast h
    have : star (hvec k) ⬝ᵥ (piK k *ᵥ v) =
        star (hvec k) ⬝ᵥ v - (star (hvec k) ⬝ᵥ hvec k) * gcoef k v := by
      unfold dotProduct
      simp only [piK_apply, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [this, YMFlow.Lib.Misc.hsq_dot]
    unfold gcoef
    field_simp
    ring

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}
variable {c₁ : ℝ} {L : Mat N → Mat N}

theorem subsingleton_lie (hN : N < 2) : Subsingleton (Lie N) := by
  refine ⟨fun X Y => lie_ext ?_⟩
  have key : ∀ Z : Lie N, Z.mat = 0 := fun Z => by
    interval_cases N
    · ext i; exact i.elim0
    · have ht : Z.mat.trace = 0 := (Z : ↥(lieSub 1)).2.2
      ext i j
      have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      subst hi hj
      simpa [Matrix.trace] using ht
  rw [key X, key Y]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem lg_one : lg N 1 = 0 := by
  unfold lg; rw [lmat_one]; exact map_zero _

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped Matrix.Norms.Frobenius ContDiff
open YMFlow
variable {N : ℕ}

theorem exp_mul_neg (c : Lie N) :
    NormedSpace.exp (YMFlow.Lib.SUChart.iota N c) * NormedSpace.exp (YMFlow.Lib.SUChart.iota N (-c)) = 1 := by
  rw [map_neg]
  refine (NormedSpace.exp_add_of_commute
    (Commute.neg_right (Commute.refl (YMFlow.Lib.SUChart.iota N c)))).symm.trans ?_
  rw [add_neg_cancel]
  exact NormedSpace.exp_zero

theorem expSU_mul_neg (c : Lie N) : expSU c * expSU (-c) = 1 :=
  Subtype.ext (exp_mul_neg c)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}

/-- A skew-Hermitian matrix is `W diag(iλ) W⁻¹` (the spectral theorem for `-iA`). -/
theorem lie_cd (A : Lie N) : ∃ W ∈ unitary (Matrix (Fin N) (Fin N) ℂ), ∃ l : Fin N → ℝ,
    A.mat = cd W (fun j => (l j : ℂ) * Complex.I) := by
  have hs : star A.mat = -A.mat := (A : ↥(lieSub N)).2.1
  have hherm : ((-Complex.I) • A.mat).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, hs]
    simp
  have h := hherm.spectral_theorem
  refine ⟨hherm.eigenvectorUnitary, hherm.eigenvectorUnitary.2, hherm.eigenvalues, ?_⟩
  rw [Unitary.conjStarAlgAut_apply] at h
  have h2 : A.mat = Complex.I • ((-Complex.I) • A.mat) := by
    rw [smul_smul]; simp
  rw [cd_def]
  calc A.mat = Complex.I • ((-Complex.I) • A.mat) := h2
    _ = Complex.I • (↑hherm.eigenvectorUnitary * diagonal (RCLike.ofReal ∘ hherm.eigenvalues) *
        star ↑hherm.eigenvectorUnitary) := congrArg _ h
    _ = _ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diag_smul]
      congr 3
      ext j
      simp [mul_comm]

theorem absSU_sq_cd (hN : 0 < N) {V : SU N} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) {θ : Fin N → ℝ}
    (h : mat V = cd W (fun j => Complex.exp (θ j * Complex.I))) :
    absSU V ^ 2 = (∑ j, (2 - 2 * Real.cos (θ j))) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [absSU_sq hN, h, cd_trace hW, Complex.re_sum]
  simp only [Complex.exp_ofReal_mul_I_re, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp
  field_simp

theorem mat_expSU (A : Lie N) : mat (expSU A) = NormedSpace.exp A.mat := rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open scoped ContDiff
open YMFlow
variable {N : ℕ} {ε : ℝ} {K : Construction N ε}
variable {R : Type} [Fintype (Link R)] [DecidableEq R]

/-- The restriction of a field to all links. -/
def restrF (A : Field R (Lie N)) : ↥(Finset.univ : Finset (Link R)) → Lie N := fun e => A e.1

theorem extendZero_restrF (A : Field R (Lie N)) :
    extendZero (Finset.univ : Finset (Link R)) (restrF A) = A := by
  funext e
  simp [extendZero, restrF]

/-- `IsCk k f univ` gives `C^k` of `A ↦ f(exp(A)U)` on all fields near `0`. -/
theorem contDiffAt_chartF {k : WithTop ℕ∞} {f : Field R (SU N) → ℝ}
    (hf : IsCk k f Finset.univ) (U : Field R (SU N)) :
    ContDiffAt ℝ k (fun A : Field R (Lie N) => f (expMul A U)) 0 := by
  have h := hf U
  have h2 : ContDiffAt ℝ k (chart f Finset.univ U) (restrF (0 : Field R (Lie N))) := by
    have : restrF (0 : Field R (Lie N)) = 0 := rfl
    rw [this]; exact h
  have hr : ContDiff ℝ k (restrF : Field R (Lie N) → (↥(Finset.univ : Finset (Link R)) → Lie N)) :=
    contDiff_pi.2 fun e => contDiff_apply ℝ (Lie N) e.1
  have h3 := h2.comp (0 : Field R (Lie N)) hr.contDiffAt
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun A => ?_)
  simp only [Function.comp, chart, extendZero_restrF]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory Metric Set
variable {N : ℕ}

theorem measurePreserving_uncurry (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => (volume : Measure ℝ))
      (Measure.pi fun _ : ι × κ => (volume : Measure ℝ)) := by
  refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
  refine (Measure.pi_eq (μ := fun _ : ι × κ => (volume : Measure ℝ)) fun s hs => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.curry ι κ ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
  have : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' (univ.pi s) =
      univ.pi fun i => univ.pi fun j => s (i, j) := by
    ext x
    simp [MeasurableEquiv.coe_curry_symm]
  rw [this, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  rw [← Finset.univ_product_univ, Finset.prod_product]

theorem measurePreserving_curry (ι κ : Type) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ)
      (Measure.pi fun _ : ι × κ => (volume : Measure ℝ))
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => (volume : Measure ℝ)) := by
  simpa using (measurePreserving_uncurry ι κ).symm

/-- The orthonormal coordinates of `ι → 𝔰𝔲(N)`. -/
def coordE (ι : Type) [Fintype ι] (N : ℕ) : EuclideanSpace ℝ (ι × LieIdx N) ≃ᵐ (ι → Lie N) :=
  (MeasurableEquiv.toLp 2 (ι × LieIdx N → ℝ)).symm.trans
    ((MeasurableEquiv.curry ι (LieIdx N) ℝ).trans
      (MeasurableEquiv.piCongrRight fun _ =>
        (MeasurableEquiv.toLp 2 (LieIdx N → ℝ)).trans (lieBasis N).measurableEquiv.symm))

theorem coordE_apply {ι : Type} [Fintype ι] (y : EuclideanSpace ℝ (ι × LieIdx N)) (i : ι) :
    coordE ι N y i = ∑ a, y (i, a) • lieBasis N a := by
  change (lieBasis N).repr.symm (WithLp.toLp 2 (fun a => y (i, a))) = _
  rw [← OrthonormalBasis.sum_repr_symm]

theorem measurePreserving_coordE (ι : Type) [Fintype ι] :
    MeasurePreserving (coordE ι N) volume (Measure.pi fun _ : ι => (volume : Measure (Lie N))) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι × LieIdx N)
  have h2 := measurePreserving_curry ι (LieIdx N)
  have h3 : MeasurePreserving (fun (x : ι → LieIdx N → ℝ) i =>
      ((MeasurableEquiv.toLp 2 (LieIdx N → ℝ)).trans (lieBasis N).measurableEquiv.symm) (x i))
      (Measure.pi fun _ : ι => Measure.pi fun _ : LieIdx N => (volume : Measure ℝ))
      (Measure.pi fun _ : ι => (volume : Measure (Lie N))) := by
    refine measurePreserving_pi _ _ fun _ => ?_
    exact (lieBasis N).measurePreserving_measurableEquiv.symm.comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (LieIdx N)).symm
  exact h3.comp (h2.comp h1)

/-- The product of the measures `g(x) dμ`. -/
theorem pi_withDensity_ofReal {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] (g : α → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g μ) :
    Measure.pi (fun _ : ι => μ.withDensity fun x => ENNReal.ofReal (g x)) =
      (Measure.pi fun _ : ι => μ).withDensity fun x => ∏ i, ENNReal.ofReal (g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity fun x => ENNReal.ofReal (g x)) fun s hs => ?_
  have hprod : Measurable fun x : ι → α => ∏ i, ENNReal.ofReal (g (x i)) :=
    Finset.measurable_prod _ fun i _ => ENNReal.measurable_ofReal.comp (hg.comp (measurable_pi_apply i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : ι → α, (univ.pi s).indicator (fun x => ∏ i, ENNReal.ofReal (g (x i))) x =
      ENNReal.ofReal (∏ i, (s i).indicator g (x i)) := by
    intro x
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ => indicator_nonneg (fun y _ => hg0 y) _]
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => by rw [indicator_of_mem (hx i (mem_univ i))]
    · rw [indicator_of_notMem hx]
      simp only [mem_pi, mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [indicator_of_notMem hi, ENNReal.ofReal_zero])).symm
  simp_rw [hind]
  have hint : ∀ i, Integrable ((s i).indicator g) μ := fun i => hgi.indicator (hs i)
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (μ := fun _ => μ) hint)
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      indicator_nonneg (fun y _ => hg0 y) _),
    integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun i => (s i).indicator g),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun y => indicator_nonneg
      (fun y _ => hg0 y) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint i) (Filter.Eventually.of_forall fun y =>
      indicator_nonneg (fun y _ => hg0 y) _), withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i)]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s i
  · rw [indicator_of_mem hy, indicator_of_mem hy]
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, ENNReal.ofReal_zero]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open YMFlow

theorem act_zero (K : Kern) : K.act (0 : Field ℤ ℝ) = 0 := by
  funext e; simp [act_def]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace Filter Topology
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} (P : Pre N)

theorem expSU_neg_mul (Y : Lie N) : expSU (-Y) * expSU Y = 1 :=
  Subtype.ext (exp_neg_mul_exp (iota N Y))

theorem expSU_inv_F2_5 (Y : Lie N) : (expSU Y)⁻¹ = expSU (-Y) :=
  inv_eq_of_mul_eq_one_left (expSU_neg_mul Y)

theorem coe_expSU (Y : Lie N) : ((expSU Y : SU N) : Mat N) = NormedSpace.exp (iota N Y) := rfl

/-- The matrix lies in the domain `T` of the chart. -/
def InT (U : SU N) : Prop := (U : Mat N) ∈ P.T

theorem inv_exp' {U : SU N} (h : InT P U) : ‖P.inv U‖ < P.r ∧ expSU (P.inv U) = U := by
  obtain ⟨X, hX, rfl⟩ := P.exists_exp U h
  rw [P.inv_exp X hX]
  exact ⟨hX, rfl⟩

/-- `Y ↦ inv (g⁻¹ exp Y)`. -/
def Rmap (g : SU N) (Y : Lie N) : Lie N := P.inv ((g⁻¹ * expSU Y : SU N) : Mat N)

theorem rmap_spec {g : SU N} {Y : Lie N} (h : InT P (g⁻¹ * expSU Y)) :
    ‖Rmap P g Y‖ < P.r ∧ expSU (Rmap P g Y) = g⁻¹ * expSU Y :=
  inv_exp' P h

theorem det_comp_eq (A B : Lie N →L[ℝ] Lie N) : (A.comp B).det = A.det * B.det := by
  have : ((A.comp B : Lie N →L[ℝ] Lie N) : Lie N →ₗ[ℝ] Lie N) =
      (A : Lie N →ₗ[ℝ] Lie N) ∘ₗ (B : Lie N →ₗ[ℝ] Lie N) := rfl
  show LinearMap.det ((A.comp B : Lie N →L[ℝ] Lie N) : Lie N →ₗ[ℝ] Lie N) = _
  rw [this, LinearMap.det_comp]

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
open scoped Matrix
open YMFlow
variable {N : ℕ}

theorem lie_star (B : Lie N) : star B.mat = -B.mat := (B : ↥(lieSub N)).2.1

theorem lie_norm_sq_F2_6 (B : Lie N) : ‖B‖ ^ 2 = -((B.mat * B.mat).trace).re / N := by
  have := real_inner_self_eq_norm_sq B
  rw [← this]
  rfl

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
open scoped Matrix.Norms.Frobenius
variable {N : ℕ}

theorem lie_norm_sq_frob (A : Lie N) : ‖A‖ ^ 2 = ‖A.mat‖ ^ 2 / N := by
  rw [YMFlow.Lib.SUChart.lie_norm_sq_F2_6, YMFlow.Lib.Misc.frob_sq]
  have hs : star A.mat = -A.mat := (A : ↥(lieSub N)).2.1
  rw [Matrix.star_eq_conjTranspose] at hs
  rw [hs, Matrix.neg_mul, Matrix.trace_neg]
  simp

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open Matrix
variable {N : ℕ}

theorem lie_norm_sq_cd {A : Lie N} {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W ∈ unitary (Matrix (Fin N) (Fin N) ℂ)) {l : Fin N → ℝ}
    (h : A.mat = cd W (fun j => (l j : ℂ) * Complex.I)) :
    ‖A‖ ^ 2 = (∑ j, l j ^ 2) / N := by
  rw [YMFlow.Lib.SUChart.lie_norm_sq_F2_6, h, cd_mul hW, cd_trace hW, Complex.re_sum]
  simp only [Pi.mul_apply]
  have : ∀ j, (((l j : ℂ) * Complex.I) * ((l j : ℂ) * Complex.I)).re = -(l j ^ 2) := by
    intro j
    simp [sq]
  simp only [this, Finset.sum_neg_distrib, neg_neg]

/-- `|exp A| ≤ ‖A‖`. -/
theorem absSU_expSU_le (hN : 0 < N) (A : Lie N) : absSU (expSU A) ≤ ‖A‖ := by
  obtain ⟨W, hW, l, h⟩ := lie_cd A
  have h1 : mat (expSU A) = cd W (fun j => Complex.exp (l j * Complex.I)) := by
    rw [mat_expSU, h, cd_exp hW]
    congr
    ext j
    simp [Complex.exp_eq_exp_ℂ]
  have h2 := absSU_sq_cd hN hW h1
  have h3 := lie_norm_sq_cd hW h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnn : 0 ≤ absSU (expSU A) := Real.sqrt_nonneg _
  refine (sq_le_sq₀ hnn (norm_nonneg _)).mp ?_
  rw [h2, h3]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => ?_) hN'.le
  have := Real.one_sub_sq_div_two_le_cos (x := l j)
  linarith

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open NormedSpace
open scoped Matrix.Norms.Frobenius
open scoped Matrix
open YMFlow
variable {N : ℕ}

theorem frob_lie (B : Lie N) : ‖B.mat‖ = Real.sqrt N * ‖B‖ := by
  have h1 : ‖B.mat‖ ^ 2 = -((B.mat * B.mat).trace).re := by
    rw [YMFlow.Lib.Misc.frob_sq, show B.matᴴ = star B.mat from rfl, lie_star, Matrix.neg_mul, Matrix.trace_neg]
    simp
  have h2 : (Real.sqrt N * ‖B‖) ^ 2 = -((B.mat * B.mat).trace).re := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), YMFlow.Lib.SUChart.lie_norm_sq_F2_6]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      simp [Matrix.trace]
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans h2.symm)

end YMFlow.Lib.SUChart

namespace YMFlow.Lib.SUChart

open MeasureTheory YMFlow
open scoped ENNReal
variable {N : ℕ}

theorem lie_unit (hN : 2 ≤ N) : ∃ X : Lie N, ‖X‖ = 1 := by
  classical
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.single i0 i1 1 - Matrix.single i1 i0 1
  have hM : M ∈ lieSub N := by
    refine ⟨?_, ?_⟩
    · show star M = -M
      simp [M, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single]
    · show M.trace = 0
      rw [Matrix.trace_sub, Matrix.trace_single_eq_of_ne i0 i1 (1 : ℂ) h01,
      Matrix.trace_single_eq_of_ne i1 i0 (1 : ℂ) h01.symm, sub_zero]
  let X : Lie N := (⟨M, hM⟩ : ↥(lieSub N))
  have hX : X ≠ 0 := by
    intro h
    have h2 : (M i0 i1) = 0 := by
      have := congrArg (fun X : Lie N => X.mat i0 i1) h
      exact this
    have h3 : (M i0 i1) = 1 := by simp [M, h01]
    rw [h3] at h2
    exact one_ne_zero h2
  exact ⟨(‖X‖⁻¹ : ℝ) • X, norm_smul_inv_norm hX⟩

end YMFlow.Lib.SUChart
