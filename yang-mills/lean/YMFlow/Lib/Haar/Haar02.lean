module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M2.Statements.Contraction
public import YMFlow.M2.Statements.Linear
public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.Haar.Haar01
public import YMFlow.Lib.SUChart.SUChart01

/-!
# YMFlow.Lib.Haar.Haar02

Library subject `Haar`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.Smoothing.Law`
- `YMFlow.M2.Proofs.HSForm.Calc`
- `YMFlow.M2.Proofs.HSForm.Frame`
- `YMFlow.M2.Proofs.HSForm.Haar`
- `YMFlow.M2.Proofs.HSForm.Fields`
- `YMFlow.M2.Proofs.Smoothing.Expect`
- `YMFlow.M2.Proofs.HSForm.Bochner`
- `YMFlow.M2.Proofs.HSForm.Law`
- `YMFlow.M2.Proofs.Actions.Lin`
- `YMFlow.M2.Proofs.HSForm.BochnerInt`
- `YMFlow.M2.Proofs.HSForm.Conv`
- `YMFlow.M2.Proofs.HSForm.Poly`
- `YMFlow.M2.Proofs.HSForm.PartF`
- `YMFlow.M2.Proofs.HSForm.Lap`
- `YMFlow.M2.Proofs.HSForm.Poinc`
- `YMFlow.M2.Proofs.HSForm.Proj`
- `YMFlow.M2.Proofs.Output.LapInt`
- `YMFlow.M2.Proofs.HSForm.Hodge`
- `YMFlow.M2.Proofs.HSForm.Chart`
- `YMFlow.M2.Proofs.CovOps.QLog`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- The coordinates `⟨t_a, X_e⟩` of a field on the links `e` of `S`. -/
def coordOn (S : Finset (Link ℤ)) (X : Field ℤ (Lie N)) : EuclideanSpace ℝ (S × LieIdx N) :=
  WithLp.toLp 2 fun p => ⟪lieBasis N p.2, X p.1.1⟫

theorem measurable_coordOn (S : Finset (Link ℤ)) : Measurable (coordOn (N := N) S) := by
  refine (MeasurableEquiv.toLp 2 _).measurable.comp ?_
  refine measurable_pi_lambda _ fun p => ?_
  exact (continuous_const.inner continuous_id).measurable.comp (measurable_pi_apply p.1.1)

theorem fieldOnCoord_coordOn (S : Finset (Link ℤ)) (X : Field ℤ (Lie N)) {f : Link ℤ} (hf : f ∈ S) :
    fieldOnCoord S (coordOn S X) f = X f := by
  simp only [fieldOnCoord, dif_pos hf, coordOn]
  exact (lieBasis N).sum_repr' (X f)

theorem fieldOnCoord_of_notMem (S : Finset (Link ℤ)) (x : EuclideanSpace ℝ (S × LieIdx N))
    {f : Link ℤ} (hf : f ∉ S) : fieldOnCoord S x f = 0 := by
  simp [fieldOnCoord, hf]

theorem fieldOnCoord_add (S : Finset (Link ℤ)) (x y : EuclideanSpace ℝ (S × LieIdx N)) :
    fieldOnCoord S (x + y) = fieldOnCoord S x + fieldOnCoord S y := by
  funext f
  by_cases hf : f ∈ S <;> simp [fieldOnCoord, hf, add_smul, Finset.sum_add_distrib]

theorem continuous_fieldOnCoord (S : Finset (Link ℤ)) : Continuous (fieldOnCoord (N := N) S) := by
  refine continuous_pi fun f => ?_
  by_cases hf : f ∈ S
  · simp only [fieldOnCoord, dif_pos hf]
    exact continuous_finsetSum _ fun a _ =>
      ((PiLp.continuous_apply 2 _ _).smul continuous_const)
  · simp only [fieldOnCoord, dif_neg hf]
    exact continuous_const

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

theorem measurable_coordVec' {l : ℕ} (hZ : Measurable Z) (es : Fin l → Link ℤ) :
    Measurable fun ω => coordVec (Z ω) es := by
  refine (MeasurableEquiv.toLp 2 (Fin l × LieIdx N → ℝ)).measurable.comp ?_
  refine measurable_pi_lambda _ fun p => ?_
  exact (continuous_const.inner continuous_id).measurable.comp ((measurable_pi_apply (es p.1)).comp hZ)

/-- The coordinates of `Z` on `S` have the law `N(0, covMatOn Γ S)`, which is positive semidefinite. -/
theorem map_coordOn (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (S : Finset (Link ℤ)) :
    (covMatOn (N := N) Γ S).PosSemidef ∧
      P.map (fun ω => coordOn S (Z ω)) = multivariateGaussian 0 (covMatOn Γ S) := by
  classical
  set σ : Fin S.card ≃ S := S.equivFin.symm
  set es : Fin S.card → Link ℤ := fun i => (σ i).1
  set τ : Fin S.card × LieIdx N ≃ S × LieIdx N := σ.prodCongr (Equiv.refl _)
  obtain ⟨hpsd, hmap⟩ := hZ.2 S.card es
  have hsub : covMatOn (N := N) Γ S = (covMatGen (scalarCov Γ) es).submatrix τ.symm τ.symm := by
    ext ⟨s, a⟩ ⟨s', b⟩
    simp [covMatOn, covMatGen, scalarCov, τ, es, σ]
  have hpsd' : (covMatOn (N := N) Γ S).PosSemidef := hsub ▸ hpsd.submatrix _
  refine ⟨hpsd', ?_⟩
  set L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ τ
  have hcoord : (fun ω => coordOn S (Z ω)) = L ∘ fun ω => coordVec (Z ω) es := by
    funext ω
    ext ⟨s, a⟩
    simp [coordOn, coordVec, L, τ, es, σ]
  rw [hcoord, ← Measure.map_map L.continuous.measurable (measurable_coordVec' hZ.1 es), hmap]
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply, integral_map L.continuous.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hpsd']
  have hin : ∀ x, ⟪L x, t⟫ = ⟪x, L.symm t⟫ := fun x => by
    rw [← L.inner_map_map, L.apply_symm_apply]
  simp_rw [hin, ← charFun_apply, charFun_multivariateGaussian hpsd]
  congr 3
  · simp
  · have hL : WithLp.ofLp (L.symm t) = WithLp.ofLp t ∘ τ := by funext q; simp [L]
    rw [hsub, submatrix_mulVec_equiv, dotProduct_comp_equiv_symm, hL, Equiv.symm_symm]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The ambient space with its standard (sup) norm, on which `fderiv` has the usual instances. -/
abbrev Amb (ι : Type) (N : ℕ) := ι → Fin N → Fin N → ℂ

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar.IsSmooth

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem differentiableAt {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) :
    DifferentiableAt ℝ (fun a : ι → Lie N => F (HS.expMul a U)) 0 :=
  (hF U).differentiableAt (by simp)

end YMFlow.Lib.Haar.IsSmooth

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- `R_v F(U)` is the derivative of `φ(a) = F(e^a U)` at `0` in the direction `v`. -/
theorem hasDerivAt_vDeriv {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v : ι → Lie N) :
    HasDerivAt (fun t : ℝ => F (HS.expMul (t • v) U))
      (fderiv ℝ (fun a : ι → Lie N => F (HS.expMul a U)) 0 v) 0 := by
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  exact (IsSmooth.differentiableAt hF U).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)

omit [DecidableEq ι] in
theorem vDeriv_eq_fderiv {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v : ι → Lie N) :
    HS.vDeriv F U v = fderiv ℝ (fun a : ι → Lie N => F (HS.expMul a U)) 0 v :=
  (hasDerivAt_vDeriv hF U v).deriv

omit [DecidableEq ι] in
theorem vDeriv_add_dir {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v w : ι → Lie N) : HS.vDeriv F U (v + w) = HS.vDeriv F U v + HS.vDeriv F U w := by
  simp only [vDeriv_eq_fderiv hF, map_add]

omit [DecidableEq ι] in
theorem vDeriv_smul_dir {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (c : ℝ) (v : ι → Lie N) : HS.vDeriv F U (c • v) = c * HS.vDeriv F U v := by
  simp only [vDeriv_eq_fderiv hF, map_smul, smul_eq_mul]

omit [DecidableEq ι] in
theorem vDeriv_sum_dir {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    {α : Type*} (s : Finset α) (v : α → ι → Lie N) :
    HS.vDeriv F U (∑ i ∈ s, v i) = ∑ i ∈ s, HS.vDeriv F U (v i) := by
  simp only [vDeriv_eq_fderiv hF, map_sum]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

/-- The fixed orthonormal basis of the Lie algebra. -/
abbrev bs (N : ℕ) : OrthonormalBasis (LieIdx N) ℝ (Lie N) := lieBasis N

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

instance haarSU_leftInv : (haarSU N).IsMulLeftInvariant := by
  unfold haarSU; infer_instance

instance haar_prob : IsProbabilityMeasure (HS.haar ι N) := by
  unfold HS.haar; infer_instance

/-- `U ↦ e^{v}U` preserves the product Haar measure. -/
theorem measurePreserving_expMul (v : ι → Lie N) :
    MeasurePreserving (fun U => HS.expMul v U) (HS.haar ι N) (HS.haar ι N) := by
  have h : ∀ e, MeasurePreserving (fun g : SU N => expSU (v e) * g) (haarSU N) (haarSU N) :=
    fun e => measurePreserving_mul_left (haarSU N) (expSU (v e))
  exact measurePreserving_pi (fun _ => haarSU N) (fun _ => haarSU N) h

omit [Fintype ι] in
theorem continuous_expMul_right (v : ι → Lie N) : Continuous (fun U => HS.expMul v U) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem integral_expMul (v : ι → Lie N) {f : (ι → SU N) → ℝ}
    (hf : AEStronglyMeasurable f (HS.haar ι N)) :
    ∫ U, f (HS.expMul v U) ∂HS.haar ι N = ∫ U, f U ∂HS.haar ι N := by
  have hm := measurePreserving_expMul (N := N) (ι := ι) v
  rw [← integral_map hm.measurable.aemeasurable (by rwa [hm.map_eq]), hm.map_eq]

omit [Fintype ι] in
theorem exists_bound {f : (ι → SU N) → ℝ} (hf : Continuous f) : ∃ C, ∀ U, |f U| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact ⟨C, fun U => by simpa using hC (f U) ⟨U, trivial, rfl⟩⟩

theorem integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : (ι → SU N) → E}
    (hf : Continuous f) (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun U => hC (f U) ⟨U, trivial, rfl⟩)

theorem isSmooth_const (c : ℝ) : HS.IsSmooth (fun _ : ι → SU N => c) := fun _ => contDiffAt_const

theorem isSmooth_add {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G) :
    HS.IsSmooth (fun U => F U + G U) := fun U => (hF U).add (hG U)

theorem isSmooth_sub {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G) :
    HS.IsSmooth (fun U => F U - G U) := fun U => (hF U).sub (hG U)

theorem isSmooth_mul {F G : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (hG : HS.IsSmooth G) :
    HS.IsSmooth (fun U => F U * G U) := fun U => (hF U).mul (hG U)

theorem isSmooth_neg {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) :
    HS.IsSmooth (fun U => -F U) := fun U => (hF U).neg

theorem isSmooth_sum {α : Type*} (s : Finset α) {F : α → (ι → SU N) → ℝ}
    (hF : ∀ i ∈ s, HS.IsSmooth (F i)) : HS.IsSmooth (fun U => ∑ i ∈ s, F i U) := fun U =>
  ContDiffAt.sum fun i hi => hF i hi U

theorem isSmooth_comp {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) : HS.IsSmooth (fun U => g (F U)) := fun U =>
  hg.contDiffAt.comp (0 : ι → Lie N) (hF U)

omit [Fintype ι] in
theorem vDeriv_const (c : ℝ) (U : ι → SU N) (v : ι → Lie N) :
    HS.vDeriv (fun _ : ι → SU N => c) U v = 0 := by
  simp [HS.vDeriv]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The component `x^a = ⟪x_e, A⟫` of a vector `x` at `a = (e, A)`. -/
def cmp (x : ι → Lie N) (a : HS.VecIdx ι N) : ℝ := inner ℝ (x a.1) (bs N a.2)

omit [Fintype ι] [DecidableEq ι] in
theorem cmp_add (x y : ι → Lie N) (a : HS.VecIdx ι N) : cmp (x + y) a = cmp x a + cmp y a := by
  simp [cmp, inner_add_left]

omit [Fintype ι] [DecidableEq ι] in
theorem cmp_sub (x y : ι → Lie N) (a : HS.VecIdx ι N) : cmp (x - y) a = cmp x a - cmp y a := by
  simp [cmp, inner_sub_left]

omit [Fintype ι] [DecidableEq ι] in
theorem cmp_smul (c : ℝ) (x : ι → Lie N) (a : HS.VecIdx ι N) : cmp (c • x) a = c * cmp x a := by
  simp [cmp, inner_smul_left]

omit [Fintype ι] [DecidableEq ι] in
theorem cmp_zero (a : HS.VecIdx ι N) : cmp (0 : ι → Lie N) a = 0 := by simp [cmp]

omit [Fintype ι] in
theorem cmp_basisAt (a b : HS.VecIdx ι N) : cmp (HS.basisAt a) b = if a = b then 1 else 0 := by
  simp only [cmp, HS.basisAt]
  by_cases h1 : a.1 = b.1
  · rw [h1, Pi.single_eq_same, (bs N).inner_eq_ite]
    by_cases h2 : a.2 = b.2
    · simp [Prod.ext h1 h2]
    · simp only [h2, if_false]
      rw [if_neg]; intro h; exact h2 (congrArg Prod.snd h)
  · rw [Pi.single_eq_of_ne (Ne.symm h1), inner_zero_left, if_neg]
    intro h; exact h1 (congrArg Prod.fst h)

omit [Fintype ι] [DecidableEq ι] in
theorem recon_link (x : ι → Lie N) (e : ι) : ∑ A, cmp x (e, A) • bs N A = x e := by
  conv_rhs => rw [← (bs N).sum_repr' (x e)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [cmp, real_inner_comm]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_sq_link (x : ι → Lie N) (e : ι) : ∑ A, cmp x (e, A) ^ 2 = ‖x e‖ ^ 2 :=
  (bs N).sum_sq_inner_left (x e)

omit [DecidableEq ι] in
theorem vNormSq_eq (x : ι → Lie N) : HS.vNormSq x = ∑ a : HS.VecIdx ι N, cmp x a ^ 2 := by
  simp only [HS.vNormSq, Fintype.sum_prod_type, norm_sq_link]

/-- A vector is the sum of its components times the basis vectors. -/
theorem recon (x : ι → Lie N) : x = ∑ a : HS.VecIdx ι N, cmp x a • HS.basisAt a := by
  funext e
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single e]
  · simp only [HS.basisAt, Pi.smul_apply, Pi.single_eq_same]
    exact (recon_link x e).symm
  · intro f _ hf
    simp [HS.basisAt, Pi.single_eq_of_ne' hf]
  · simp

omit [DecidableEq ι] in
theorem inner_recon (x y : ι → Lie N) :
    ∑ e, inner ℝ (x e) (y e) = ∑ a : HS.VecIdx ι N, cmp x a * cmp y a := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [cmp]
  rw [← (bs N).sum_inner_mul_inner (x e) (y e)]
  simp [real_inner_comm]

/-- `R_v F = Σ_a v^a R_a F` for a smooth `F`. -/
theorem vDeriv_eq_sum {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N)
    (v : ι → Lie N) : HS.vDeriv F U v = ∑ a, cmp v a * HS.vDeriv F U (HS.basisAt a) := by
  conv_lhs => rw [recon v]
  rw [vDeriv_sum_dir hF]
  exact Finset.sum_congr rfl fun a _ => vDeriv_smul_dir hF U _ _

/-- `⟪∂_e F(U), A⟫ = R_{(e,A)} F(U)` for a smooth `F`. -/
theorem inner_grad {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) (e : ι)
    (A : Lie N) : inner ℝ (HS.grad F U e) A = HS.vDeriv F U (Pi.single e A) := by
  set L : Lie N →L[ℝ] (ι → Lie N) := ContinuousLinearMap.single ℝ (fun _ : ι => Lie N) e
  have hd := IsSmooth.differentiableAt hF U
  have hL0 : L 0 = 0 := map_zero L
  have hcomp : fderiv ℝ (fun X : Lie N => F (HS.expMul (Pi.single e X) U)) 0 =
      (fderiv ℝ (fun a : ι → Lie N => F (HS.expMul a U)) 0).comp L := by
    have := fderiv_comp (𝕜 := ℝ) (x := (0 : Lie N)) (g := fun a : ι → Lie N => F (HS.expMul a U))
      (f := L) (by rw [hL0]; exact hd) L.differentiableAt
    rw [hL0, L.fderiv] at this
    exact this
  simp only [HS.grad, InnerProductSpace.toDual_symm_apply, hcomp]
  rw [vDeriv_eq_fderiv hF]
  rfl

theorem grad_eq {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) (e : ι) :
    HS.grad F U e = ∑ A, HS.vDeriv F U (HS.basisAt (e, A)) • bs N A := by
  conv_lhs => rw [← (bs N).sum_repr' (HS.grad F U e)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [real_inner_comm, inner_grad hF]
  rfl

theorem cmp_grad {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) (a : HS.VecIdx ι N) :
    cmp (HS.grad F U) a = HS.vDeriv F U (HS.basisAt a) :=
  inner_grad hF U a.1 (bs N a.2)

/-- `⟨∂F, 𝖷⟩ = Σ_a R_a F 𝖷^a`. -/
theorem gradPair_eq {F : (ι → SU N) → ℝ} (hF : HS.IsSmooth F) (U : ι → SU N) (x : ι → Lie N) :
    HS.gradPair F U x = ∑ a, HS.vDeriv F U (HS.basisAt a) * cmp x a := by
  rw [HS.gradPair, inner_recon]
  exact Finset.sum_congr rfl fun a _ => by rw [cmp_grad hF]

omit [DecidableEq ι] in
theorem abs_cmp_le (x : ι → Lie N) (a : HS.VecIdx ι N) : |cmp x a| ≤ ‖x‖ := by
  calc |cmp x a| ≤ ‖x a.1‖ * ‖bs N a.2‖ := abs_real_inner_le_norm _ _
    _ = ‖x a.1‖ := by rw [(bs N).orthonormal.1 a.2, mul_one]
    _ ≤ ‖x‖ := norm_le_pi_norm x a.1

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_cmp (a : HS.VecIdx ι N) : Continuous (fun x : ι → Lie N => cmp x a) :=
  (continuous_apply a.1).inner continuous_const

omit [Fintype ι] [DecidableEq ι] in
/-- A vector field whose components are continuous is continuous. -/
theorem continuous_of_cmp {X : (ι → SU N) → (ι → Lie N)}
    (h : ∀ a, Continuous (fun U => cmp (X U) a)) : Continuous X := by
  have : X = fun U e => ∑ A, cmp (X U) (e, A) • bs N A :=
    funext fun U => funext fun e => (recon_link (X U) e).symm
  rw [this]
  exact continuous_pi fun e => continuous_finsetSum _ fun A _ => (h (e, A)).smul continuous_const

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}
variable {Ω₀ : Type} [MeasurableSpace Ω₀] {P : Measure Ω₀} {Z : Ω₀ → Field ℤ (Lie N)} {Γ : Kern}

theorem measurable_add_field (B : Field ℤ (Lie N)) : Measurable fun X : Field ℤ (Lie N) => B + X :=
  measurable_const_add B

/-- `gaussExpOn` is the expectation over the realization, for a function of the links of `S`. -/
theorem gaussExpOn_eq_integral (hZ : IsCentredGaussianField P Z (scalarCov Γ)) (S : Finset (Link ℤ))
    {g : Field ℤ (Lie N) → ℝ} (hgm : Measurable g)
    (hg : ∀ X X' : Field ℤ (Lie N), (∀ f ∈ S, X f = X' f) → g X = g X') (B : Field ℤ (Lie N)) :
    gaussExpOn Γ S (fun Z' => g (B + Z')) = ∫ ω, g (B + Z ω) ∂P := by
  unfold gaussExpOn
  rw [← (map_coordOn hZ S).2, integral_map (φ := fun ω => coordOn S (Z ω))
    (f := fun x => g (B + fieldOnCoord S x)) ((measurable_coordOn S).comp hZ.1).aemeasurable
    (hgm.comp ((measurable_add_field B).comp (continuous_fieldOnCoord S).measurable)).aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => hg _ _ fun f hf => ?_)
  simp [fieldOnCoord_coordOn S _ hf]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `R_a F`. -/
def vD (F : (ι → SU N) → ℝ) (a : HS.VecIdx ι N) (U : ι → SU N) : ℝ :=
  HS.vDeriv F U (HS.basisAt a)

/-- The component function `U ↦ 𝖷^a(U)`. -/
def xc (X : (ι → SU N) → (ι → Lie N)) (a : HS.VecIdx ι N) (U : ι → SU N) : ℝ := cmp (X U) a

omit [Fintype ι] in
theorem cmp_single (f : ι) (Y : Lie N) (c : HS.VecIdx ι N) :
    cmp (Pi.single f Y) c = if c.1 = f then inner ℝ Y (bs N c.2) else 0 := by
  unfold cmp
  split_ifs with h
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, inner_zero_left]

omit [DecidableEq ι] in
theorem isSmooth_inner {X : (ι → SU N) → (ι → Lie N)} (hX : ∀ a, HS.IsSmooth (xc X a))
    (e : ι) (Y : Lie N) : HS.IsSmooth (fun U => inner ℝ (X U e) Y) := by
  have : (fun U => inner ℝ (X U e) Y) = fun U => ∑ A, xc X (e, A) U * inner ℝ (bs N A) Y := by
    funext U
    conv_lhs => rw [← recon_link (X U) e]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun A _ => by rw [inner_smul_left]; rfl
  rw [this]
  exact isSmooth_sum _ fun A _ => isSmooth_mul (hX _) (isSmooth_const _)

/-- `ρ = e^{-H}`. -/
def rho (H : (ι → SU N) → ℝ) (U : ι → SU N) : ℝ := Real.exp (-H U)

omit [DecidableEq ι] in
theorem isSmooth_rho {H : (ι → SU N) → ℝ} (hH : HS.IsSmooth H) : HS.IsSmooth (rho H) :=
  isSmooth_comp hH (g := fun t => Real.exp (-t)) (Real.contDiff_exp.comp contDiff_neg)

/-- `δ𝖷 = Σ_a (-R_a 𝖷^a + 𝖷^a R_a H)`, the divergence for `e^{-H} haar`. -/
def divH (H : (ι → SU N) → ℝ) (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : ℝ :=
  ∑ a, (-vD (xc X a) a U + xc X a U * vD H a U)

/-- `d𝖷_ab = R_a 𝖷^b - R_b 𝖷^a + δ_{ef} ⟪𝖷_e, [A,B]⟫`. -/
def dX (X : (ι → SU N) → (ι → Lie N)) (U : ι → SU N) : HS.TwoForm ι N := fun a b =>
  vD (xc X b) a U - vD (xc X a) b U +
    (if a.1 = b.1 then lieBracketPair (X U a.1) (lieBasis N a.2) (lieBasis N b.2) else 0)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The data of a law `μ = w · haar`, `a ≤ w ≤ A`. -/
structure LawData (μ : Measure (ι → SU N)) where
  w : (ι → SU N) → ℝ
  a : ℝ
  A : ℝ
  ha : 0 < a
  hw : Measurable w
  hb : ∀ U, a ≤ w U ∧ w U ≤ A
  hμ : μ = (HS.haar ι N).withDensity (fun U => ENNReal.ofReal (w U))

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar.LawData

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]
variable {μ : Measure (ι → SU N)} (d : LawData μ)
include d

theorem hA : 0 < d.A := d.ha.trans_le ((d.hb (fun _ => 1)).1.trans (d.hb _).2)

theorem le_haar : μ ≤ ENNReal.ofReal d.A • HS.haar ι N := by
  conv_lhs => rw [d.hμ]
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun U => ENNReal.ofReal_le_ofReal (d.hb U).2)

theorem haar_le : HS.haar ι N ≤ ENNReal.ofReal d.a⁻¹ • μ := by
  obtain ⟨w, a, A, ha, hw, hb, hμ⟩ := d
  subst hμ
  show _ ≤ ENNReal.ofReal a⁻¹ • (HS.haar ι N).withDensity fun U => ENNReal.ofReal (w U)
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs => rw [← withDensity_one (μ := HS.haar ι N)]
  refine withDensity_mono (Eventually.of_forall fun U => ?_)
  simp only [Pi.one_apply, Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← div_eq_inv_mul, le_div_iff₀ ha, one_mul]
  exact (hb U).1

theorem ac : μ ≪ HS.haar ι N := by
  have := withDensity_absolutelyContinuous (HS.haar ι N) (fun U => ENNReal.ofReal (d.w U))
  rwa [← d.hμ] at this

theorem ac' : HS.haar ι N ≪ μ :=
  Measure.absolutelyContinuous_of_le_smul d.haar_le

theorem ae_iff {P : (ι → SU N) → Prop} : (∀ᵐ U ∂μ, P U) ↔ ∀ᵐ U ∂HS.haar ι N, P U :=
  ⟨fun h => d.ac' h, fun h => d.ac h⟩

theorem memLp_haar {E : Type*} [NormedAddCommGroup E] {f : (ι → SU N) → E} {p : ℝ≥0∞}
    (hf : MemLp f p μ) : MemLp f p (HS.haar ι N) :=
  hf.of_measure_le_smul ENNReal.ofReal_ne_top d.haar_le

theorem eLpNorm_haar_le {E : Type*} [NormedAddCommGroup E] (f : (ι → SU N) → E) {p : ℝ≥0∞}
    (hp : p ≠ ∞) :
    eLpNorm f p (HS.haar ι N) ≤ ENNReal.ofReal d.a⁻¹ ^ (1 / p).toReal * eLpNorm f p μ := by
  refine (eLpNorm_mono_measure f d.haar_le).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top hp, smul_eq_mul]

theorem integral_eq (g : (ι → SU N) → ℝ) :
    ∫ U, g U ∂μ = ∫ U, d.w U * g U ∂HS.haar ι N := by
  conv_lhs => rw [d.hμ]
  rw [integral_withDensity_eq_integral_toReal_smul (f := fun U => ENNReal.ofReal (d.w U))
    (ENNReal.measurable_ofReal.comp d.hw) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (d.ha.le.trans (d.hb U).1)]

end YMFlow.Lib.Haar.LawData

namespace YMFlow.Lib.Haar.IsLaw

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The data of a law of the subsection. -/
theorem data {μ : Measure (ι → SU N)} (h : HS.IsLaw μ) : Nonempty (LawData μ) := by
  obtain ⟨-, w, a, A, ha, hw, hb, hμ⟩ := h
  exact ⟨⟨w, a, A, ha, hw, hb, hμ⟩⟩

end YMFlow.Lib.Haar.IsLaw

namespace YMFlow.Lib.Haar

open YMFlow
open scoped ENNReal NNReal
variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

theorem translate_gaugeAct_const (x : Pt ℤ) (V : SU N) (U : Field ℤ (SU N)) :
    translate x (gaugeAct (fun _ => V) U) = gaugeAct (fun _ => V) (translate x U) := rfl

theorem conjInv_sub {l : ℕ} {F G : Form N l} (hF : F.ConjInv) (hG : G.ConjInv) : (F - G).ConjInv :=
  fun V es Xs => by
    simp only [Pi.sub_apply, sub_apply, hF V es Xs, hG V es Xs]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem ic {f : (ι → SU N) → ℝ} (hf : Continuous f) : Integrable f (HS.haar ι N) :=
  integrable_of_continuous hf _

theorem alg_delta {α : Type*} [Fintype α] (ρ δ : ℝ) (d x h S : α → ℝ)
    (hδ : δ = ∑ b, (-d b + x b * h b)) :
    ∑ a, ρ * (d a * δ + x a * S a - x a * δ * h a) = -ρ * δ ^ 2 + ∑ a, ρ * (x a * S a) := by
  have h1 : ∑ a, (d a - x a * h a) = -δ := by
    rw [hδ, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ a, ρ * (d a * δ + x a * S a - x a * δ * h a) =
      ρ * δ * ∑ a, (d a - x a * h a) + ∑ a, ρ * (x a * S a) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h2, h1]
  ring

theorem alg_bochner {α : Type*} [Fintype α] (D Q : α → α → ℝ) :
    ∑ a, ∑ b, D a b * D b a + 2 * ∑ a, ∑ b, Q a b * D b a +
      (1 / 2) * ∑ a, ∑ b, (D a b - D b a + 2 * Q a b) ^ 2 =
    ∑ a, ∑ b, (D a b + Q a b) ^ 2 + ∑ a, ∑ b, Q a b ^ 2 := by
  have hs : ∑ a, ∑ b, (1 / 2 : ℝ) * (D b a ^ 2 - D a b ^ 2) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact sub_self _
  rw [← sub_eq_zero, ← hs]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι]

theorem memLp_of_continuous {E : Type*} [NormedAddCommGroup E] {f : (ι → SU N) → E}
    (hf : Continuous f) (μ : Measure (ι → SU N)) [IsFiniteMeasure μ] (p : ℝ≥0∞) : MemLp f p μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun U => hC (f U) ⟨U, trivial, rfl⟩)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology Pointwise
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The index of a real coordinate: a link, an entry, and the real (`true`) or imaginary part. -/
abbrev Cd (ι : Type) (N : ℕ) := ι × Fin N × Fin N × Bool

/-- The real coordinate as a continuous linear map on the ambient matrices. -/
def coordL (k : Cd ι N) : Amb ι N →L[ℝ] ℝ :=
  (if k.2.2.2 then Complex.reCLM else Complex.imCLM).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k.2.2.1).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) k.2.1).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Fin N → Fin N → ℂ) k.1)))

omit [Fintype ι] [DecidableEq ι] in
theorem coordL_apply (k : Cd ι N) (M : Amb ι N) :
    coordL k M = if k.2.2.2 then (M k.1 k.2.1 k.2.2.1).re else (M k.1 k.2.1 k.2.2.1).im := by
  rcases k with ⟨e, i, j, b⟩
  cases b <;> rfl

omit [DecidableEq ι] in
theorem isSmooth_of_mem_span {S : Set C(ι → SU N, ℝ)}
    (hS : ∀ s ∈ S, HS.IsSmooth (s : (ι → SU N) → ℝ)) {f : C(ι → SU N, ℝ)}
    (hf : f ∈ Submodule.span ℝ S) : HS.IsSmooth (f : (ι → SU N) → ℝ) := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero =>
    simp only [ContinuousMap.coe_zero]
    exact isSmooth_const 0
  | add x y _ _ hx hy => rw [ContinuousMap.coe_add]; exact isSmooth_add hx hy
  | smul c x _ hx =>
    rw [ContinuousMap.coe_smul]
    exact isSmooth_mul (isSmooth_const c) hx

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem integrable_mul_L2 {ν : Measure (ι → SU N)} {f g : (ι → SU N) → ℝ} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun U => f U * g U) ν := hf.integrable_mul hg

omit [DecidableEq ι] in
theorem memLp_twoForm {ν : Measure (ι → SU N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (hG : MemLp G 2 ν) (a b : HS.VecIdx ι N) : MemLp (fun U => G U a b) 2 ν := by
  refine hG.of_le ?_ (Eventually.of_forall fun U => ?_)
  · exact ((continuous_apply b).comp (continuous_apply a)).comp_aestronglyMeasurable hG.1
  · exact (norm_le_pi_norm (G U a) b).trans (norm_le_pi_norm (G U) a)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

instance haarSU_openPos : (haarSU N).IsOpenPosMeasure := by
  unfold haarSU; infer_instance

instance haar_openPos : (HS.haar ι N).IsOpenPosMeasure := by
  unfold HS.haar; infer_instance

omit [DecidableEq ι] in
theorem eq_zero_of_integral_sq {f : (ι → SU N) → ℝ} (hf : Continuous f)
    (h : ∫ U, f U ^ 2 ∂HS.haar ι N = 0) : f = 0 := by
  have h0 : (fun U => f U ^ 2) =ᵐ[HS.haar ι N] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun U => sq_nonneg (f U)) (ic (hf.pow 2))).1 h
  have h1 : (fun U => f U ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq (HS.haar ι N) (hf.pow 2) continuous_const).1 h0
  funext U
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (congrFun h1 U)

/-- The mean for Haar measure, on continuous functions. -/
def meanL (ι : Type) [Fintype ι] (N : ℕ) : C(ι → SU N, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ U, f U ∂HS.haar ι N
  map_add' f g := integral_add (ic f.continuous) (ic g.continuous)
  map_smul' c _ := integral_const_mul c _

omit [Fintype ι] [DecidableEq ι] in
theorem rho_zero (U : ι → SU N) : rho (fun _ : ι → SU N => (0 : ℝ)) U = 1 := by simp [rho]

omit [DecidableEq ι] in
theorem continuous_vNormSq {Y : (ι → SU N) → (ι → Lie N)} (hY : Continuous Y) :
    Continuous (fun U => HS.vNormSq (Y U)) := by
  unfold HS.vNormSq
  exact continuous_finsetSum _ fun e _ => ((continuous_apply e).comp hY).norm.pow 2

omit [DecidableEq ι] in
theorem memLp_xc {ν : Measure (ι → SU N)} {X : (ι → SU N) → (ι → Lie N)} (hX : MemLp X 2 ν)
    (a : HS.VecIdx ι N) : MemLp (xc X a) 2 ν :=
  hX.of_le ((continuous_cmp a).comp_aestronglyMeasurable hX.1)
    (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact abs_cmp_le _ _)

theorem cmp_sum_smul (c : HS.VecIdx ι N → ℝ) (b : HS.VecIdx ι N) :
    cmp (∑ a, c a • HS.basisAt a) b = c b := by
  have : cmp (∑ a, c a • HS.basisAt a) b = ∑ a, c a * cmp (HS.basisAt a) b := by
    simp only [cmp, Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left]
  rw [this]
  simp only [cmp_basisAt, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open MeasureTheory Set Metric
open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {ε c : ℝ} {Cj : ℕ → ℝ}

/-- An integral of a function of the free links. -/
theorem integral_free (b : ℕ) (L : ℕ+) (G : (FreeT b L → SU N) → ℝ) :
    ∫ U, G (fun f => U f.1) ∂(haarField L) = ∫ x, G x ∂(Measure.pi fun _ : FreeT b L => haarSU N) := by
  classical
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link (Torus L) => haarSU N)
    (inTreeT b (L := L))
  have h1 := hmp.integral_comp' (fun z : (Subtype (inTreeT b (L := L)) → SU N) × (FreeT b L → SU N) => G z.2)
  rw [haarField]
  refine h1.trans ?_
  rw [integral_fun_snd, probReal_univ, one_smul]

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology ENNReal RealInnerProductSpace
open Filter MeasureTheory
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem integrable_twoNormSq {ν : Measure (ι → SU N)} {G : (ι → SU N) → HS.TwoForm ι N}
    (hG : MemLp G 2 ν) : Integrable (fun U => HS.twoNormSq (G U)) ν := by
  unfold HS.twoNormSq
  exact (integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (memLp_two_iff_integrable_sq (memLp_twoForm hG a b).1).1 (memLp_twoForm hG a b)).const_mul _

omit [DecidableEq ι] in
theorem integrable_vNormSq {ν : Measure (ι → SU N)} {Y : (ι → SU N) → (ι → Lie N)}
    (hY : MemLp Y 2 ν) : Integrable (fun U => HS.vNormSq (Y U)) ν := by
  have e : (fun U => HS.vNormSq (Y U)) = fun U => ∑ c, xc Y c U ^ 2 :=
    funext fun U => vNormSq_eq _
  rw [e]
  exact integrable_finsetSum _ fun c _ =>
    (memLp_two_iff_integrable_sq (memLp_xc hY c).1).1 (memLp_xc hY c)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ}
variable {ι : Type}

/-- The tangent vector `𝖷 U` (links `𝖷_e U_e`) in the ambient matrices. -/
def dir (v : ι → Lie N) (U : ι → SU N) : ι → YMFlow.Lib.SUChart.Mat N := fun e => (v e).mat * (U e : YMFlow.Lib.SUChart.Mat N)

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The identity `ι → YMFlow.Lib.SUChart.Mat N → Amb ι N` as a continuous linear map. -/
def toAmb (ι : Type) [Fintype ι] (N : ℕ) : (ι → YMFlow.Lib.SUChart.Mat N) →L[ℝ] Amb ι N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [DecidableEq ι] in
/-- The identity `Amb ι N → ι → YMFlow.Lib.SUChart.Mat N` as a continuous linear map. -/
def ofAmb (ι : Type) [Fintype ι] (N : ℕ) : Amb ι N →L[ℝ] (ι → YMFlow.Lib.SUChart.Mat N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- `cf` in the ambient space. -/
def cfA (U : ι → SU N) : Amb ι N := fun e => ((U e : SU N) : YMFlow.Lib.SUChart.Mat N)

/-- `dir` in the ambient space. -/
def dirA (v : ι → Lie N) (U : ι → SU N) : Amb ι N := fun e => (v e).mat * (U e : YMFlow.Lib.SUChart.Mat N)

omit [DecidableEq ι] in
/-- Left multiplication of each link by `w_e`. -/
def lmulL (w : ι → Lie N) : (ι → YMFlow.Lib.SUChart.Mat N) →L[ℝ] (ι → YMFlow.Lib.SUChart.Mat N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M e => (w e).mat * M e
      map_add' := fun _ _ => funext fun _ => Matrix.mul_add _ _ _
      map_smul' := fun c _ => funext fun _ => Matrix.mul_smul _ c _ }

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius ComplexConjugate
open Matrix
open YMFlow
variable {N : ℕ}

/-- The trace of a product of two skew-Hermitian matrices is real. -/
theorem trace_mul_im_eq_zero {S T : YMFlow.Lib.SUChart.Mat N} (hS : star S = -S) (hT : star T = -T) :
    ((S * T).trace).im = 0 := by
  have h : star ((S * T).trace) = (S * T).trace := by
    rw [← Matrix.trace_conjTranspose]
    change (star (S * T)).trace = _
    rw [star_mul, hS, hT, neg_mul_neg, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

theorem trace_br_sq (A Y : YMFlow.Lib.SUChart.Mat N) : ((A * Y - Y * A) * (A * Y - Y * A)).trace =
    2 * (A * Y * A * Y).trace - 2 * (A * A * (Y * Y)).trace := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  have c1 : (Y * A * (A * Y)).trace = (A * A * (Y * Y)).trace := by
    rw [show Y * A * (A * Y) = Y * (A * A * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, Matrix.mul_assoc (A * A)]
  have c2 : (A * Y * (Y * A)).trace = (A * A * (Y * Y)).trace := by
    rw [show A * Y * (Y * A) = A * Y * Y * A by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have c3 : (Y * A * (Y * A)).trace = (A * Y * A * Y).trace := by
    rw [show Y * A * (Y * A) = Y * (A * Y * A) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have c4 : (A * Y * (A * Y)).trace = (A * Y * A * Y).trace := by
    simp only [Matrix.mul_assoc]
  rw [c1, c2, c3, c4]
  ring

end YMFlow.Lib.Haar

namespace YMFlow.Lib.Haar

open scoped Matrix.Norms.Frobenius Topology
open Filter
open YMFlow
variable {N : ℕ} {ε : ℝ}

theorem absSU_conj (g V : SU N) : absSU (g * V * g⁻¹) = absSU V := by
  have : ((g * V * g⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N).trace = ((V : SU N) : YMFlow.Lib.SUChart.Mat N).trace := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have : ((g⁻¹ : SU N) : YMFlow.Lib.SUChart.Mat N) * (g : YMFlow.Lib.SUChart.Mat N) = 1 := by
      rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
    rw [this, Matrix.one_mul]
  unfold absSU YMFlow.rho
  rw [this]

end YMFlow.Lib.Haar
