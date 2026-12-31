module

public import YMFlow.M2.Proofs.DetInterp.Path
public import YMFlow.Lib.Misc.Misc32

/-!
# x.detinterp, helper: positivity of `f(𝒪)` and of `𝒪⁻¹` (11:350-354)

For `𝒪` self-adjoint, covariant, with positive definite symbol at `t = 0`: the transpose of the resolvent is
the resolvent (uniqueness of inverses), so `f(𝒪)` is self-adjoint; the symbol of `f(𝒪)` at `t = 0` is
`U diag(f(λ_l)) U*` (Cauchy's formula on the eigenvalues), positive definite when `f > 0` on `(0,∞)`.
The inverse `𝒪⁻¹` is positive as well.
-/

public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Transpose

variable {ι ι' ι'' : Type}

/-- The transpose of a kernel with the bound `KB` has the bound `KB` (half the rate). -/
theorem kb_transpose {K : KernelC ι ι'} (h : KB K) : KB (fun y y' => (K y' y).transpose) := by
  obtain ⟨c, C, p, hc, hC, hb⟩ := h
  have hc2 : 0 < c / 2 := by positivity
  set M : ℝ := (p.factorial / (c / 2) ^ p) * Real.exp (c / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨c / 2, C * M, p, hc2, by positivity, fun y y' i j => ?_⟩
  have h1 := hb y' y j i
  rw [YMFlow.Lib.LatticeSym.pdist_comm' y' y] at h1
  set d : ℝ := (pdist y y' : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have h2 : 1 + (pdist y' 0 : ℝ) ≤ (1 + pdist y 0) * (1 + d) := YMFlow.Lib.Series.one_add_le_mul y y'
  have h3 := YMFlow.Lib.Series.pow_mul_exp_le p (c / 2) hc2 d hd
  have hy : 0 ≤ (1 + (pdist y 0 : ℝ)) := by positivity
  have hpow : (1 + (pdist y' 0 : ℝ)) ^ p ≤ (1 + pdist y 0) ^ p * (1 + d) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 p
  have he : Real.exp (-(c * d)) = Real.exp (-(c / 2 * d)) * Real.exp (-(c / 2 * d)) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖(K y' y).transpose i j‖ = ‖K y' y j i‖ := rfl
    _ ≤ C * (1 + (pdist y' 0 : ℝ)) ^ p * Real.exp (-(c * d)) := h1
    _ ≤ C * ((1 + pdist y 0) ^ p * (1 + d) ^ p) * Real.exp (-(c * d)) := by gcongr
    _ = C * (1 + pdist y 0) ^ p * ((1 + d) ^ p * Real.exp (-(c / 2 * d))) *
          Real.exp (-(c / 2 * d)) := by rw [he]; ring
    _ ≤ C * (1 + pdist y 0) ^ p * M * Real.exp (-(c / 2 * d)) := by gcongr
    _ = C * M * (1 + (pdist y 0 : ℝ)) ^ p * Real.exp (-(c / 2 * pdist y y')) := by ring

theorem kbt_adjC {K : TKernelC ι ι'} (h : KBt K) : KBt (adjC K) := fun n => kb_transpose (h n)

theorem adjC_cmul [Fintype ι'] (A : TKernelC ι ι') (B : TKernelC ι' ι'') :
    adjC (M2.cmul A B) = M2.cmul (adjC B) (adjC A) := by
  funext n y y''
  simp only [adjC, M2.cmul, KernelC.comp, transpose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm (b : ℕ) (a : ℕ)]
  split_ifs
  · rw [Matrix.transpose_tsum]
    exact tsum_congr fun u => transpose_mul _ _
  · simp

theorem adjC_one [DecidableEq ι] : adjC (TKernelC.one : TKernelC ι ι) = TKernelC.one := by
  funext n y y'
  simp only [adjC, TKernelC.one]
  by_cases h : n = 0 ∧ y = y'
  · rw [if_pos ⟨h.1, h.2.symm⟩, if_pos h, transpose_one]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.symm⟩), if_neg h, transpose_zero]

theorem adjC_sub_smul_one [Fintype ι] [DecidableEq ι] {O : TKernel ι ι} (hO : O.adj = O) (z : ℂ) :
    adjC (z • TKernelC.one - O.toC) = z • TKernelC.one - O.toC := by
  have e : adjC (z • TKernelC.one - O.toC) = z • adjC TKernelC.one - adjC O.toC := by
    funext n y y'; simp [adjC, transpose_sub, transpose_smul]
  rw [e, adjC_one, ← toC_adj, hO]

/-- The transpose of the resolvent of a self-adjoint `𝒪` is the resolvent. -/
theorem adjC_res [Fintype ι] [DecidableEq ι] {O : TKernel ι ι} (hO : O.adj = O) {z : ℂ}
    (hz : InvHyp (z • TKernelC.one - O.toC)) : adjC (res O.toC z) = res O.toC z := by
  have e := congrArg adjC hz.mul_inv
  rw [adjC_cmul, adjC_one, adjC_sub_smul_one hO] at e
  exact inv_unique hz.kb (kbt_adjC hz.kbt) hz.kbt e hz.mul_inv

end Transpose

section Herm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `U D U*` is positive definite for `U` unitary and `D` diagonal with positive entries. -/
theorem pd_conj_diag {U : Matrix ι ι ℂ} (hU1 : U * star U = 1) {d : ι → ℂ} (hd : ∀ l, 0 < d l) :
    (U * diagonal d * star U).PosDef := by
  have hD : (diagonal d).PosDef := posDef_diagonal_iff.2 hd
  have hinj : Function.Injective U.vecMul := fun x y hxy => by
    have := congrArg (fun v => v ᵥ* star U) hxy
    simpa only [vecMul_vecMul, hU1, vecMul_one] using this
  simpa only [star_eq_conjTranspose] using hD.mul_mul_conjTranspose_same hinj

/-- **Cauchy's formula for a Hermitian matrix**: `(2πi)⁻¹∮ f(z)(z - M)⁻¹ dz = U diag(f(λ)) U*` when the
eigenvalues lie in the disc and `f` is holomorphic on the closed disc. -/
theorem cauchy_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hin : ∀ l, (hM.eigenvalues l : ℂ) ∈ ball c R)
    (i j : ι) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(c, R), f z * (z • (1 : Matrix ι ι ℂ) - M)⁻¹ i j) =
      ((hM.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun l => f (hM.eigenvalues l)) *
        star (hM.eigenvectorUnitary : Matrix ι ι ℂ)) i j := by
  have hR : 0 < R := dist_nonneg.trans_lt (hin i)
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  set lam : ι → ℂ := fun l => (hM.eigenvalues l : ℂ)
  have hne : ∀ z ∈ sphere c R, ∀ l, z ≠ lam l := fun z hz l e => by
    have h1 := hin l
    rw [mem_ball] at h1; rw [mem_sphere] at hz
    change dist (lam l) c < R at h1
    rw [← e] at h1; linarith
  have hint : ∀ z ∈ sphere c R, f z * (z • (1 : Matrix ι ι ℂ) - M)⁻¹ i j =
      ∑ l, (U i l * star U l j) * ((z - lam l)⁻¹ • f z) := fun z hz => by
    rw [inv_herm hM (hne z hz), Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_diagonal, smul_eq_mul]; ring
  rw [circleIntegral.integral_congr hR.le hint, circleIntegral.integral_fun_sum fun l _ => ?_]
  · rw [Finset.mul_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [circleIntegral.integral_const_mul, hf.circleIntegral_sub_inv_smul (hin l), Matrix.mul_diagonal,
      smul_eq_mul]
    field_simp
  · have h1 : ContinuousOn (fun z : ℂ => (z - lam l)⁻¹) (sphere c R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => sub_ne_zero.2 (hne z hz l)
    have h2 : ContinuousOn f (sphere c R) := hf.continuousOn.mono sphere_subset_closedBall
    exact ContinuousOn.circleIntegrable hR.le (continuousOn_const.mul (h1.smul h2))

end Herm

section Holo

variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ} {O : TKernel ι ι}
  {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ}

/-- `f(𝒪)` is self-adjoint (transpose) for `𝒪` self-adjoint. -/
theorem holoC_adjC [Nonempty ι] (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)
    (hadj : O.adj = O) (f : ℂ → ℂ) : adjC (O.holoC f) = O.holoC f := by
  have hA := around0 hcov hpd'
  funext n y y'
  ext i j
  simp only [adjC, transpose_apply, TKernel.holoC]
  congr 1
  refine circleIntegral.integral_congr hA.1 fun z hz => ?_
  have hg : Good O.toC z := good_goodR hcov hpd' z (hA.sphere_sub hz)
  have e := adjC_res hadj (res_hyp (cov_toC hcov) hg)
  have e' := congrFun (congrFun (congrFun (congrFun (congrFun e n) y) y') i) j
  simp only [adjC, transpose_apply] at e'
  change f z * res O.toC z n y' y j i = f z * res O.toC z n y y' i j
  rw [e']

theorem holo_re_adj [Nonempty ι] (hcov : O.IsCovariantWith adE adE Oz) (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef)
    (hadj : O.adj = O) (f : ℂ → ℂ) : (O.holoC f).re.adj = (O.holoC f).re := by
  have e := holoC_adjC hcov hpd' hadj f
  funext n y y'
  ext i j
  have e' := congrFun (congrFun (congrFun (congrFun (congrFun e n) y) y') i) j
  simp only [adjC, transpose_apply] at e'
  simp only [TKernel.adj, TKernelC.re, transpose_apply, map_apply, e']

/-- A complex `t`-kernel with vanishing imaginary part is the complexification of its real part. -/
theorem re_toC_of_im {ι ι' : Type} {K : TKernelC ι ι'} (h : M2.tkIm K = 0) : K.re.toC = K := by
  funext n y y'
  ext i j
  have e := congrFun (congrFun (congrFun (congrFun (congrFun h n) y) y') i) j
  simp only [M2.tkIm, map_apply, Pi.zero_apply, Matrix.zero_apply] at e
  simp only [TKernel.toC, KernelM.toC, TKernelC.re, map_apply]
  exact Complex.ext (by simp) (by simp [e])

/-- **`f(𝒪)` is positive** for `f` holomorphic on the right half plane, real on it (`f(z̄) = f(z)‾`) and
positive on `(0,∞)`. -/
theorem posCov_holo [Nonempty ι] (hcov : O.IsCovariantWith adE adE Oz)
    (hpd' : ∀ k, (tSymbol Oz 0 k).PosDef) (hadj : O.adj = O) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re})
    (hfr : ∀ z ∈ {z : ℂ | 0 < z.re}, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hfp : ∀ x : ℝ, 0 < x → 0 < f x) : M2.IsPosCov adE (O.holoC f).re := by
  have hA := around0 hcov hpd'
  have hcovC := holoC_isCovC hcov hpd' hf
  have hre := cov_re hcovC
  refine ⟨_, hre, holo_re_adj hcov hpd' hadj f, fun k => ?_⟩
  rw [← msym_eq hre k]
  have hreal : (O.holoC f).re.toC = O.holoC f := re_toC_of_im (holoC_real hcov hpd' hfr)
  have hpk := pd_msym hcov hpd' k
  have hed := ed_row hcov
  have hdisc : DifferentiableOn ℂ f (closedBall O.contourC O.contourR) := hf.mono fun z hz => by
    have h1 := hA.2.1
    have h2 : dist z O.contourC ≤ O.contourR := hz
    have h3 : |z.re - O.contourC.re| ≤ O.contourR := by
      rw [← Complex.sub_re]; exact (abs_re_le_norm _).trans (by rw [← dist_eq]; exact h2)
    show 0 < z.re
    linarith [(abs_le.1 h3).1]
  have hin : ∀ l, (hpk.1.eigenvalues l : ℂ) ∈ ball O.contourC O.contourR := fun l =>
    hA.2.2 _ ⟨(eig_mem hed (pd_msym hcov hpd') k l).1, (eig_mem hed (pd_msym hcov hpd') k l).2⟩
  have hS : (YMFlow.Lib.Series.sym (fun w => (O.holoC f).re.toC 0 0 w) k) =
      (hpk.1.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun l => f (hpk.1.eigenvalues l)) *
        star (hpk.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [hreal]
    ext i j
    rw [holoC_eq, sym_holoQ_row (cov_toC hcov) (isOpen_goodR _ _) (good_goodR hcov hpd') hA.1
      hA.sphere_sub (hf.continuousOn.mono fun z hz => (mem_goodR.1 (hA.sphere_sub hz)).1) k i j]
    exact cauchy_herm hpk.1 hdisc hin i j
  change (YMFlow.Lib.Series.sym (fun w => (O.holoC f).re.toC 0 0 w) k).PosDef
  rw [hS]
  exact pd_conj_diag (eU1 hpk.1) fun l => hfp _ (hpk.eigenvalues_pos l)

end Holo

section Inv

variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ}

/-- **The inverse of a positive covariant `t`-kernel is positive.** -/
theorem posCov_inv {V : TKernel ι ι} (hV : M2.IsPosCov adE V) : M2.IsPosCov adE V.inv := by
  obtain ⟨Vz, hVc, hVa, hVp⟩ := hV
  have hVp' : ∀ Oz, V.IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef := fun Oz hO k => by
    rw [coef_unique hO hVc]; exact hVp k
  obtain ⟨⟨Pz, hPc⟩, h1, -⟩ := inv_props ⟨Vz, hVc⟩ hVp'
  have hadj : V.inv.adj = V.inv := by
    have e : V.inv.adj.mul V = TKernel.one := by
      have := congrArg TKernel.adj h1
      rwa [YMFlow.Lib.SUChart.adj_mul, hVa, adj_one] at this
    refine rinv_unique (kbt_of_cov hVc) ?_ (kbt_of_cov hPc) e h1
    rw [toC_adj]; exact kbt_adjC (kbt_of_cov hPc)
  refine ⟨Pz, hPc, hadj, fun k => ?_⟩
  have e := sym_mul_one hVc hPc h1 k
  rw [← Matrix.inv_eq_right_inv e]
  exact (hVp k).inv

end Inv

section Power

/-- `z ↦ z^{-1/2}` is holomorphic on the right half plane. -/
theorem diff_rsqrt : DifferentiableOn ℂ (fun z : ℂ => z ^ (-(1 / 2 : ℂ))) {z | 0 < z.re} := fun _ hz =>
  (differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hz)).differentiableWithinAt

/-- `z^{-1/2}` is real on the right half plane. -/
theorem conj_rsqrt : ∀ z ∈ {z : ℂ | 0 < z.re},
    (starRingEnd ℂ z) ^ (-(1 / 2 : ℂ)) = starRingEnd ℂ (z ^ (-(1 / 2 : ℂ))) := fun z hz => by
  have hn : starRingEnd ℂ (-(1 / 2 : ℂ)) = -(1 / 2 : ℂ) := by
    rw [map_neg, map_div₀, map_one, map_ofNat]
  have harg : (starRingEnd ℂ z).arg ≠ Real.pi := by
    intro h
    have h1 := Complex.arg_eq_pi_iff.1 h
    simp only [Complex.conj_re] at h1
    exact absurd h1.1 (not_lt.2 (le_of_lt hz))
  have := Complex.cpow_conj (starRingEnd ℂ z) (-(1 / 2 : ℂ)) harg
  rw [hn, Complex.conj_conj] at this
  exact this

/-- `x^{-1/2} > 0` for `x > 0`. -/
theorem pos_rsqrt : ∀ x : ℝ, 0 < x → 0 < (x : ℂ) ^ (-(1 / 2 : ℂ)) := fun x hx => by
  have e : (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hx.le]; push_cast; ring_nf
  rw [e]
  exact Complex.zero_lt_real.2 (Real.rpow_pos_of_pos hx _)

end Power

end YMFlow.M2.Proofs.DetInterp
