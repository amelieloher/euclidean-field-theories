module

public import YMFlow.M2.Proofs.DetInterp.Fam

/-!
# x.detinterp, helper: the path `(1-θ) + θ𝒲` and `f` of it (11:350-352)

For `𝒲` positive and covariant, `(1-θ) + θ𝒲` is positive for `θ ∈ [-δ, 1+δ]` (the eigenvalues of `𝒲̂(k)` lie in
`[specLo, specHi]`); hence `θ ↦ Re f((1-θ) + θ𝒲)` is a differentiable family on `[0,1]`, differentiable at every
`θ ∈ [0,1]` (the ends included).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The path `(1-θ) + θ𝒲`. -/
def pathK (W : TKernel ι ι) (θ : ℝ) : TKernel ι ι := (1 - θ) • TKernel.one + θ • W

omit [Fintype ι] in
theorem pathK_eq (W : TKernel ι ι) (θ : ℝ) : pathK W θ = TKernel.one + θ • (W - TKernel.one) := by
  simp only [pathK, sub_smul, one_smul, smul_sub]; abel

/-- `(1-θ) + θW` is positive definite when every `(1-θ) + θλ` is positive. -/
theorem pd_affine {W : Matrix ι ι ℂ} (hW : W.IsHermitian) {θ : ℝ}
    (hpos : ∀ l, 0 < (1 - θ) + θ * hW.eigenvalues l) :
    (((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (θ : ℂ) • W).PosDef := by
  set U := (hW.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * star U = 1 := eU1 hW
  have hU2 : star U * U = 1 := eU2 hW
  have e : ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (θ : ℂ) • W =
      U * diagonal (fun l => (((1 - θ) + θ * hW.eigenvalues l : ℝ) : ℂ)) * star U := by
    have hd : diagonal (fun l => (((1 - θ) + θ * hW.eigenvalues l : ℝ) : ℂ)) =
        ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (θ : ℂ) • diagonal (fun l => (hW.eigenvalues l : ℂ)) := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1,
      Matrix.mul_smul, Matrix.smul_mul, ← herm_decomp hW]
  rw [e]
  have hD : (diagonal (fun l => (((1 - θ) + θ * hW.eigenvalues l : ℝ) : ℂ))).PosDef :=
    posDef_diagonal_iff.2 fun l => Complex.zero_lt_real.2 (hpos l)
  have hinj : Function.Injective U.vecMul := fun x y hxy => by
    have := congrArg (fun v => v ᵥ* star U) hxy
    simpa only [vecMul_vecMul, hU1, vecMul_one] using this
  have := hD.mul_mul_conjTranspose_same hinj
  simpa only [star_eq_conjTranspose] using this

variable {adE : Matrix ι ι ℝ}

theorem pathK_cov {W : TKernel ι ι} {Wz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} (hW : W.IsCovariantWith adE adE Wz)
    (θ : ℝ) : (pathK W θ).IsCovariantWith adE adE
      (fun z n => oneZr z n + θ • (Wz z n - oneZr z n)) := by
  rw [pathK_eq]; exact cov_add (cov_one adE) (cov_smul θ (cov_sub hW (cov_one adE)))

omit [Fintype ι] in
theorem pathK_adj {W : TKernel ι ι} (hW : W.adj = W) (θ : ℝ) : (pathK W θ).adj = pathK W θ := by
  simp only [pathK, YMFlow.Lib.SUChart.adj_add, adj_smul, adj_one, hW]

/-- **The path is positive on `[-δ, 1+δ]`.** -/
theorem pathK_pd [Nonempty ι] {W : TKernel ι ι} (hW : M2.IsPosCov adE W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ θ ∈ Icc (-δ) (1 + δ), M2.IsPosCov adE (pathK W θ) := by
  obtain ⟨Wz, hWc, hWa, hWp⟩ := hW
  have hed := ed_row hWc
  have hpd := pd_msym hWc hWp
  have hlo := specLo_pos hed hpd
  have hlh := specLo_le_specHi hed hpd
  set lo := W.specLo
  set hi := W.specHi
  have hhi : 0 < 2 * (hi + 1) := by linarith
  refine ⟨min (lo / 2) (1 / (2 * (hi + 1))), lt_min (half_pos hlo) (div_pos one_pos hhi), fun θ hθ => ⟨_, pathK_cov hWc θ,
    pathK_adj hWa θ, fun k => ?_⟩⟩
  have hδ1 : min (lo / 2) (1 / (2 * (hi + 1))) ≤ lo / 2 := min_le_left _ _
  have hδ2 : min (lo / 2) (1 / (2 * (hi + 1))) ≤ 1 / (2 * (hi + 1)) := min_le_right _ _
  have hδ3 : 1 / (2 * (hi + 1)) * hi ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hhi]; linarith
  have e : tSymbol (fun z n => oneZr z n + θ • (Wz z n - oneZr z n)) 0 k =
      ((1 - θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (θ : ℂ) • msym W k := by
    rw [tSymbol_lin (cov_one adE) (cov_sub hWc (cov_one adE)) θ 0 k, tSymbol_sub hWc (cov_one adE) 0 k,
      tSymbol_oneZr, msym_eq hWc]
    push_cast; module
  rw [e]
  refine pd_affine (hpd k).1 fun l => ?_
  obtain ⟨h1, h2⟩ := eig_mem hed hpd k l
  set x := (hpd k).1.eigenvalues l
  rcases le_or_gt θ 0 with h | h
  · nlinarith [hθ.1]
  · rcases le_or_gt θ 1 with h' | h'
    · nlinarith
    · nlinarith [hθ.2]

omit [DecidableEq ι] in
theorem posCov_pd {O : TKernel ι ι} (hO : M2.IsPosCov adE O) :
    ∀ Oz, O.IsCovariantWith adE adE Oz → ∀ k, (tSymbol Oz 0 k).PosDef := by
  obtain ⟨Oz0, hc0, -, hp⟩ := hO
  intro Oz hOz k
  rw [coef_unique hOz hc0]; exact hp k

/-- **`θ ↦ Re f((1-θ) + θ𝒲)` is a differentiable family on `[0,1]`**, differentiable at every `θ ∈ [0,1]`. -/
theorem path_family [Nonempty ι] {W : TKernel ι ι} (hW : M2.IsPosCov adE W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re}) :
    M2.IsCovDiffFamily adE adE (fun s => ((pathK W s).holoC f).re)
      (M2.tkDeriv fun s => ((pathK W s).holoC f).re) (Icc 0 1) ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ n y y' i j, DifferentiableAt ℝ (fun s => ((pathK W s).holoC f).re n y y' i j) θ := by
  obtain ⟨δ, hδ, hpos⟩ := pathK_pd hW
  have hF := affine_family (isCov_one (adE := adE)) (isCov_sub ⟨_, hW.choose_spec.1⟩ isCov_one) (-δ) (1 + δ)
  rw [show (fun θ : ℝ => TKernel.one + θ • (W - TKernel.one)) = pathK W from funext fun θ => (pathK_eq W θ).symm]
    at hF
  exact holo_re_family (by linarith) hF (fun s hs => posCov_pd (hpos s hs)) hf (by linarith) (by linarith)

end YMFlow.M2.Proofs.DetInterp
