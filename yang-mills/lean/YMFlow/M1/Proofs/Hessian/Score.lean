module

public import YMFlow.M1.Proofs.Hessian.Lin
public import YMFlow.M1.Proofs.Hessian.Slice

/-!
# Hessian, helper: the scores `φ_i`, `φ_{12}` as functions of a coarse field `q`

For a coarse field `q` of `SU(N)` the sum `Σ_f ρ(exp(sβ_f(t)) q_f⁻¹) = Gs (τ_q) b e X t` with
`τ_q(f) = Y ↦ Re tr(exp(sY) q_f⁻¹)/N`. The first and second derivatives at `t = 0` are continuous in
`q`, bounded by `N(√N s)` and `N(√N s)²`, and depend on `q` only through `q(e_0)`, `q(e_1)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Frobenius

namespace YMFlow.M1.Hessian

variable {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The scalar functions `τ_q(f)`. -/
def tauq (N : ℕ) (s : ℝ) (q : ι → SU N) (f : ι) : Lie N → ℝ := tau N s (cinv (q f))

omit [Fintype ι] [DecidableEq ι] in
theorem tauq_contDiff {s : ℝ} (hs : TBounds N s) (q : ι → SU N) (f : ι) :
    ContDiff ℝ 2 (tauq N s q f) := contDiff_tau hs _

/-- `Σ_f ρ(exp(sβ_f(t)) q_f⁻¹) = Gs (τ_q) b e X t`. -/
theorem Gs_tauq (s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (q : ι → SU N)
    (t : Fin 2 → ℝ) :
    Gs (tauq N s q) b e X t = ∑ f, rho (expSU (s • beta b e X f t) * (q f)⁻¹) := by
  simp only [Gs, tauq, tau, rho_mul_inv, cinv, Tm]

/-- `α ∂_a Gs` at `t = 0`. -/
def Phi1 (α s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (a : Fin 2)
    (q : ι → SU N) : ℝ :=
  α * dGL (tauq N s q) b e X 0 (Pi.single a 1)

/-- `α ∂_a ∂_j Gs` at `t = 0`. -/
def Phi2 (α s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (a j : Fin 2)
    (q : ι → SU N) : ℝ :=
  α * d2GL (tauq N s q) b e X j 0 (Pi.single a 1)

theorem continuous_cinv : Continuous (fun q : SU N => cinv q) := by
  unfold cinv
  exact continuous_subtype_val.comp continuous_inv

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_fderiv_tauq {s : ℝ} (hs : TBounds N s) (Y Z : Lie N) (f : ι) :
    Continuous fun q : ι → SU N => fderiv ℝ (tauq N s q f) Y Z := by
  have := continuous_iteratedFDeriv_tau hs 1 (by norm_num) Y ![Z]
  have e : ∀ q : ι → SU N, fderiv ℝ (tauq N s q f) Y Z =
      iteratedFDeriv ℝ 1 (tau N s (cinv (q f))) Y ![Z] := fun q => by simp [tauq]
  simp_rw [e]
  exact this.comp (continuous_cinv.comp (continuous_apply f))

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_fderiv2_tauq {s : ℝ} (hs : TBounds N s) (Y Z Z' : Lie N) (f : ι) :
    Continuous fun q : ι → SU N => fderiv ℝ (fderiv ℝ (tauq N s q f)) Y Z Z' := by
  have := continuous_iteratedFDeriv_tau hs 2 le_rfl Y ![Z, Z']
  have e : ∀ q : ι → SU N, fderiv ℝ (fderiv ℝ (tauq N s q f)) Y Z Z' =
      iteratedFDeriv ℝ 2 (tau N s (cinv (q f))) Y ![Z, Z'] := fun q => by
    rw [iteratedFDeriv_two_apply]; simp [tauq]
  simp_rw [e]
  exact this.comp (continuous_cinv.comp (continuous_apply f))

theorem continuous_Phi1 {s : ℝ} (hs : TBounds N s) (α : ℝ) (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (a : Fin 2) : Continuous (Phi1 α s b e X a) := by
  unfold Phi1
  refine continuous_const.mul ?_
  simp_rw [dGL_single]
  exact (continuous_finsetSum _ fun f _ => continuous_fderiv_tauq hs _ _ f).neg

theorem continuous_Phi2 {s : ℝ} (hs : TBounds N s) (α : ℝ) (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (a j : Fin 2) : Continuous (Phi2 α s b e X a j) := by
  unfold Phi2
  refine continuous_const.mul ?_
  simp_rw [d2GL_single]
  exact (continuous_finsetSum _ fun f _ => continuous_fderiv2_tauq hs _ _ _ f).neg

theorem continuous_Gs_tauq {s : ℝ} (b : ι → Lie N) (e : Fin 2 → ι)
    (X : Fin 2 → Lie N) (t : Fin 2 → ℝ) :
    Continuous fun q : ι → SU N => Gs (tauq N s q) b e X t := by
  unfold Gs tauq tau
  refine continuous_finsetSum _ fun f _ => continuous_const.sub ?_
  exact (continuous_lam_left _).comp (continuous_cinv.comp (continuous_apply f))

omit [Fintype ι] [DecidableEq ι] in
/-- The bounds for the derivatives of `τ_q(f)`. -/
theorem bounds_tauq {s : ℝ} (hs : TBounds N s) (q : ι → SU N) (f : ι) (Y : Lie N) :
    (∀ Z : Lie N, ‖Z‖ ≤ 1 → |fderiv ℝ (tauq N s q f) Y Z| ≤ N * (Real.sqrt N * s)) ∧
    ∀ Z Z' : Lie N, ‖Z‖ ≤ 1 → ‖Z'‖ ≤ 1 →
      |fderiv ℝ (fderiv ℝ (tauq N s q f)) Y Z Z'| ≤ N * (Real.sqrt N * s) ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_iteratedFDeriv_tau hs (cinv_mem (q f)) Y
  refine ⟨fun Z hZ => ?_, fun Z Z' hZ hZ' => ?_⟩
  · have := h1 ![Z] (fun i => by simpa using hZ)
    simpa [tauq] using this
  · have := h2 ![Z, Z'] (fun i => by fin_cases i <;> simpa using ‹_›)
    rw [iteratedFDeriv_two_apply] at this
    simpa [tauq] using this

theorem abs_Phi1_le {s : ℝ} (hs : TBounds N s) {α : ℝ} (hα : 0 ≤ α) (b : ι → Lie N)
    (e : Fin 2 → ι) (X : Fin 2 → Lie N) (hX : ∀ i, ‖X i‖ ≤ 1) (a : Fin 2) (q : ι → SU N) :
    |Phi1 α s b e X a q| ≤ α * (N * (Real.sqrt N * s)) := by
  unfold Phi1
  rw [abs_mul, abs_of_nonneg hα]
  refine mul_le_mul_of_nonneg_left ?_ hα
  exact abs_dGL_single_le b e X (fun f Y Z hZ => (bounds_tauq hs q f Y).1 Z hZ) hX 0 a

theorem abs_Phi2_le {s : ℝ} (hs : TBounds N s) {α : ℝ} (hα : 0 ≤ α) (b : ι → Lie N)
    (e : Fin 2 → ι) (X : Fin 2 → Lie N) (hX : ∀ i, ‖X i‖ ≤ 1) (a j : Fin 2) (q : ι → SU N) :
    |Phi2 α s b e X a j q| ≤ α * (N * (Real.sqrt N * s) ^ 2) := by
  unfold Phi2
  rw [abs_mul, abs_of_nonneg hα]
  refine mul_le_mul_of_nonneg_left ?_ hα
  exact abs_d2GL_single_le b e X (fun f Y Z Z' hZ hZ' => (bounds_tauq hs q f Y).2 Z Z' hZ hZ') hX 0 j a

theorem Phi1_congr (α s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (a : Fin 2)
    {q q' : ι → SU N} (h : ∀ i, q (e i) = q' (e i)) : Phi1 α s b e X a q = Phi1 α s b e X a q' := by
  unfold Phi1
  rw [dGL_single_congr b e X (τ' := tauq N s q') (fun i => by simp [tauq, h i]) 0 a]

theorem Phi2_congr (α s : ℝ) (b : ι → Lie N) (e : Fin 2 → ι) (X : Fin 2 → Lie N) (a j : Fin 2)
    {q q' : ι → SU N} (h : ∀ i, q (e i) = q' (e i)) :
    Phi2 α s b e X a j q = Phi2 α s b e X a j q' := by
  unfold Phi2
  rw [d2GL_single_congr b e X (τ' := tauq N s q') (fun i => by simp [tauq, h i]) 0 j a]

end YMFlow.M1.Hessian
