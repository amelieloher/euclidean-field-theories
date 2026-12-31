module

public import YMFlow.M2.Statements.OneLoop
public import YMFlow.Lib.SUChart.SUChart04
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Misc.Misc17
public import YMFlow.Lib.Misc.Misc18
public import YMFlow.Lib.Misc.Misc22
public import YMFlow.Lib.Misc.Misc24
public import YMFlow.Lib.Taylor.Taylor05
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# p.oneloop (Proposition 11.6): `a_{∞,1} = -κ log b`

The limit `η → 0⁺` of `[t²] Tr log(𝒞⁻¹ + η²)` is computed twice: by l.determinant
and l.slope (a mean value argument on `[η, bη]`), and by continuity at `η = 0` (l.covariant (iii) for the
family `𝒞⁻¹ + s`, `s ∈ [0,1]`, whose symbols at `t = 0` are positive definite by x.covops).
-/

public section

noncomputable section

open Filter Topology Set
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.OneLoop

open YMFlow YMFlow.M2

/-- The mean value step: `E η - E(bη) → -κ log b` as `η → 0⁺` when `|ηE'(η) - κ| ≤ Cη` on `(0,1]`. -/
private theorem slope_tendsto (E : ℝ → ℝ) (b κ C : ℝ) (hb : 1 ≤ b)
    (hE : ∀ η : ℝ, 0 < η → η ≤ 1 → DifferentiableAt ℝ E η ∧ |η * deriv E η - κ| ≤ C * η) :
    Tendsto (fun η => E η - E (b * η)) (𝓝[>] 0) (𝓝 (-(κ * Real.log b))) := by
  set g : ℝ → ℝ := fun x => E x - κ * Real.log x with hg
  have hb0 : 0 < b := by linarith
  -- the bound `|g(bη) - g(η)| ≤ C (b - 1) η` for `0 < η`, `bη ≤ 1`
  have key : ∀ η : ℝ, 0 < η → b * η ≤ 1 → |g (b * η) - g η| ≤ C * ((b - 1) * η) := by
    intro η hη hbη
    have hηb : η ≤ b * η := by nlinarith
    have hsub : ∀ x ∈ Icc η (b * η), 0 < x ∧ x ≤ 1 := fun x hx =>
      ⟨lt_of_lt_of_le hη hx.1, hx.2.trans hbη⟩
    have hder : ∀ x ∈ Icc η (b * η), HasDerivAt g (deriv E x - κ * x⁻¹) x := by
      intro x hx
      obtain ⟨hx0, hx1⟩ := hsub x hx
      exact (hE x hx0 hx1).1.hasDerivAt.sub ((Real.hasDerivAt_log hx0.ne').const_mul κ)
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (C := C) (s := Icc η (b * η)) (f := g)
      (fun x hx => (hder x hx).differentiableAt) (fun x hx => by
        obtain ⟨hx0, hx1⟩ := hsub x hx
        rw [(hder x hx).deriv, Real.norm_eq_abs]
        have e : deriv E x - κ * x⁻¹ = (x * deriv E x - κ) / x := by field_simp
        rw [e, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
        exact (hE x hx0 hx1).2) (convex_Icc _ _) ⟨le_rfl, hηb⟩ ⟨hηb, le_rfl⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hηb)] at h
    calc |g (b * η) - g η| ≤ C * (b * η - η) := h
      _ = C * ((b - 1) * η) := by ring
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η ∧ b * η ≤ 1 := by
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < b⁻¹ :=
      nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.2 hb0))
    filter_upwards [self_mem_nhdsWithin, h1] with η hη hη1
    refine ⟨hη, ?_⟩
    have := mul_lt_mul_of_pos_left hη1 hb0
    rw [mul_inv_cancel₀ hb0.ne'] at this
    exact this.le
  have hlim : Tendsto (fun η => C * ((b - 1) * η)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => C * ((b - 1) * η)) (𝓝 0) (𝓝 (C * ((b - 1) * 0))) :=
      ((continuous_const.mul continuous_id).const_mul C).tendsto 0 |>.congr fun _ => rfl
    simpa using this.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun η => g (b * η) - g η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero_norm' (hev.mono fun η hη => by rw [Real.norm_eq_abs]; exact key η hη.1 hη.2) hlim
  have hEq : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      -(κ * Real.log b) - (g (b * η) - g η) = E η - E (b * η) := by
    filter_upwards [hev] with η hη
    simp only [hg]
    rw [Real.log_mul hb0.ne' hη.1.ne']
    ring
  have := (tendsto_const_nhds (x := -(κ * Real.log b))).sub hsq
  rw [sub_zero] at this
  exact this.congr' hEq

/-- `|oneZr z n i j| ≤ e^{-c|z|}`: the coefficients of `1` vanish off `z = 0`. -/
private theorem abs_oneZr_le {ι : Type} [DecidableEq ι] (c : ℝ) (z : Pt ℤ) (n : Fin 3) (i j : ι) :
    |Lib.Misc.oneZr z n i j| ≤ Real.exp (-(c * pdist z 0)) := by
  simp only [Lib.Misc.oneZr]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [Lib.LatticeSym.pdist_self' 0, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero,
      Matrix.one_apply]
    split_ifs <;> simp
  · simp only [Matrix.zero_apply, abs_zero]
    positivity

/-- The family `O + s·1`, `s ∈ [0,1]`, is a differentiable family of covariant `t`-kernels. -/
private theorem family {ι : Type} [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ) (O : TKernel ι ι)
    {Oz : Pt ℤ → Fin 3 → Matrix ι ι ℝ} (hOz : O.IsCovariantWith adE adE Oz) :
    IsCovDiffFamily adE adE (fun s : ℝ => O + s • (TKernel.one : TKernel ι ι)) (fun _ => TKernel.one)
      (Icc 0 1) := by
  obtain ⟨c, C, hc, hbd⟩ := hOz.2.1
  refine ⟨fun s z n => Oz z n + s • Lib.Misc.oneZr z n, fun _ => Lib.Misc.oneZr, c, |C| + 1, hc,
    fun s _ => ⟨Lib.Misc.cov_add hOz (Lib.Misc.cov_smul s (Lib.Misc.cov_one adE)),
      Lib.Misc.cov_one adE⟩, fun s hs z n i j => ⟨?_, ?_⟩, fun s _ n y y' i j => ?_⟩
  · have h1 := abs_oneZr_le (ι := ι) c z n i j
    have h2 := hbd z n i j
    have he := Real.exp_pos (-(c * pdist z 0))
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc |Oz z n i j + s * Lib.Misc.oneZr z n i j|
        ≤ |Oz z n i j| + |s * Lib.Misc.oneZr z n i j| := abs_add_le _ _
      _ ≤ C * Real.exp (-(c * pdist z 0)) + Real.exp (-(c * pdist z 0)) := by
        refine add_le_add h2 ?_
        rw [abs_mul, abs_of_nonneg hs.1]
        nlinarith [abs_nonneg (Lib.Misc.oneZr z n i j), hs.2]
      _ ≤ (|C| + 1) * Real.exp (-(c * pdist z 0)) := by nlinarith [le_abs_self C]
  · have h1 := abs_oneZr_le (ι := ι) c z n i j
    have he := Real.exp_pos (-(c * pdist z 0))
    nlinarith [abs_nonneg C]
  · have h := ((hasDerivAt_id s).mul_const (TKernel.one n y y' i j : ℝ)).const_add (O n y y' i j)
    simp only [id, one_mul] at h
    exact h.hasDerivWithinAt

/-- **Continuity at `η = 0`** (11:459): for `O` covariant, self-adjoint, with `Ô_0(k) ≥ c₀ > 0`,
`[t²] Tr log(O + η²) → [t²] Tr log O` as `η → 0⁺`, by the trace derivative of l.covariant (iii). -/
private theorem trLog_tendsto {ι : Type} [Fintype ι] [DecidableEq ι] (adE : Matrix ι ι ℝ)
    (hA : adE.transpose = -adE) (h3 : Covariant.Part3) (O : TKernel ι ι) (hO : IsCov adE adE O)
    (hadj : O.adj = O) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ Pz, O.IsCovariantWith adE adE Pz →
      ∀ k, (tSymbol Pz 0 k - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    Tendsto (fun η : ℝ => (O + (η ^ 2) • (TKernel.one : TKernel ι ι)).trLog 2) (𝓝[>] 0)
      (𝓝 (O.trLog 2)) := by
  obtain ⟨Oz, hOz⟩ := hO
  set F : ℝ → TKernel ι ι := fun s => O + s • (TKernel.one : TKernel ι ι) with hF
  have hgood : ∀ θ ∈ Icc (0 : ℝ) 1, (F θ).adj = F θ ∧
      ∀ Pz, (F θ).IsCovariantWith adE adE Pz → ∀ k, (tSymbol Pz 0 k).PosDef := by
    intro θ hθ
    refine ⟨by rw [hF, Lib.SUChart.adj_add, Lib.Misc.adj_smul, Lib.Misc.adj_one, hadj], fun Pz hP k => ?_⟩
    rw [Lib.Misc.coef_unique hP (Lib.Misc.cov_add hOz (Lib.Misc.cov_smul θ (Lib.Misc.cov_one adE))),
      Lib.Misc.tSymbol_lin hOz (Lib.Misc.cov_one adE) θ 0 k, Lib.Misc.tSymbol_oneZr]
    have e : tSymbol Oz 0 k + (θ : ℂ) • (1 : Matrix ι ι ℂ) =
        (tSymbol Oz 0 k - (c₀ : ℂ) • (1 : Matrix ι ι ℂ)) + ((c₀ + θ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      push_cast; module
    rw [e]
    exact Matrix.PosDef.posSemidef_add (hpos Oz hOz k)
      (Matrix.PosDef.one.smul (Complex.zero_lt_real.2 (by linarith [hθ.1])))
  have hd := h3.2.2.2 ι adE hA F (fun _ => TKernel.one) (Icc 0 1) (convex_Icc 0 1)
    (family adE O hOz) hgood 0 ⟨le_rfl, zero_le_one⟩ 2
  have h0 : F 0 = O := by simp [hF]
  have hc : Tendsto (fun s => (F s).trLog 2) (𝓝[Icc 0 1] 0) (𝓝 ((F 0).trLog 2)) :=
    hd.continuousWithinAt
  rw [h0] at hc
  have hsq : Tendsto (fun η : ℝ => η ^ 2) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => η ^ 2) (𝓝 0) (𝓝 ((0 : ℝ) ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, h1] with η hη hη1
      exact ⟨sq_nonneg η, by nlinarith [mem_Ioi.1 hη]⟩
  exact hc.comp hsq

/-- **p.oneloop** (Proposition 11.6). -/
theorem proof : ∀ (N : ℕ) (ε : ℝ) (K : _root_.YMFlow.Construction N ε),
    (_root_.YMFlow.M2.Determinant.Stmt N ε K) → (_root_.YMFlow.M2.Slope.Stmt N ε K) →
    (_root_.YMFlow.M2.FixedField.Stmt N ε K) → (_root_.YMFlow.M2.Covariant.Stmt) →
    (_root_.YMFlow.M2.CovOps.Stmt N ε K) → _root_.YMFlow.M2.OneLoop.Stmt N ε K := by
  intro N ε K hDet hSl hFF hCov hCO q hq Fd
  obtain ⟨X, hX⟩ := Lib.SUChart.lie_unit K.two_le_N
  obtain ⟨c₀, hc₀, hCOX⟩ := hCO q hq Fd
  have hX' := hCOX X hX
  have hT := trLog_tendsto (adFree X K.b) (Lib.Taylor.adFree_transpose X K.b) hCov.2.2.2.1
    (CinvOp K (Fd.Winf 0) X) hX'.1.2.2.2.2.2.1 hX'.2.2.1.2.2 hc₀ hX'.2.2.2.1
  obtain ⟨C, hC⟩ := hSl q hq Fd
  have hb : (1 : ℝ) ≤ K.b := by exact_mod_cast K.b_odd.pos
  have hS := slope_tendsto (regEnergy2 (Fd.Winf 0) X) (K.b : ℝ) (kappa N) C hb (hC X hX)
  have h := tendsto_nhds_unique (hT.sub hS) (hDet q hq Fd X hX)
  rw [hFF.1 q hq Fd X hX]
  linarith

end YMFlow.M2.Proofs.OneLoop
