module

public import YMFlow.M3.Proofs.FieldEnergyS.SymV
public import YMFlow.Lib.SUChart.PJ1
public import YMFlow.Lib.SUChart.SUChart05

/-!
# l.fieldenergy, Part B: the gauge derivative under a gauge transformation

`log(gVg⁻¹) = Ad_g log V` for every `V` (`logSU_conj_all`), `𝒟_{gU}(A)φ = Ad_g 𝒟_U(Ad_g⁻¹A)(Ad_g⁻¹φ)` (`gaugeDerivD_gauge`), and
`𝒟_U(A)φ` is linear in `φ` for small `A` (`gaugeDerivD_lin`).
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical Matrix.Norms.Frobenius

namespace YMFlow.M3.Proofs.FieldEnergyS

open YMFlow.Lib.SUChart (Mat)

variable {N : ℕ}

/-- The conjugation of the matrices. -/
def conjE (g : SU N) : Mat N ≃ₗ[ℝ] Mat N where
  toFun M := (g : Mat N) * M * star (g : Mat N)
  invFun M := star (g : Mat N) * M * (g : Mat N)
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv M := by
    have hu := YMFlow.Lib.SUChart.star_mul_self' g
    show star (g : Mat N) * ((g : Mat N) * M * star (g : Mat N)) * (g : Mat N) = M
    calc _ = star (g : Mat N) * (g : Mat N) * M * (star (g : Mat N) * (g : Mat N)) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hu, Matrix.one_mul, Matrix.mul_one]
  right_inv M := by
    have hu := YMFlow.Lib.SUChart.self_mul_star_SU g
    show (g : Mat N) * (star (g : Mat N) * M * (g : Mat N)) * star (g : Mat N) = M
    calc _ = (g : Mat N) * star (g : Mat N) * M * ((g : Mat N) * star (g : Mat N)) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hu, Matrix.one_mul, Matrix.mul_one]

theorem conj_pow (g : SU N) (M : Mat N) (n : ℕ) :
    ((g : Mat N) * M * star (g : Mat N)) ^ (n + 1) = (g : Mat N) * M ^ (n + 1) * star (g : Mat N) := by
  have hu := YMFlow.Lib.SUChart.star_mul_self' g
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ M (n + 1)]
    calc _ = (g : Mat N) * M ^ (n + 1) * (star (g : Mat N) * (g : Mat N)) * M * star (g : Mat N) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem logSeries_conj (g : SU N) (M : Mat N) :
    logSeries ((g : Mat N) * M * star (g : Mat N)) = (g : Mat N) * logSeries M * star (g : Mat N) := by
  have hu := YMFlow.Lib.SUChart.self_mul_star_SU g
  have h1 := (conjE g).toContinuousLinearEquiv.map_tsum (L := SummationFilter.unconditional ℕ)
    (f := fun k : ℕ => ((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (M - 1) ^ (k + 1))
  refine Eq.trans ?_ h1.symm
  unfold logSeries
  refine tsum_congr fun k => ?_
  have h2 : (g : Mat N) * M * star (g : Mat N) - 1 = (g : Mat N) * (M - 1) * star (g : Mat N) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hu]
  rw [h2, conj_pow]
  show _ = (g : Mat N) * (((-1 : ℂ) ^ k / ((k : ℂ) + 1)) • (M - 1) ^ (k + 1)) * star (g : Mat N)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **`log(gVg⁻¹) = Ad_g log V`** for every `V`. -/
theorem logSU_conj_all (g V : SU N) : logSU (g * V * g⁻¹) = adSU g (logSU V) := by
  have h1 : ((g * V * g⁻¹ : SU N) : Mat N) = (g : Mat N) * (V : Mat N) * star (g : Mat N) := rfl
  show YMFlow.Lib.SUChart.skewL N (logSeries ((g * V * g⁻¹ : SU N) : Mat N)) = adSU g (YMFlow.Lib.SUChart.skewL N (logSeries V))
  rw [h1, logSeries_conj, YMFlow.Lib.SUChart.skewL_conj]

variable {R : Type} [CommRing R]

/-- **The covariance of `𝒟`.** -/
theorem gaugeDerivD_gauge (g : Gauge R N) (U : Field R (SU N)) (A : Field R (Lie N)) (φ : Pt R → Lie N) (e : Link R) :
    gaugeDerivD (gaugeAct g U) A φ e = adSU (g e.1) (gaugeDerivD U (fun e => adSU (g e.1)⁻¹ (A e))
      (fun x => adSU (g x)⁻¹ (φ x)) e) := by
  unfold gaugeDerivD
  have h1 : ∀ s : ℝ, logSU (gaugeAct (fun x => expSU ((-s) • φ x)) (expMul A (gaugeAct g U)) e * (gaugeAct g U e)⁻¹) =
      (YMFlow.Lib.SUChart.adLIE (g e.1)).toContinuousLinearEquiv (logSU (gaugeAct
        (fun x => expSU ((-s) • adSU (g x)⁻¹ (φ x))) (expMul (fun e => adSU (g e.1)⁻¹ (A e)) U) e * (U e)⁻¹)) := fun s => by
    refine Eq.trans ?_ (logSU_conj_all (g e.1) _)
    congr 1
    simp only [gaugeAct, expMul, ← YMFlow.Lib.SUChart.adSU_smul, YMFlow.Lib.SUChart.expSU_adSU]
    group
  simp only [h1]
  have h2 := ((YMFlow.Lib.SUChart.adLIE (g e.1)).toContinuousLinearEquiv).comp_fderiv (x := (0 : ℝ))
    (f := fun s : ℝ => logSU (gaugeAct
        (fun x => expSU ((-s) • adSU (g x)⁻¹ (φ x))) (expMul (fun e => adSU (g e.1)⁻¹ (A e)) U) e * (U e)⁻¹))
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv]
  exact congrArg (fun T : ℝ →L[ℝ] Lie N => T 1) h2

/-- **`𝒟_U(A)φ` is linear in `φ` for small `A`.** -/
theorem gaugeDerivD_lin : ∀ᶠ a in 𝓝 (0 : Lie N), ∀ (U : Field R (SU N)) (A : Field R (Lie N)) (e : Link R), A e = a →
    ∃ T : (Pt R → Lie N) →ₗ[ℝ] Lie N, ∀ φ, gaugeDerivD U A φ e = T φ := by
  obtain ⟨O, hOo, h1O, hO⟩ := YMFlow.Lib.Taylor.exists_good_nhd (N := N)
  have hc : Continuous fun a : Lie N => NormedSpace.exp a.mat :=
    (YMFlow.Lib.SUChart.contDiff_exp_mat (n := ⊤)).continuous.comp (YMFlow.Lib.SUChart.iota N).continuous
  have h0 : NormedSpace.exp (0 : Lie N).mat = (1 : Mat N) := by
    rw [YMFlow.Lib.SUChart.mat_zero, NormedSpace.exp_zero]
  have h1 : ∀ᶠ a : Lie N in 𝓝 0, NormedSpace.exp a.mat ∈ O := by
    refine hc.continuousAt.eventually (hOo.mem_nhds ?_)
    show NormedSpace.exp (0 : Lie N).mat ∈ O
    rw [h0]; exact h1O
  filter_upwards [h1] with a ha U A e hA
  set L := fderiv ℝ (logSeries : Mat N → Mat N) (NormedSpace.exp a.mat)
  have hL : HasFDerivAt (logSeries : Mat N → Mat N) L (NormedSpace.exp a.mat) :=
    (((hO _ ha).1).differentiableAt (by simp)).hasFDerivAt
  set W : Mat N := ((U e : SU N) : Mat N)
  set ι := YMFlow.Lib.SUChart.iota N
  let T₀ : (Pt R → Lie N) →ₗ[ℝ] Mat N :=
    { toFun := fun φ => -(ι (φ e.1)) * NormedSpace.exp a.mat + NormedSpace.exp a.mat * W * ι (φ e.tgt) * star W
      map_add' := fun φ ψ => by simp only [Pi.add_apply, map_add]; noncomm_ring
      map_smul' := fun r φ => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add, neg_mul, smul_neg, Matrix.smul_mul, Matrix.mul_smul] }
  let T : (Pt R → Lie N) →ₗ[ℝ] Lie N := (((YMFlow.Lib.SUChart.skewL N).comp L).toLinearMap).comp T₀
  refine ⟨T, fun φ => ?_⟩
  have hu : W * star W = 1 := YMFlow.Lib.SUChart.self_mul_star_SU (U e)
  have hM : ∀ s : ℝ, ((gaugeAct (fun x => expSU ((-s) • φ x)) (expMul A U) e * (U e)⁻¹ : SU N) : Mat N) =
      NormedSpace.exp (s • -(φ e.1).mat) * (NormedSpace.exp a.mat * W) * NormedSpace.exp (s • (φ e.tgt).mat) * star W := by
    intro s
    have e1 : (expSU ((-s) • φ e.tgt))⁻¹ = expSU (s • φ e.tgt) := by
      rw [← YMFlow.Lib.SUChart.expSU_neg, neg_smul, neg_neg]
    simp only [gaugeAct, expMul, e1, hA]
    show NormedSpace.exp ((-s) • (φ e.1).mat) * _ * _ * _ = _
    rw [neg_smul, ← smul_neg]
    rfl
  have hE := fun B : Mat N => hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  have hD := (((hE (-(φ e.1).mat)).mul_const (NormedSpace.exp a.mat * W)).mul (hE (φ e.tgt).mat)).mul_const (star W)
  have hval : (NormedSpace.exp ((0 : ℝ) • -(φ e.1).mat) * -(φ e.1).mat * (NormedSpace.exp a.mat * W) *
      NormedSpace.exp ((0 : ℝ) • (φ e.tgt).mat) + NormedSpace.exp ((0 : ℝ) • -(φ e.1).mat) * (NormedSpace.exp a.mat * W) *
        (NormedSpace.exp ((0 : ℝ) • (φ e.tgt).mat) * (φ e.tgt).mat)) * star W = T₀ φ := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.add_mul]
    show _ = -(φ e.1).mat * NormedSpace.exp a.mat + _
    congr 1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hv : NormedSpace.exp ((0 : ℝ) • -(φ e.1).mat) * (NormedSpace.exp a.mat * W) *
      NormedSpace.exp ((0 : ℝ) • (φ e.tgt).mat) * star W = NormedSpace.exp a.mat := by
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  have hL' := hL
  rw [← hv] at hL'
  have h3 := (YMFlow.Lib.SUChart.skewL N).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hL'.comp_hasDerivAt (0 : ℝ) hD)
  have h4 : (fun s : ℝ => logSU (gaugeAct (fun x => expSU ((-s) • φ x)) (expMul A U) e * (U e)⁻¹)) =
      fun s => YMFlow.Lib.SUChart.skewL N (logSeries (NormedSpace.exp (s • -(φ e.1).mat) * (NormedSpace.exp a.mat * W) *
        NormedSpace.exp (s • (φ e.tgt).mat) * star W)) := by
    funext s
    rw [← hM]
    rfl
  unfold gaugeDerivD
  rw [h4]
  exact h3.deriv.trans (congrArg (fun M : Mat N => YMFlow.Lib.SUChart.skewL N (L M)) hval)

end YMFlow.M3.Proofs.FieldEnergyS
