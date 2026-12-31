module

public import YMFlow.Paper.Defs.AppB
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Laplace.RY1

/-!
# The gauge action in the chart `X ↦ exp(X)U` (B:17, B:23)

For a fine field `U` and a gauge transformation `g`, `gam U g X` is the field with
`exp(gam U g X)U = g·(exp(X)U)`: `(gam U g X)_e = log(g_x e^{X_e} U_e g_y⁻¹ U_e⁻¹)` (`e = (x, y)`). The identities
of this file hold where the logarithms invert the exponentials (hypotheses `expSU (logSU V) = V`):
* `gam_gam`: `Γ_g ∘ Γ_h = Γ_{gh}`; `gam_one`: `Γ_1 = id`;
* `Gm U ψ X = Γ_{exp(-ψ)}(X)`, whose derivative along `s ↦ sφ` at `0` is `𝒟_U(X)φ` (`gaugeDerivD_eq`);
* `gam_Gm`: `Γ_g ∘ Γ_{exp(-ψ)} = Γ_{exp(-Ad_g ψ)} ∘ Γ_g`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.VacuumGraphs

open YMFlow.Lib.Laplace (gam garg garg_eq gexp)

open YMFlow

variable {N : ℕ} {L : ℕ+} (U : Field (Torus L) (SU N))

/-- `Γ_{exp(-ψ)}(X)`. -/
def Gm (ψ : Pt (Torus L) → Lie N) (X : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  gam U (gexp ψ) X

/-- `Ad_g ψ`, pointwise. -/
def adG (g : Gauge (Torus L) N) (ψ : Pt (Torus L) → Lie N) : Pt (Torus L) → Lie N := fun x => adSU (g x) (ψ x)

theorem expMul_gam {g : Gauge (Torus L) N} {X : Field (Torus L) (Lie N)}
    (h : ∀ e, expSU (logSU (garg U g X e)) = garg U g X e) :
    expMul (gam U g X) U = gaugeAct g (expMul X U) := by
  funext e
  simp only [expMul, gam]
  rw [h e, garg, inv_mul_cancel_right]

theorem garg_gam (g h : Gauge (Torus L) N) (X : Field (Torus L) (Lie N)) (e : Link (Torus L))
    (hh : expSU (logSU (garg U h X e)) = garg U h X e) :
    garg U g (gam U h X) e = garg U (g * h) X e := by
  rw [garg_eq, gam, hh, garg_eq, garg_eq]
  simp only [Pi.mul_apply, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]

/-- **`Γ_g ∘ Γ_h = Γ_{gh}`**. -/
theorem gam_gam (g h : Gauge (Torus L) N) (X : Field (Torus L) (Lie N))
    (hh : ∀ e, expSU (logSU (garg U h X e)) = garg U h X e) :
    gam U g (gam U h X) = gam U (g * h) X := by
  funext e
  simp only [gam]
  rw [garg_gam U g h X e (hh e)]

/-- **`Γ_1 = id`** where `log ∘ exp = id`. -/
theorem gam_one (X : Field (Torus L) (Lie N)) (hX : ∀ e, logSU (expSU (X e)) = X e) :
    gam U 1 X = X := by
  funext e
  simp only [gam, garg_eq, Pi.one_apply, one_mul, inv_one, mul_one, mul_inv_cancel_right, hX e]

theorem gexp_zero : gexp (0 : Pt (Torus L) → Lie N) = 1 := by
  funext x
  simp only [gexp, Pi.zero_apply, neg_zero, Pi.one_apply]
  exact YMFlow.Lib.SUChart.expSU_zero'

/-- `𝒟_U(A)φ` is the derivative of `s ↦ Γ_{exp(-sφ)}(A)` at `0`. -/
theorem gaugeDerivD_eq (A : Field (Torus L) (Lie N)) (φ : Pt (Torus L) → Lie N) :
    gaugeDerivD U A φ = fun e => deriv (fun s : ℝ => Gm U (s • φ) A e) 0 := by
  funext e
  unfold gaugeDerivD Gm gam garg gexp
  congr 1
  funext s
  congr 3
  funext x
  simp only [Pi.smul_apply, neg_smul]

/-- `g e^{-ψ} = e^{-Ad_g ψ} g` pointwise. -/
theorem mul_gexp (g : Gauge (Torus L) N) (ψ : Pt (Torus L) → Lie N) :
    g * gexp ψ = gexp (adG g ψ) * g := by
  funext x
  simp only [Pi.mul_apply, gexp, adG]
  rw [YMFlow.Lib.SUChart.mul_expSU, YMFlow.Lib.SUChart.adSU_neg]

/-- **`Γ_g ∘ Γ_{exp(-ψ)} = Γ_{exp(-Ad_g ψ)} ∘ Γ_g`** where the logarithms invert the exponentials. -/
theorem gam_Gm (g : Gauge (Torus L) N) (ψ : Pt (Torus L) → Lie N) (X : Field (Torus L) (Lie N))
    (h1 : ∀ e, expSU (logSU (garg U (gexp ψ) X e)) = garg U (gexp ψ) X e)
    (h2 : ∀ e, expSU (logSU (garg U g X e)) = garg U g X e) :
    gam U g (Gm U ψ X) = Gm U (adG g ψ) (gam U g X) := by
  unfold Gm
  rw [gam_gam U g _ X h1, gam_gam U _ g X h2, mul_gexp]

end YMFlow.M3.Proofs.VacuumGraphs
