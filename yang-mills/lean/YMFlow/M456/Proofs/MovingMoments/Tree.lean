module

public import YMFlow.M456.Statements.Common
public import YMFlow.Lib.SUChart.SUChart02
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.Graphs.RW1
public import YMFlow.Lib.Misc.PJ1

/-!
# l.movingmoments: the field `𝖵` and the transfer to `U^♮` (13:262-268)

`Ad_g B` for a gauge transformation `g` and a field of the Lie algebra (`adField`), and
`g(e^{B}U) = e^{Ad_g B}(gU)`. Hence the derivatives and Hessians of a function invariant under `g` at `U` in
the direction `B` are those at `gU` in the direction `Ad_g B`. The tree gauge of a cube is `1` at its root
(library `YMFlow.Lib.Graphs.treeGauge_root`). The field `𝖵(U)_e = c Ad_{g_U(x)}^{-1}F_e` (13:264) with
`Ad_{g_U}𝖵(U) = cF` (13:268): the derivatives along `𝖵(U)` at `U` of a function invariant under the gauge
transformations with `g(z) = 1` are those along `cF` at `U^♮`.
The finite set of the internal links of `Y_r` (library `boxLinks`), the field `F` on the torus of a
field of `ℤ⁴` supported in `Y_r` (`torusF`) and the pairing with it.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M456.Proofs.MovingMoments

open YMFlow YMFlow.M456 YMFlow.Lib.SUChart

variable {N : ℕ} {L : ℕ+}

/-! ## The adjoint action on fields -/

/-- `(Ad_g B)_e = Ad_{g(x)} B_e`, `x` the initial point of `e`. -/
def adField (g : Gauge (Torus L) N) (B : Field (Torus L) (Lie N)) : Field (Torus L) (Lie N) :=
  fun e => adSU (g e.1) (B e)

theorem adField_smul (g : Gauge (Torus L) N) (t : ℝ) (B : Field (Torus L) (Lie N)) :
    adField g (t • B) = t • adField g B := by
  funext e
  simp only [adField, Pi.smul_apply, adSU_smul]

/-- `g(e^{B}U) = e^{Ad_g B}(gU)`. -/
theorem gaugeAct_hsExpMul (g : Gauge (Torus L) N) (B : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) :
    gaugeAct g (HS.expMul B U) = HS.expMul (adField g B) (gaugeAct g U) := by
  funext e
  simp only [gaugeAct, HS.expMul, adField, expSU_adSU]
  group

theorem vDeriv_gauge {Φ : Field (Torus L) (SU N) → ℝ} {g : Gauge (Torus L) N}
    (hΦ : ∀ W, Φ (gaugeAct g W) = Φ W) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vDeriv Φ U B = HS.vDeriv Φ (gaugeAct g U) (adField g B) := by
  unfold HS.vDeriv
  congr 1
  funext t
  rw [← hΦ, gaugeAct_hsExpMul, adField_smul]

theorem vHess_gauge {Φ : Field (Torus L) (SU N) → ℝ} {g : Gauge (Torus L) N}
    (hΦ : ∀ W, Φ (gaugeAct g W) = Φ W) (U : Field (Torus L) (SU N)) (B : Field (Torus L) (Lie N)) :
    HS.vHess Φ U B = HS.vHess Φ (gaugeAct g U) (adField g B) := by
  unfold HS.vHess
  congr 1
  funext t
  rw [← hΦ, gaugeAct_hsExpMul, adField_smul]

/-! ## The field `𝖵` -/

/-- `𝖵(U)_e = c Ad_{g_U(x)}^{-1} F_e` (13:264), `g_U` the tree gauge of the cube of radius `R` rooted at
`z`, `x` the initial point of `e`; for `c = α^{-1/2}` and `F` the field of `f̃_{p,ξ}`. -/
def Vf (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    Field (Torus L) (Lie N) :=
  fun e => c • adSU (torusTreeGauge z R U e.1)⁻¹ (F e)

theorem adField_Vf (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) : adField (torusTreeGauge z R U) (Vf c z R F U) = c • F := by
  funext e
  simp only [adField, Vf, adSU_smul, adSU_adSU_inv, Pi.smul_apply]

/-- 13:268: the derivative along `𝖵(U)` at `U` of a function invariant under the gauge transformations with
`g(z) = 1` is the derivative along `cF` at `U^♮`. -/
theorem vDeriv_Vf {Φ : Field (Torus L) (SU N) → ℝ} {z : Pt (Torus L)}
    (hΦ : ∀ g : Gauge (Torus L) N, g z = 1 → ∀ W, Φ (gaugeAct g W) = Φ W) (c : ℝ) (R : ℕ)
    (F : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    HS.vDeriv Φ U (Vf c z R F U) = HS.vDeriv Φ (rootedField z R U) (c • F) := by
  rw [vDeriv_gauge (hΦ _ (YMFlow.Lib.Graphs.treeGauge_root z R U)), adField_Vf]
  rfl

/-- 13:268: the same for the Hessian of a gauge invariant function. -/
theorem vHess_Vf {Φ : Field (Torus L) (SU N) → ℝ} (hΦ : GaugeInv Φ) (c : ℝ) (z : Pt (Torus L))
    (R : ℕ) (F : Field (Torus L) (Lie N)) (U : Field (Torus L) (SU N)) :
    HS.vHess Φ U (Vf c z R F U) = HS.vHess Φ (rootedField z R U) (c • F) := by
  rw [vHess_gauge (g := torusTreeGauge z R U) (fun W => hΦ _ W), adField_Vf]
  rfl

theorem norm_Vf (c : ℝ) (z : Pt (Torus L)) (R : ℕ) (F : Field (Torus L) (Lie N))
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) : ‖Vf c z R F U e‖ = |c| * ‖F e‖ := by
  rw [Vf, norm_smul, Real.norm_eq_abs]
  rw [norm_adSU]

/-! ## The internal links of `Y_r` and fields of the torus -/

/-- The field of the torus `Σ_{e ∈ Y_r} f_e` at the links `z + e` (`linkAt`). -/
def torusF (z : Pt (Torus L)) (r : ℕ) (f : Field ℤ (Lie N)) : Field (Torus L) (Lie N) :=
  ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, Pi.single (linkAt z e) (f e)

/-- `Σ_e ⟨G_e, F_e⟩ = Σ_{e ∈ Y_r} ⟨G_{z+e}, f_e⟩`. -/
theorem sum_inner_torusF (z : Pt (Torus L)) (r : ℕ) (f : Field ℤ (Lie N))
    (G : Field (Torus L) (Lie N)) :
    ∑ e, inner ℝ (G e) (torusF z r f e) = ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, inner ℝ (G (linkAt z e)) (f e) := by
  simp only [torusF, Finset.sum_apply, inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [Finset.sum_eq_single (linkAt z e₀) (fun e _ he => by rw [Pi.single_eq_of_ne he, inner_zero_right])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]

/-- `⟨h, f⟩ = Σ_{e ∈ Y_r} ⟨h_e, f_e⟩` for `f` supported in `Y_r`. -/
theorem lieInner_eq_box {r : ℕ} (h f : Field ℤ (Lie N)) (hf : ∀ e, ¬ InBox r e → f e = 0) :
    lieInner h f = ∑ e ∈ YMFlow.Lib.Misc.boxLinks r, inner ℝ (h e) (f e) := by
  unfold lieInner
  exact tsum_eq_sum fun e he => by rw [hf e (fun h' => he (YMFlow.Lib.Misc.mem_boxLinks.mpr h')), inner_zero_right]

theorem restrictBox_eq_zero {M : Type} [Zero M] {r : ℕ} (f : Field ℤ M) (e : Link ℤ)
    (he : ¬ InBox r e) : restrictBox r f e = 0 := by
  simp [restrictBox, he]

end YMFlow.M456.Proofs.MovingMoments
