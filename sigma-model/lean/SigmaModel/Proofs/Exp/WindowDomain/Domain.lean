module

public import SigmaModel.Statements.Exp.Prediction
public import SigmaModel.Statements.Exp.Terms
public import SigmaModel.Proofs.Obs.TorusStep.SiteDist
public import SigmaModel.Proofs.Obs.Window.Bounds
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Normed

/-!
# Restricted window domain

`RestrictedWindowDomain`, paper L1156–L1175, L1237–L1248 and L1598–L1602.
-/

public section

open Matrix
open scoped Matrix

namespace SigmaModel
namespace ExpWindowDomain

open scoped MatrixOrder in
private theorem positive_square_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) :
    ∃ S : Matrix ι ι ℝ, S.IsHermitian ∧ IsUnit S ∧ S * S = B := by
  let S := CFC.sqrt B
  have hS : S * S = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  exact ⟨S, (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian,
    isUnit_mul_self_iff.mp (hS.symm ▸ hB.isUnit), hS⟩

open scoped Matrix.Norms.Operator in
private theorem operator_le_rows {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hrow : ∀ i, ∑ j, |U i j| ≤ q) : ‖U‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def]
  have hsup : (Finset.univ.sup fun i : ι => ∑ j, ‖U i j‖₊) ≤ q.toNNReal :=
    Finset.sup_le fun i _ => by
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal q hq]
      simpa only [coe_nnnorm, Real.norm_eq_abs] using hrow i
  exact (NNReal.coe_le_coe.2 hsup).trans_eq (Real.coe_toNNReal q hq)

open scoped Matrix.Norms.Operator in
private theorem covariance_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B C U : Matrix ι ι ℝ} (hB : B.PosDef) (hC : C.IsHermitian)
    (hU : U = B * C - 1) (hnorm : ‖U‖ < 1) : C.PosDef := by
  obtain ⟨S, hS, hunit, hsq⟩ := positive_square_factor hB
  have hQ : (star S * C * S).IsHermitian := isHermitian_conjTranspose_mul_mul S hC
  apply hunit.posDef_star_left_conjugate_iff.mp
  apply hQ.posDef_iff_eigenvalues_pos.mpr
  intro i
  let e : ι → ℝ := hQ.eigenvectorBasis i
  have he : e ≠ 0 := by
    intro hz
    apply hQ.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun hz j
  have hstar : star S = S := hS
  have heig : (S * C * S) *ᵥ e = hQ.eigenvalues i • e := by
    simpa only [hstar, e] using hQ.mulVec_eigenvectorBasis i
  have hlink : U * S = S * (S * C * S) - S := by
    rw [hU, ← hsq]
    noncomm_ring
  have hvec : U *ᵥ (S *ᵥ e) = (hQ.eigenvalues i - 1) • (S *ᵥ e) := by
    rw [mulVec_mulVec, hlink, sub_mulVec, ← mulVec_mulVec, heig, mulVec_smul,
      sub_smul, one_smul]
  have hsv : 0 < ‖S *ᵥ e‖ := norm_pos_iff.mpr fun hz =>
    he (Matrix.mulVec_injective_of_isUnit hunit (hz.trans (Matrix.mulVec_zero _).symm))
  have h := Matrix.linfty_opNorm_mulVec U (S *ᵥ e)
  rw [hvec, norm_smul, Real.norm_eq_abs] at h
  have hlt : |hQ.eigenvalues i - 1| < 1 :=
    (le_of_mul_le_mul_right h hsv).trans_lt hnorm
  linarith [(abs_lt.mp hlt).1]

private theorem restricted_weighted_sum {V : Type*} (S : Finset V) {f g : V → ℝ}
    (hfg : ∀ y, f y ≤ g y) (hg : ∀ y, 0 ≤ g y) (hs : Summable g) :
    ∑' y : S, f y ≤ ∑' y, g y := by
  have hsub : Summable (fun y : S => g y) := Summable.of_finite
  exact (Summable.of_finite.tsum_le_tsum (fun y : S => hfg y) hsub).trans
    (hs.tsum_subtype_le g (S : Set V) hg)

private theorem restrict_kernel {V : Type*} (S : Finset V) {A d : V → V → ℝ}
    {a b P Q p q : ℝ} (hd : ∀ x y, 0 ≤ d x y) (hab : b ≤ a)
    (hA : Bg.KernelBound d a A P Q) (hp : P ≤ p) (hq : Q ≤ q) :
    Bg.KernelBound (fun x y : S => d x y) b (fun x y : S => A x y) p q := by
  have hw x y : Real.exp (b * d x y) * ‖A x y‖ ≤ Real.exp (a * d x y) * ‖A x y‖ :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (hd x y)))
      (norm_nonneg _)
  refine ⟨fun x => ⟨Summable.of_finite, ?_⟩, fun y => ⟨Summable.of_finite, ?_⟩⟩
  · obtain ⟨hs, hb⟩ := hA.1 x
    exact (restricted_weighted_sum S (hw x) (fun y => by positivity) hs).trans (hb.trans hp)
  · obtain ⟨hs, hb⟩ := hA.2 y
    exact (restricted_weighted_sum S (fun x => hw x y) (fun x => by positivity) hs).trans
      (hb.trans hq)

/-- An exponential row budget also bounds the unweighted absolute row. -/
theorem absolute_row_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} {d : ι → ι → ℝ}
    {a p q : ℝ} (hd : ∀ i j, 0 ≤ d i j) (ha : 0 ≤ a)
    (hA : Bg.KernelBound d a A p q) (i : ι) : ∑ j, |A i j| ≤ p := by
  have h := (hA.1 i).2
  rw [tsum_fintype] at h
  refine (Finset.sum_le_sum fun j _ => ?_).trans h
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (mul_nonneg ha (hd i j)))

open scoped Matrix.Norms.Operator in
private theorem unit_one_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) {q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    (hrow : ∀ i, ∑ j, |U i j| ≤ q) : IsUnit (1 + U) := by
  have hnorm : ‖-U‖ < 1 := by
    rw [norm_neg]
    exact (operator_le_rows U hq hrow).trans_lt hq₁
  simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hnorm

private theorem window_cov_isHermitian {V : Type} [DecidableEq V]
    (A d : V → V → ℝ) (E : Finset V) (r v : ℝ) :
    (ObsWindow.covMatrix A d E r v).IsHermitian := by
  change (ObsWindow.covMatrix A d E r v)ᴴ = ObsWindow.covMatrix A d E r v
  apply Matrix.ext
  intro i j
  simp only [conjTranspose_apply, star_trivial, ObsWindow.covMatrix, Matrix.of_apply, windowCov]
  rw [add_comm]

open scoped Matrix.Norms.Operator in
private theorem full_window_posDef {V : Type} [DecidableEq V]
    {A d : V → V → ℝ} {cs Cs a₀ r v a q : ℝ} (E : Finset V)
    (hA : IsWindowPrecision A d cs Cs a₀ r) (hcs : 0 < cs) (hv : 0 ≤ v)
    (hd : ∀ x y, 0 ≤ d x y) (ha : 0 ≤ a) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hU : Bg.KernelBound d a (windowDefect A d E r v) q q) :
    (ObsWindow.covMatrix A d E r v).PosDef := by
  let C := ObsWindow.covMatrix A d E r v
  have hsym : C.IsHermitian := window_cov_isHermitian A d E r v
  let U := ObsWindow.defectMatrix A d E r v
  let dE := fun i j : E => d i j
  have hUE : Bg.KernelBound dE a U q q := by
    change Bg.KernelBound dE a (ObsWindow.defectMatrix A d E r v) q q
    unfold ObsWindow.defectMatrix
    exact restrict_kernel E (d := d) (A := windowDefect A d E r v)
      hd (le_refl a) hU (le_refl q) (le_refl q)
  have hrows : ∀ i : E, ∑ j : E, |U i j| ≤ q :=
    absolute_row_le (A := U) (d := dE) (fun i j : E => hd i j) ha hUE
  have hnorm : ‖U‖ < 1 := (operator_le_rows U hq hrows).trans_lt hq₁
  let B := ObsWindow.precision A E v
  have hB : B.PosDef := ObsWindow.precision_posDef hA hcs E v hv
  have hEq : U = B * C - 1 := ObsWindow.defectMatrix_eq A d E r v
  exact covariance_posDef hB hsym hEq hnorm

private theorem window_range_large {M : ℕ} (hM : (200000 : ℝ) ≤ M) :
    (M : ℝ) / 200000 ≤ (M / (100000 : ℕ) : ℕ) := by
  have hM' : 200000 ≤ M := by exact_mod_cast hM
  have hdiv : M ≤ 200000 * (M / 100000) := by
    have := Nat.mod_add_div M 100000
    have := Nat.mod_lt M (by decide : 0 < 100000)
    omega
  apply (div_le_iff₀ (by norm_num : 0 < (200000 : ℝ))).mpr
  rw [mul_comm]
  exact_mod_cast hdiv

private theorem scaleM_large {n L : ℕ} (hn : 3 ≤ n) (hL : 1 ≤ L) (M₀ : ℝ) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ k : ℕ, M₀ ≤ (stepM n L H k : ℝ) := by
  refine ⟨Real.exp (max 1 M₀), fun H hH k => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hγ : 0 ≤ stiffGamma n L :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hn') (Real.log_nonneg hL')) (by positivity)
  have hstep : H ≤ stepH n L H k := le_add_of_nonneg_right (by positivity)
  have hlog : max 1 M₀ ≤ Real.log (stepH n L H k) := by
    rw [← Real.log_exp (max 1 M₀)]
    exact Real.log_le_log (Real.exp_pos _) (hH.trans hstep)
  have hlog₁ := (le_max_left (1 : ℝ) M₀).trans hlog
  exact ((le_max_right (1 : ℝ) M₀).trans hlog).trans
    ((le_self_pow₀ hlog₁ (by decide : 2 ≠ 0)).trans (Nat.le_ceil _))

private theorem window_constants {Kp a c P r₀ : ℝ}
    (hKp : 1 ≤ Kp) (ha : 0 < a) (hc : 0 < c) :
    ∃ K M₀ : ℝ, Kp ≤ K ∧ P ≤ K ∧ K⁻¹ ≤ 2 * a ∧
      ∀ M : ℕ, M₀ ≤ M →
        r₀ ≤ (M / (100000 : ℕ) : ℕ) ∧
        P * Real.exp (-c * (M / (100000 : ℕ) : ℕ)) ≤ K * Real.exp (-(M : ℝ) / K) ∧
        K * Real.exp (-(M : ℝ) / K) ≤ 1 / 8 := by
  let K := max Kp (max P (max (2 * a)⁻¹ (200000 / c)))
  have h₁ : Kp ≤ K := le_max_left _ _
  have h₂ : P ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : (2 * a)⁻¹ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₄ : 200000 / c ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK : 0 < K := zero_lt_one.trans_le (hKp.trans h₁)
  have hrate : K⁻¹ ≤ 2 * a := by
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < (2 * a)⁻¹) h₃
  have hdecay : K⁻¹ ≤ c / 200000 := by
    simpa only [inv_div] using inv_anti₀ (by positivity : 0 < 200000 / c) h₄
  obtain ⟨H, _, hsmall⟩ := ObsWindow.exp_radius K⁻¹ K (1 / 8)
    (inv_pos.mpr hK) hK (by norm_num)
  let M₀ := max 200000 (max (200000 * r₀) H)
  refine ⟨K, M₀, h₁, h₂, hrate, fun M hM => ?_⟩
  have hr := window_range_large ((le_max_left _ _).trans hM)
  have hr₀ : r₀ ≤ (M : ℝ) / 200000 := by
    apply (le_div_iff₀ (by norm_num : 0 < (200000 : ℝ))).mpr
    rw [mul_comm]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hM)
  have hcr : (M : ℝ) / K ≤ c * (M / (100000 : ℕ) : ℕ) := by
    calc
      _ = (M : ℝ) * K⁻¹ := div_eq_mul_inv _ _
      _ ≤ (M : ℝ) * (c / 200000) := mul_le_mul_of_nonneg_left hdecay (Nat.cast_nonneg _)
      _ = c * ((M : ℝ) / 200000) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hr hc.le
  refine ⟨hr₀.trans hr, ?_, ?_⟩
  · apply mul_le_mul h₂ _ (Real.exp_pos _).le hK.le
    rw [Real.exp_le_exp, neg_div]
    rw [neg_mul]
    exact neg_le_neg hcr
  · have he : -(M : ℝ) / K = -K⁻¹ * (M : ℝ) := by rw [div_eq_mul_inv]; ring
    rw [he]
    exact hsmall M ((le_max_right _ _).trans ((le_max_right _ _).trans hM))


private theorem restricted_window {V : Type} [DecidableEq V] (E S : Finset V) (hSE : S ⊆ E)
    {A d : V → V → ℝ} {cs Cp a₀ r a K P ε q : ℝ}
    (hA : IsWindowPrecision A d cs Cp a₀ r) (hcs : 0 < cs) (hK : 0 < K)
    (haK : K⁻¹ ≤ a) (ha₀K : K⁻¹ ≤ a₀) (hCp : Cp ≤ K) (hP : P ≤ K)
    (hε₀ : 0 ≤ ε) (hε : ε < 1) (hq₀ : 0 ≤ q) (hq : q ≤ ε)
    (hd : ∀ x y, 0 ≤ d x y)
    (hW : ∀ v ≥ 0, Bg.KernelBound d a (windowCov A d E r v) (P / (1 + v)) (P / (1 + v)) ∧
      Bg.KernelBound d a (windowDefect A d E r v) (q / (1 + v)) (q / (1 + v))) :
    let dS := fun x y : S => d x y
    let AS := Matrix.of fun x y : S => A x y
    let C := fun v => Matrix.of fun x y : S => windowCov A d E r v x y
    let U := fun v => Matrix.of fun x y : S => windowDefect A d E r v x y
    (C 0).PosDef ∧ AS.PosDef ∧ IsUnit (1 + U 0) ∧ Bg.KernelBound dS K⁻¹ AS K K ∧
      ∀ v ≥ 0, (C v).PosDef ∧
        Bg.KernelBound dS K⁻¹ (C v) (K / (1 + v)) (K / (1 + v)) ∧
        Bg.KernelBound dS K⁻¹ (U v) (ε / (1 + v)) (ε / (1 + v)) := by
  intro dS AS C U
  have ha : 0 ≤ a := (inv_nonneg.mpr hK.le).trans haK
  have hAk : Bg.KernelBound dS K⁻¹ AS K K := restrict_kernel S hd ha₀K hA.bound hCp hCp
  have hAp : AS.PosDef := by
    simpa only [AS, ObsWindow.precision, zero_smul, add_zero] using
      ObsWindow.precision_posDef hA hcs S 0 le_rfl
  have hUk (v : ℝ) (hv : 0 ≤ v) : Bg.KernelBound dS K⁻¹ (U v)
      (ε / (1 + v)) (ε / (1 + v)) := by
    have hb := div_le_div_of_nonneg_right hq (by positivity : 0 ≤ 1 + v)
    exact restrict_kernel S (A := windowDefect A d E r v) hd haK (hW v hv).2 hb hb
  let inc : S → E := fun x => ⟨x, hSE x.property⟩
  have hinc : Function.Injective inc := fun _ _ h =>
    Subtype.ext (congrArg (fun y : E => (y : V)) h)
  have hCp (v : ℝ) (hv : 0 ≤ v) : (C v).PosDef := by
    have hden : 0 < 1 + v := by positivity
    have hq₁ : q / (1 + v) < 1 := (div_le_self hq₀ (by linarith)).trans_lt (hq.trans_lt hε)
    have hfull := full_window_posDef E hA hcs hv hd ha (div_nonneg hq₀ hden.le) hq₁ (hW v hv).2
    have he : (ObsWindow.covMatrix A d E r v).submatrix inc inc = C v := by
      ext i j
      simp only [ObsWindow.covMatrix, Matrix.submatrix_apply, Matrix.of_apply, inc, C]
    exact he ▸ hfull.submatrix hinc
  have hU₀ : Bg.KernelBound dS K⁻¹ (U 0) ε ε := by simpa using hUk 0 le_rfl
  refine ⟨hCp 0 le_rfl, hAp, ?_, hAk, fun v hv => ⟨hCp v hv, ?_, hUk v hv⟩⟩
  · exact unit_one_add (U 0) hε₀ hε
      (absolute_row_le (fun i j : S => hd i j) (inv_nonneg.mpr hK.le) hU₀)
  · have hb := div_le_div_of_nonneg_right hP (by positivity : 0 ≤ 1 + v)
    exact restrict_kernel S (A := windowCov A d E r v) hd haK (hW v hv).1 hb hb

end ExpWindowDomain

open ExpWindowDomain in
/-- The window bounds survive restriction to the free sites of any retained blocks. -/
theorem RestrictedWindowDomain.proof_of (hPrecision : PrecisionAt.Stmt) :
    RestrictedWindowDomain.Stmt := by
  classical
  intro n Cl hn hCl
  obtain ⟨D, hD, hdist⟩ := TorusSiteDist.proof
  obtain ⟨m, L₀, P₀, hPrec⟩ := hPrecision n Cl hn hCl
  refine ⟨m, max 1 L₀, P₀, fun L hL σ a => ?_⟩
  obtain ⟨W₀, hW₀, hPrec⟩ := hPrec L ((le_max_right _ _).trans hL) σ a
  refine ⟨W₀, hW₀, fun W hW => ?_⟩
  obtain ⟨K₀, hK₀, hPrec⟩ := hPrec W hW
  refine ⟨K₀, hK₀, fun Kc hKc => ?_⟩
  obtain ⟨Kp, hKp, hPrec⟩ := hPrec Kc hKc
  have hKp' : 0 < Kp := zero_lt_one.trans_le hKp
  obtain ⟨aW, cW, PW, r₀, haW, hcW, hPW, hWindow⟩ :=
    WindowBounds.proof Kp⁻¹ Kp Kp⁻¹ D (inv_pos.mpr hKp') hKp' (inv_pos.mpr hKp') hD
  obtain ⟨K, M₀, hKpK, hPWK, haK, hbound⟩ := window_constants hKp haW hcW
    (P := PW) (r₀ := r₀)
  have hK : 1 ≤ K := hKp.trans hKpK
  have hK' : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨HM, hHM⟩ := scaleM_large hn ((le_max_left _ _).trans hL) M₀
  refine ⟨K, hK, fun P hP => ?_⟩
  obtain ⟨HP, hPrec⟩ := hPrec P hP
  refine ⟨max HP HM, fun H hH k hk X₀ hX₀ => ?_⟩
  have hPrec := hPrec H ((le_max_left _ _).trans hH) k hk X₀ hX₀
  have hM := hHM H ((le_max_right _ _).trans hH) k
  intro 𝕜 _ G G' _ _ X r δ κ hX hReg s R E d Wv U ε
  subst X₀
  rw [← hX₀.scaleM.1] at hM
  have hA : IsWindowPrecision X.prec X.T.dist Kp⁻¹ Kp Kp⁻¹ X.range :=
    hPrec G G' X.T X.T' hReg.coarse
  have hd := hdist G X.T
  obtain ⟨hr, hdecay, hε⟩ := hbound X.M hM
  have hε₀ : 0 ≤ ε := mul_nonneg hK'.le (Real.exp_pos _).le
  have hbudget := (hWindow G X.prec X.T.dist X.range hd hr hA E).1
  let S := X.freeIn s R
  have hsub : S ⊆ E := fun _ hx => (Finset.mem_inter.mp hx).1
  have hrate : K⁻¹ ≤ Kp⁻¹ := inv_anti₀ hKp' hKpK
  have hq : 0 ≤ PW * Real.exp (-cW * X.range) := mul_nonneg hPW.le (Real.exp_pos _).le
  have hrestr := restricted_window E S hsub hA (inv_pos.mpr hKp') hK' haK hrate hKpK hPWK
    hε₀ (hε.trans_lt (by norm_num)) hq hdecay hd.nonneg hbudget
  have hAe : X.walkA s R = Matrix.of (fun i j : S => X.prec i j) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.of_apply]
    rfl
  have hCe : X.walkC s R = Wv 0 := by
    apply Matrix.ext
    intro i j
    change X.covK s.B s.m i j = windowCov X.prec X.T.dist E X.range 0 i j
    rfl
  refine ⟨hε, ?_⟩
  rw [hCe, hAe]
  exact hrestr

end SigmaModel





