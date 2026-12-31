module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Inverse
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M1.Statements.Covariance
public import YMFlow.M2.Statements.Contraction
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Gaussian.Gaussian05
public import YMFlow.Lib.Poly.Poly01
public import YMFlow.Lib.Poly.Poly02
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.Series.Series01
public import YMFlow.Lib.Series.Series06
public import YMFlow.Lib.Torus.Torus07

/-!
# YMFlow.Lib.Poly.Poly04

Library subject `Poly`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.PolyBridge.Cov`
- `YMFlow.M2.Proofs.PolyBridge.Rec`
- `YMFlow.M2.Proofs.PolyBridge.Bridge`
- `YMFlow.M2.Proofs.ThirdGauge.Near`
- `YMFlow.M2.Proofs.PolyBridge.Eval`
- `YMFlow.M2.Proofs.PolyBridge.Funs`
- `YMFlow.M2.Proofs.PolyBridge.Interp`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem sum_ghat_left (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (x : Link (Torus Lf)) (α : LieIdx N) (f : Sl Lc Lf N → ℝ) :
    ∑ c, YMFlow.Lib.Gaussian.ghat Γ (Sum.inl x, α) c * f c = ∑ y, Γ x y * f (Sum.inl y, α) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [YMFlow.Lib.Gaussian.ghat, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => by simp [Ne.symm hβ]) (by simp)]
  simp

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

/-- The function of a polynomial on the slots of the torus pair. -/
def fP (p : MvPolynomial (Sl Lc Lf N) ℝ) : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ :=
  fun A B => eval (cW A B) p

/-- The polynomial of `𝓜_G f`, `Σ_{x,y,α} Γ(x,y) br_{xα} ∂_{yα} g`. -/
def qM (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (g : MvPolynomial (Sl Lc Lf N) ℝ) :
    MvPolynomial (Sl Lc Lf N) ℝ :=
  ∑ x, ∑ y, ∑ α, C (Γ x y) * brP Γ J P D x α * pderiv (Sum.inl y, α) g

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}
variable (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
  (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))

theorem formalAvgT_eq (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (j : ℕ) :
    formalAvgT Γ J Y f j B = formalNum Γ J Y f j B -
      ∑ i ∈ range j, formalNum Γ J Y (fun _ _ => 1) (j - i) B * formalAvgT Γ J Y f i B := by
  rw [formalAvgT, ← Fin.sum_univ_eq_sum_range
    (fun i => formalNum Γ J Y (fun _ _ => 1) (j - i) B * formalAvgT Γ J Y f i B)]

/-- The numerator series `Σ_k num_k(f) s^k`. -/
def nS (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => formalNum Γ J Y f k B

/-- The series `Σ_j ⟨f⟩_j s^j`. -/
def aS (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun j => formalAvgT Γ J Y f j B

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem coeff_zero_of_mul {F Dn : PowerSeries ℝ} (hD : PowerSeries.constantCoeff Dn = 1) {n : ℕ}
    (h : ∀ m ≤ n, PowerSeries.coeff m (F * Dn) = 0) : ∀ m ≤ n, PowerSeries.coeff m F = 0 := by
  have hu : IsUnit Dn := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hD]; exact isUnit_one)
  have h1 : PowerSeries.X ^ (n + 1) ∣ F * Dn := PowerSeries.X_pow_dvd_iff.2 fun m hm => h m (by omega)
  have h2 := hu.dvd_mul_right.1 h1
  intro m hm
  exact PowerSeries.X_pow_dvd_iff.1 h2 m (by omega)

theorem sum_range_ite_le (a : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i ∈ range n, (if i + 1 ≤ m then a i else 0) = ∑ i ∈ range m, a i := by
  rw [← Finset.sum_subset (range_subset_range.2 h) (fun i hi hi' => by
    simp only [mem_range] at hi hi'
    rw [if_neg (by omega)])]
  exact sum_congr rfl fun i hi => if_pos (by simp only [mem_range] at hi; omega)

theorem fP_one : (fun _ _ => (1 : ℝ)) = fP (N := N) (Lc := Lc) (Lf := Lf) 1 := by
  funext A B
  simp [fP]

theorem polyFn_fP (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) :
    M2.PolyBridge.polyFn P D = fP (YMFlow.Lib.Gaussian.polyF P D) := by
  funext A B'
  exact polyFn_eq _ _ _ _

theorem polyFn_Ys (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) :
    (fun i => M2.PolyBridge.polyFn (Ys i) (i + 2)) = fun i => fP (YMFlow.Lib.Gaussian.polyF (Ys i) (i + 2)) := by
  funext i
  exact polyFn_fP _ _

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co]

theorem MG_degLE (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {G P : MFam Fi Co N} {D D' : ℕ} (hP : P.DegLE D)
    (hG : G.DegLE D') : (MFam.MG Γ J G P).DegLE (D - 1 + (D' - 1)) := by
  intro d hd
  unfold MFam.MG
  have e : (fun s : Fin d → MSlot Fi Co N => ∑ a : Fin (d + 1), ∑' t : Fi × Fi × LieIdx N,
      Γ t.1 t.2.1 * MFam.bracket Γ J P t.1 t.2.2 a (splitL (p := a) (p' := d - a) (by omega) s) *
        MFam.dfine G t.2.1 t.2.2 (d - a) (splitR (p := a) (p' := d - a) (by omega) s)) = 0 := by
    funext s
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : (a : ℕ) ≤ D - 1
    · simp only [show ∀ y α, MFam.dfine G y α (d - a) = 0 from fun y α => dfine_degLE hG y α (d - a) (by omega),
        Pi.zero_apply, mul_zero, tsum_zero]
    · simp only [show ∀ x α, MFam.bracket Γ J P x α a = 0 from fun x α => bracket_degLE Γ J hP x α a (by omega),
        Pi.zero_apply, mul_zero, zero_mul, tsum_zero]
  rw [e]
  funext s
  simp [MKern.sym]

theorem bracket_eq_zero (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {P : MFam Fi Co N} (hP : P.DegLE 0) (x : Fi)
    (α : LieIdx N) (d : ℕ) : MFam.bracket Γ J P x α d = 0 := by
  funext s
  simp only [MFam.bracket, Pi.zero_apply]
  refine (intervalIntegral.integral_congr fun ϑ _ => ?_).trans intervalIntegral.integral_zero
  have hdf : ∀ n, MFam.dfine P x α n = 0 := fun n => by
    funext s'
    simp [MFam.dfine, hP (n + 1) (by omega), MKern.sym]
  have hs : ∀ k, (MFam.dfine P x α).symF (d + 2 * k) = 0 := fun k => by
    funext s'
    simp [MFam.symF, hdf, MKern.sym]
  have hh : MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d = 0 := by
    funext s'
    simp [MFam.heat, YMFlow.Lib.Gaussian.iterate_lapF_eq_zero Γ _ _ d (hs _)]
  simp only [hh]
  simp [MKern.substSlots]

theorem MG_eq_zero (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {P : MFam Fi Co N} (hP : P.DegLE 0) (G : MFam Fi Co N) :
    MFam.MG Γ J G P = 0 := by
  funext d s
  simp [MFam.MG, bracket_eq_zero Γ J hP, MKern.sym]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem polyEvalT_neg_sum {X : Type} [Fintype X] {n : ℕ} (F : Fin n → (d : ℕ) → (Fin d → X × LieIdx N) → ℝ)
    (M : ℕ) (V : X → Lie N) :
    M2.polyEvalT (fun d s => -∑ i, F i d s) M V = -∑ i, M2.polyEvalT (F i) M V := by
  simp only [M2.polyEvalT, M2.kernEvalT, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
  congr 1
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open YMFlow YMFlow.M2
variable {N : ℕ}

/-- `wL ≤ cL⁴/2 + wT` with `T = max 1 (2w/c)`. -/
theorem lin_le_quartic {c w L : ℝ} (hc : 0 < c) (hw : 0 ≤ w) (hL : 1 ≤ L) :
    w * L ≤ c * L ^ 4 / 2 + w * max 1 (2 * w / c) := by
  rcases le_or_gt L (max 1 (2 * w / c)) with h | h
  · have : w * L ≤ w * max 1 (2 * w / c) := mul_le_mul_of_nonneg_left h hw
    have : 0 ≤ c * L ^ 4 / 2 := by positivity
    linarith
  · have h2 : 2 * w / c < L := lt_of_le_of_lt (le_max_right _ _) h
    have h3 : 2 * w < c * L := by rw [div_lt_iff₀ hc] at h2; linarith
    have h4 : L ≤ L ^ 3 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 3 := pow_le_pow_right₀ hL (by norm_num)
    have h5 : c * L ≤ c * L ^ 3 := mul_le_mul_of_nonneg_left h4 hc.le
    have h6 : 0 ≤ w * max 1 (2 * w / c) := mul_nonneg hw (le_trans zero_le_one (le_max_left _ _))
    have h7 : w * L ≤ c * L ^ 3 * L / 2 := by nlinarith
    have h8 : c * L ^ 3 * L / 2 = c * L ^ 4 / 2 := by ring
    linarith

/-- `L^{16} e^{-cL^4} ≤ K e^{-wL}` for `L ≥ 1`. -/
theorem poly_exp_le {c w : ℝ} (hc : 0 < c) (hw : 0 ≤ w) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    L ^ 16 * Real.exp (-(c * L ^ 4)) ≤ K * Real.exp (-(w * L)) := by
  refine ⟨384 / c ^ 4 * Real.exp (w * max 1 (2 * w / c)), by positivity, fun L hL => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (x := c * L ^ 4 / 2) (by positivity) 4
  have h2 : L ^ 16 = 384 / c ^ 4 * ((c * L ^ 4 / 2) ^ 4 / (Nat.factorial 4 : ℝ)) := by
    simp only [Nat.factorial, Nat.cast_mul, Nat.succ_eq_add_one]
    field_simp
    ring
  have h3 := lin_le_quartic hc hw hL
  calc L ^ 16 * Real.exp (-(c * L ^ 4))
      ≤ 384 / c ^ 4 * Real.exp (c * L ^ 4 / 2) * Real.exp (-(c * L ^ 4)) := by
        rw [h2]; gcongr
    _ = 384 / c ^ 4 * Real.exp (-(c * L ^ 4 / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 384 / c ^ 4 * Real.exp (w * max 1 (2 * w / c) + -(w * L)) := by
        gcongr; linarith
    _ = _ := by rw [Real.exp_add]; ring

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

/-- The inner product of two vectors given in the basis `u_α`. -/
theorem inner_basis_sum (a b : LieIdx N → ℝ) :
    inner ℝ (∑ α, a α • lieBasis N α) (∑ α, b α • lieBasis N α) = ∑ α, a α * b α := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [real_inner_smul_left, YMFlow.Lib.SUChart.inner_lieBasis_sum]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem ek_zero {S : Type*} [CommRing S] [Algebra ℝ S] (y : ℕ → S) : ek y 0 = 1 := by
  unfold ek YMFlow.Lib.Series.sumCompR
  simp

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}
variable (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
  (Y : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) (B : Field (Torus Lc) (Lie N))

theorem formalNum_one_zero : formalNum Γ J Y (fun _ _ => 1) 0 B = 1 := by
  unfold formalNum
  rw [sum_range_one, YMFlow.Lib.Series.sumCompositions_eq_sumCompR]
  unfold YMFlow.Lib.Series.sumCompR
  simp [gaussExpT]

theorem aS_mul (f : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ) :
    aS Γ J Y B f * nS Γ J Y B (fun _ _ => 1) = nS Γ J Y B f := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (aS Γ J Y B f) * PowerSeries.coeff b (nS Γ J Y B (fun _ _ => 1))),
    sum_range_succ]
  simp only [aS, nS, PowerSeries.coeff_mk, Nat.sub_self, formalNum_one_zero, mul_one]
  rw [formalAvgT_eq Γ J Y B f k]
  have : ∑ i ∈ range k, formalAvgT Γ J Y f i B * formalNum Γ J Y (fun _ _ => 1) (k - i) B =
      ∑ i ∈ range k, formalNum Γ J Y (fun _ _ => 1) (k - i) B * formalAvgT Γ J Y f i B :=
    sum_congr rfl fun _ _ => mul_comm _ _
  linarith

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

/-- The covariance `Γ̂` of the fine slots as a matrix. -/
abbrev ghatM (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) : Matrix (Sl Lc Lf N) (Sl Lc Lf N) ℝ :=
  YMFlow.Lib.Torus.selM (Co := Link (Torus Lc)) (N := N) id 1 * covMatT (N := N) Γ * (YMFlow.Lib.Torus.selM id 1)ᵀ

theorem ghatM_psd {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ} (hΓ : CovPSDT N Γ) :
    (ghatM (Lc := Lc) (N := N) Γ).PosSemidef := by
  have h := hΓ.mul_mul_conjTranspose_same (YMFlow.Lib.Torus.selM (Co := Link (Torus Lc)) (N := N) id 1)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem ghatM_apply (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (a b : Sl Lc Lf N) :
    ghatM Γ a b = YMFlow.Lib.Gaussian.ghat Γ a b := by
  have := YMFlow.Lib.Torus.selM_cov (Co := Link (Torus Lc)) (N := N) id zero_le_one Γ a b
  rw [one_mul] at this
  exact this

theorem cW_shift (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (t : ℝ)
    (x : EuclideanSpace ℝ (Link (Torus Lf) × LieIdx N)) :
    cW (A0 + Real.sqrt t • fieldOfCoord x) B =
      fun a => cW A0 B a + (YMFlow.Lib.Torus.selM (Co := Link (Torus Lc)) id t *ᵥ x.ofLp) a := by
  have e : Sum.elim (A0 + Real.sqrt t • fieldOfCoord x) B = fun f => Sum.elim A0 B f +
      Sum.elim (fun y => Real.sqrt t • fieldOfCoord x (id y)) (fun _ => (0 : Lie N)) f := by
    funext f
    rcases f with f | f
    · rfl
    · exact (add_zero _).symm
  funext a
  unfold cW
  rw [e]
  exact YMFlow.Lib.Torus.coordV_shift id t (Sum.elim A0 B) x a

/-- `E[q(A₀ + √t Z, B)] = (T_t q)(A₀, B)`. -/
theorem gaussT_eq (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (q : MvPolynomial (Sl Lc Lf N) ℝ) (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {t : ℝ}
    (ht : 0 ≤ t) :
    gaussExpT (N := N) Γ (fun Z => eval (cW (A0 + Real.sqrt t • Z) B) q) =
      eval (cW A0 B) (YMFlow.Lib.Gaussian.heatT (fun a b => t * YMFlow.Lib.Gaussian.ghat Γ a b) q) := by
  have _hs := hsym
  unfold gaussExpT
  simp only [cW_shift]
  rw [YMFlow.Lib.Gaussian.integral_eval_mulVec _ hΓ]
  congr 2
  funext a b
  exact YMFlow.Lib.Torus.selM_cov id ht Γ a b

theorem integrable_gaussT (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (q : MvPolynomial (Sl Lc Lf N) ℝ)
    (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (t : ℝ) :
    Integrable (fun x => eval (cW (A0 + Real.sqrt t • fieldOfCoord x) B) q)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  simp only [cW_shift]
  exact integrable_eval_affine _ _ _ q

theorem gE_add (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (p q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B (p + q) = gE Γ A0 B p + gE Γ A0 B q := by
  simp only [gE_eq_integral, map_add]
  exact integral_add (integrable_gaussT Γ p A0 B 1) (integrable_gaussT Γ q A0 B 1)

/-- `gE` as a linear functional. -/
def gEL (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : MvPolynomial (Sl Lc Lf N) ℝ →ₗ[ℝ] ℝ where
  toFun := gE Γ A0 B
  map_add' := gE_add Γ A0 B
  map_smul' c q := by
    rw [smul_eq_C_mul, gE_C_mul]
    rfl

theorem gEL_apply (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (Sl Lc Lf N) ℝ) : gEL Γ A0 B q = gE Γ A0 B q := rfl

theorem gE_sum {ι : Type} (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (s : Finset ι) (q : ι → MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B (∑ i ∈ s, q i) = ∑ i ∈ s, gE Γ A0 B (q i) := by
  rw [← gEL_apply, map_sum]
  rfl

theorem gE_eq_heat (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B q = eval (cW A0 B) (YMFlow.Lib.Gaussian.heatT (YMFlow.Lib.Gaussian.ghat Γ) q) := by
  have h := gaussT_eq Γ hΓ hsym q A0 B zero_le_one
  simp only [Real.sqrt_one, one_smul, one_mul] at h
  exact h

/-- Gaussian integration by parts: `E[X_b q] = W₀_b E[q] + Σ_c Γ̂_bc E[∂_c q]`. -/
theorem gE_X_mul (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (b : Sl Lc Lf N)
    (q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B (X b * q) = cW A0 B b * gE Γ A0 B q + ∑ c, YMFlow.Lib.Gaussian.ghat Γ b c * gE Γ A0 B (pderiv c q) := by
  have key : ∀ p : MvPolynomial (Sl Lc Lf N) ℝ,
      gE Γ A0 B p = ∫ y, YMFlow.Lib.Gaussian.evA (cW A0 B) p y ∂(multivariateGaussian 0 (ghatM (Lc := Lc) (N := N) Γ)) := by
    intro p
    rw [gE_eq_integral]
    simp only [cW_shift]
    rw [← map_matCLM_multivariateGaussian hΓ,
      integral_map (matCLM _).continuous.aemeasurable (YMFlow.Lib.Gaussian.continuous_evA _ _).aestronglyMeasurable]
    rfl
  rw [key, key, YMFlow.Lib.Gaussian.integral_evA_X_mul _ (ghatM_psd hΓ)]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [key, ghatM_apply]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

/-- The Gaussian expectation of a vector of polynomials. -/
theorem gaussExpV_poly {ι : Type} [Fintype ι] (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (q : ι → MvPolynomial (Sl Lc Lf N) ℝ) (v : ι → Lie N)
    (A0 : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) {t : ℝ} (ht : 0 ≤ t) :
    gaussExpV (N := N) Γ (fun Z => ∑ i, eval (cW (A0 + Real.sqrt t • Z) B) (q i) • v i) =
      ∑ i, eval (cW A0 B) (YMFlow.Lib.Gaussian.heatT (fun a b => t * YMFlow.Lib.Gaussian.ghat Γ a b) (q i)) • v i := by
  unfold gaussExpV
  rw [integral_finsetSum _ fun i _ => (integrable_gaussT Γ (q i) A0 B t).smul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const, ← gaussT_eq Γ hΓ hsym (q i) A0 B ht]
  rfl

theorem gradTheta_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (e : Link (Torus Lf)) {ϑ : ℝ}
    (hϑ : ϑ ∈ Set.uIcc (0 : ℝ) 1) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    gradTheta Γ J (M2.PolyBridge.polyFn P D) e ϑ A B =
      ∑ α, eval (wθ J ϑ (cW A B)) (YMFlow.Lib.Gaussian.heatN (fun a b => (1 - ϑ ^ 2) * YMFlow.Lib.Gaussian.ghat Γ a b) (D + 1)
        (pderiv (Sum.inl e, α) (YMFlow.Lib.Gaussian.polyF P D))) • lieBasis N α := by
  rw [Set.uIcc_of_le zero_le_one, Set.mem_Icc] at hϑ
  have ht : 0 ≤ 1 - ϑ ^ 2 := by nlinarith
  unfold gradTheta
  simp only [polyFn_fun, coordGrad_poly]
  rw [show (fun Z => ∑ α, eval (cW (thetaArg J ϑ A B Z) B) (pderiv (Sum.inl e, α) (YMFlow.Lib.Gaussian.polyF P D)) • lieBasis N α) =
    fun Z => ∑ α, eval (cW ((ϑ • A + (1 - ϑ) • applyJT J B) + Real.sqrt (1 - ϑ ^ 2) • Z) B)
      (pderiv (Sum.inl e, α) (YMFlow.Lib.Gaussian.polyF P D)) • lieBasis N α from rfl]
  rw [gaussExpV_poly Γ hΓ hsym _ _ _ B ht, wθ_cW]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [YMFlow.Lib.Gaussian.heatN_eq_heatT]
  have h1 := YMFlow.Lib.Gaussian.totalDegree_pderiv_le' (Sum.inl e, α) (YMFlow.Lib.Gaussian.polyF P D)
  have h2 := YMFlow.Lib.Gaussian.totalDegree_polyF P D
  omega

/-- `f_{[e]} = Σ_α br_{eα} u_α` for a polynomial `f`. -/
theorem fBracket_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D) (e : Link (Torus Lf))
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    fBracket Γ J (M2.PolyBridge.polyFn P D) e A B = ∑ α, eval (cW A B) (brP Γ J P D e α) • lieBasis N α := by
  unfold fBracket
  rw [intervalIntegral.integral_congr fun ϑ hϑ => gradTheta_poly Γ hΓ hsym J P D e hϑ A B]
  rw [intervalIntegral.integral_finsetSum fun α _ => ?_]
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_smul_const, eval_brP Γ hsym J hP]
  · have hc : Continuous fun ϑ : ℝ => eval (wθ J ϑ (cW A B)) (YMFlow.Lib.Gaussian.heatN (fun a b => (1 - ϑ ^ 2) * YMFlow.Lib.Gaussian.ghat Γ a b)
        (D + 1) (pderiv (Sum.inl e, α) (YMFlow.Lib.Gaussian.polyF P D))) :=
      continuous_evalHeat _ _ _ (by fun_prop) (continuous_wθ J _)
    exact (hc.smul (continuous_const (y := lieBasis N α))).intervalIntegrable _ _

/-- `𝓜_G f` for polynomials `f`, `G`. -/
theorem MG_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ} (hP : P.DegLE D)
    (G : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D' : ℕ)
    (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    MG Γ J (M2.PolyBridge.polyFn G D') (M2.PolyBridge.polyFn P D) A B =
      ∑ x, ∑ y, ∑ α, Γ x y * eval (cW A B) (brP Γ J P D x α) *
        eval (cW A B) (pderiv (Sum.inl y, α) (YMFlow.Lib.Gaussian.polyF G D')) := by
  unfold MG
  simp only [fBracket_poly Γ hΓ hsym J hP, polyFn_fun, coordGrad_poly, inner_basis_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
  ring

/-- `𝓜_G f` is the value of the kernel `MFam.MG Γ J G P`. -/
theorem MG_eq_polyF (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    {P G : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D D' M : ℕ} (hP : P.DegLE D) (hG : G.DegLE D')
    (hM : D - 1 + (D' - 1) ≤ M) (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    MG Γ J (M2.PolyBridge.polyFn G D') (M2.PolyBridge.polyFn P D) A B =
      M2.PolyBridge.polyFn (MFam.MG Γ J G P) M A B := by
  rw [MG_poly Γ hΓ hsym J hP, polyFn_eq, polyF_MG Γ J hP hG hM]
  simp only [map_sum, map_mul, eval_C]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow

/-- **(e.interpolation)** on a torus for polynomials. -/
theorem interp (N : ℕ) : M2.PolyBridge.Interp N := by
  intro Lc Lf Γ J P D hΓ hsym hP A B
  rw [polyFn_eq, gE_polyFn, gE_eq_heat Γ hΓ hsym, ← wJ_cW J A B, interp_poly Γ J (cW A B) hsym hP]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [fBracket_poly Γ hΓ hsym J hP, inner_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_smul_right, wJ_cW, cW_apply_inl, cW_apply_inl, ← inner_sub_right, real_inner_comm]
    ring
  · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hf : (fun X : Lie N => fBracket Γ J (M2.PolyBridge.polyFn P D) e (A + atLink e' X) B) =
        fun X => ∑ β, eval (cW (A + atLink e' X) B) (brP Γ J P D e β) • lieBasis N β :=
      funext fun X => fBracket_poly Γ hΓ hsym J hP e _ B
    rw [hf, fderiv_polyVec, YMFlow.Lib.SUChart.inner_lieBasis_sum]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem gE_sub (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (p q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B (p - q) = gE Γ A0 B p - gE Γ A0 B q := by
  rw [← gEL_apply, map_sub]
  rfl

/-- The covariance formula at the level of polynomials. -/
theorem cov_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ}
    (hP : P.DegLE D) (g : MvPolynomial (Sl Lc Lf N) ℝ) (B : Field (Torus Lc) (Lie N)) :
    gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D * g) - gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D) * gE Γ (applyJT J B) B g =
      gE Γ (applyJT J B) B (∑ x, ∑ y, ∑ α, C (Γ x y) * brP Γ J P D x α * pderiv (Sum.inl y, α) g) := by
  set A0 := applyJT J B
  set V0 := cW A0 B
  -- the interpolation identity, multiplied by `g`
  have hR : gE Γ A0 B ((YMFlow.Lib.Gaussian.polyF P D - C (gE Γ A0 B (YMFlow.Lib.Gaussian.polyF P D))) * g) =
      gE Γ A0 B (∑ x, ∑ α, (X (Sum.inl x, α) - C (V0 (Sum.inl x, α))) * (brP Γ J P D x α * g) -
        ∑ x, ∑ y, ∑ α, C (Γ x y) * (pderiv (Sum.inl y, α) (brP Γ J P D x α) * g)) := by
    refine gE_congr Γ A0 B fun Z => ?_
    have hI := interp_poly Γ J (cW (A0 + Z) B) hsym hP
    rw [wJ_cW, ← gE_eq_heat Γ hΓ hsym] at hI
    simp only [map_mul, map_sub, map_sum, eval_C, eval_X]
    rw [hI, sub_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [V0, cW_apply_inl]
      ring
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
  -- integration by parts on each term
  have hibp : ∀ (b : Sl Lc Lf N) (q : MvPolynomial (Sl Lc Lf N) ℝ),
      gE Γ A0 B ((X b - C (V0 b)) * q) = ∑ c, YMFlow.Lib.Gaussian.ghat Γ b c * gE Γ A0 B (pderiv c q) := by
    intro b q
    rw [sub_mul, gE_sub, gE_X_mul Γ hΓ, gE_C_mul]
    ring
  have hL : gE Γ A0 B ((YMFlow.Lib.Gaussian.polyF P D - C (gE Γ A0 B (YMFlow.Lib.Gaussian.polyF P D))) * g) =
      gE Γ A0 B (YMFlow.Lib.Gaussian.polyF P D * g) - gE Γ A0 B (YMFlow.Lib.Gaussian.polyF P D) * gE Γ A0 B g := by
    rw [sub_mul, gE_sub, gE_C_mul]
  have t1 : ∀ x, gE Γ A0 B (∑ α, (X (Sum.inl x, α) - C (V0 (Sum.inl x, α))) * (brP Γ J P D x α * g)) =
      ∑ y, ∑ α, Γ x y * (gE Γ A0 B (brP Γ J P D x α * pderiv (Sum.inl y, α) g) +
        gE Γ A0 B (pderiv (Sum.inl y, α) (brP Γ J P D x α) * g)) := by
    intro x
    rw [gE_sum]
    simp only [hibp, sum_ghat_left, Derivation.leibniz, smul_eq_mul, gE_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
    rw [mul_comm g]
  rw [← hL, hR, gE_sub, gE_sum]
  simp only [t1, gE_sum, gE_C_mul, mul_assoc]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- **(e.covformula)** on a torus for polynomials. -/
theorem covFormula (N : ℕ) : M2.PolyBridge.CovFormula N := by
  intro Lc Lf Γ J P Q D D' hΓ hsym hP hQ B
  have hprod : gaussExpT (N := N) Γ (fun Z => M2.PolyBridge.polyFn P D (applyJT J B + Z) B *
      M2.PolyBridge.polyFn Q D' (applyJT J B + Z) B) = gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D * YMFlow.Lib.Gaussian.polyF Q D') := by
    simp only [gE, polyFn_eq, map_mul]
  have hMG : gaussExpT (N := N) Γ (fun Z => MG Γ J (M2.PolyBridge.polyFn Q D') (M2.PolyBridge.polyFn P D)
      (applyJT J B + Z) B) = gE Γ (applyJT J B) B
        (∑ x, ∑ y, ∑ α, C (Γ x y) * brP Γ J P D x α * pderiv (Sum.inl y, α) (YMFlow.Lib.Gaussian.polyF Q D')) := by
    simp only [gE, MG_poly Γ hΓ hsym J hP, map_sum, map_mul, eval_C]
  rw [hprod, hMG, gE_polyFn, gE_polyFn, cov_poly Γ hΓ hsym J hP]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial Finset
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem formalNum_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (p : MvPolynomial (Sl Lc Lf N) ℝ) (k : ℕ)
    (B : Field (Torus Lc) (Lie N)) :
    formalNum Γ J (fun i => fP (y i)) (fP p) k B = gE Γ (applyJT J B) B (p * ek y k) := by
  unfold formalNum ek
  rw [Finset.mul_sum, gE_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_smul_comm, ← gEL_apply, map_smul, smul_eq_mul,
    show p * YMFlow.Lib.Series.sumCompR v k (fun js => ∏ i, y (js i)) = YMFlow.Lib.Series.sumCompR v k (fun js => p * ∏ i, y (js i)) from
      YMFlow.Lib.Series.map_sumCompR (AddMonoidHom.mulLeft p) v k _, YMFlow.Lib.Series.map_sumCompR]
  congr 1
  rw [YMFlow.Lib.Series.sumCompositions_eq_sumCompR]
  refine YMFlow.Lib.Series.sumCompR_congr fun js _ _ => ?_
  simp only [gEL_apply, gE, fP, map_mul, map_prod]

theorem num_rec (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ) (hsym : ∀ e e', Γ e e' = Γ e' e)
    (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ}
    (hP : P.DegLE D) (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) (k : ℕ) (B : Field (Torus Lc) (Lie N)) :
    gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D * ek y k) =
      gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D) * gE Γ (applyJT J B) B (ek y k) -
        ∑ i ∈ range k, gE Γ (applyJT J B) B (qM Γ J P D (y (i + 1)) * ek y (k - (i + 1))) := by
  have h := cov_poly Γ hΓ hsym J hP (ek y k) B
  have e : ∑ x, ∑ y', ∑ α, C (Γ x y') * brP Γ J P D x α * pderiv (Sum.inl y', α) (ek y k) =
      -∑ i ∈ range k, qM Γ J P D (y (i + 1)) * ek y (k - (i + 1)) := by
    simp only [derivation_ek, qM, Finset.sum_mul, Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, mul_assoc]
    congr 1
    simp only [Finset.sum_comm (s := range k)]
  have h2 : gE Γ (applyJT J B) B (-∑ i ∈ range k, qM Γ J P D (y (i + 1)) * ek y (k - (i + 1))) =
      -∑ i ∈ range k, gE Γ (applyJT J B) B (qM Γ J P D (y (i + 1)) * ek y (k - (i + 1))) := by
    rw [← gEL_apply, map_neg, map_sum]
    rfl
  rw [e, h2] at h
  linarith

theorem num_rec_coeff (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ}
    (hP : P.DegLE D) (j : ℕ) (B : Field (Torus Lc) (Lie N)) (m : ℕ) (hm : m ≤ j + 1) :
    PowerSeries.coeff m (nS Γ J (fun i => fP (y i)) B (fP (YMFlow.Lib.Gaussian.polyF P D)) -
      gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D) • nS Γ J (fun i => fP (y i)) B (fun _ _ => 1) +
      ∑ i ∈ range (j + 1), PowerSeries.X ^ (i + 1) *
        nS Γ J (fun i => fP (y i)) B (fP (qM Γ J P D (y (i + 1))))) = 0 := by
  rw [map_add, map_sub, map_sum, PowerSeries.coeff_smul]
  simp only [PowerSeries.coeff_X_pow_mul', nS, PowerSeries.coeff_mk]
  rw [sum_range_ite_le (fun i => formalNum Γ J (fun i => fP (y i)) (fP (qM Γ J P D (y (i + 1)))) (m - (i + 1)) B)
    hm, fP_one]
  simp only [formalNum_poly, one_mul]
  rw [num_rec Γ hΓ hsym J hP y m B, smul_eq_mul]
  ring

theorem rec_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (y : ℕ → MvPolynomial (Sl Lc Lf N) ℝ) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N} {D : ℕ}
    (hP : P.DegLE D) (j : ℕ) (B : Field (Torus Lc) (Lie N)) :
    formalAvgT Γ J (fun i => fP (y i)) (fP (YMFlow.Lib.Gaussian.polyF P D)) (j + 1) B =
      -∑ i ∈ range (j + 1), formalAvgT Γ J (fun i => fP (y i)) (fP (qM Γ J P D (y (i + 1)))) (j - i) B := by
  have hD : PowerSeries.constantCoeff (nS Γ J (fun i => fP (y i)) B (fun _ _ => 1)) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, nS, PowerSeries.coeff_mk, formalNum_one_zero]
  have h := coeff_zero_of_mul (F := aS Γ J (fun i => fP (y i)) B (fP (YMFlow.Lib.Gaussian.polyF P D)) -
      gE Γ (applyJT J B) B (YMFlow.Lib.Gaussian.polyF P D) • 1 + ∑ i ∈ range (j + 1), PowerSeries.X ^ (i + 1) *
        aS Γ J (fun i => fP (y i)) B (fP (qM Γ J P D (y (i + 1))))) hD (n := j + 1) (fun m hm => by
    rw [add_mul, sub_mul, Finset.sum_mul, smul_mul_assoc, one_mul]
    simp only [mul_assoc, aS_mul]
    exact num_rec_coeff Γ hΓ hsym J y hP j B m hm) (j + 1) le_rfl
  rw [map_add, map_sub, map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero j),
    smul_zero, sub_zero] at h
  simp only [PowerSeries.coeff_X_pow_mul', aS, PowerSeries.coeff_mk] at h
  rw [sum_range_ite_le (fun i => formalAvgT Γ J (fun i => fP (y i)) (fP (qM Γ J P D (y (i + 1))))
    (j + 1 - (i + 1)) B) le_rfl] at h
  simp only [Nat.add_sub_add_right] at h
  linarith

theorem rec (N : ℕ) : M2.PolyBridge.Rec N := by
  intro Lc Lf Γ J Ys P D hΓ hsym _ hP j B
  have hM : ∀ i : ℕ, MG Γ J (M2.PolyBridge.polyFn (Ys (i + 1)) (i + 3)) (M2.PolyBridge.polyFn P D) =
      fP (qM Γ J P D (YMFlow.Lib.Gaussian.polyF (Ys (i + 1)) (i + 1 + 2))) := by
    intro i
    funext A B'
    rw [MG_poly Γ hΓ hsym J hP]
    simp only [fP, qM, map_sum, map_mul, eval_C]
  simp only [hM]
  rw [polyFn_Ys, polyFn_fP, rec_poly Γ hΓ hsym J _ hP j B,
    Fin.sum_univ_eq_sum_range (fun i => formalAvgT Γ J (fun i => fP (YMFlow.Lib.Gaussian.polyF (Ys i) (i + 2)))
      (fP (qM Γ J P D (YMFlow.Lib.Gaussian.polyF (Ys (i + 1)) (i + 1 + 2)))) (j - i) B)]

theorem bridge_zero (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) {P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N}
    {D : ℕ} (hP : P.DegLE D) (B : Field (Torus Lc) (Lie N)) :
    formalAvgT Γ J (fun i => fP (YMFlow.Lib.Gaussian.polyF (Ys i) (i + 2))) (fP (YMFlow.Lib.Gaussian.polyF P D)) 0 B =
      M2.polyEvalT (formalAvgZ Γ J Ys 0 P) (D + 0) B := by
  rw [formalAvgT_eq, Finset.sum_range_zero, sub_zero, formalNum_poly, ek_zero, mul_one, gE_eq_heat Γ hΓ hsym,
    formalAvgZ]
  unfold M2.polyEvalT MFam.gaussAvg
  simp only [YMFlow.Lib.Gaussian.kernEvalT_eq, substJ_eq_subK, eval_polyK_subK]
  rw [← map_sum (MvPolynomial.eval (subW (slotS J) (YMFlow.Lib.Gaussian.coordV B))), add_zero, YMFlow.Lib.Gaussian.polyK_heat Γ hsym 1 P D hP]
  simp only [one_mul]
  rw [YMFlow.Lib.Gaussian.heatN_eq_heatT _ (by have := YMFlow.Lib.Gaussian.totalDegree_polyF P D; omega),
    show YMFlow.Lib.Gaussian.coordV B = (fun b => cW 0 B (Sum.inr b.1, b.2)) from rfl, subW_slotS, wJ_cW]

theorem bridge_poly (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (hΓ : CovPSDT N Γ)
    (hsym : ∀ e e', Γ e e' = Γ e' e) (J : Link (Torus Lf) → Link (Torus Lc) → ℝ)
    (Ys : ℕ → MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (hYs : ∀ i, (Ys i).DegLE (i + 2))
    (B : Field (Torus Lc) (Lie N)) (j : ℕ) : ∀ (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ),
      P.DegLE D → formalAvgT Γ J (fun i => fP (YMFlow.Lib.Gaussian.polyF (Ys i) (i + 2))) (fP (YMFlow.Lib.Gaussian.polyF P D)) j B =
        M2.polyEvalT (formalAvgZ Γ J Ys j P) (D + j) B := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro P D hP
  cases j with
  | zero => exact bridge_zero Γ hΓ hsym J Ys hP B
  | succ j =>
    rw [rec_poly Γ hΓ hsym J _ hP j B, formalAvgZ,
      polyEvalT_neg_sum (fun i : Fin (j + 1) => formalAvgZ Γ J Ys (j - i) (MFam.MG Γ J (Ys (i + 1)) P)),
      Fin.sum_univ_eq_sum_range (fun i => M2.polyEvalT (formalAvgZ Γ J Ys (j - i) (MFam.MG Γ J (Ys (i + 1)) P))
        (D + (j + 1)) B)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ j := by simp only [mem_range] at hi; omega
    have key : qM Γ J P D (YMFlow.Lib.Gaussian.polyF (Ys (i + 1)) (i + 1 + 2)) = YMFlow.Lib.Gaussian.polyF (MFam.MG Γ J (Ys (i + 1)) P) (D + i + 1) ∧
        (MFam.MG Γ J (Ys (i + 1)) P).DegLE (D + i + 1) := by
      rcases Nat.eq_zero_or_pos D with hD | hD
      · subst hD
        have hz := MG_eq_zero Γ J hP (Ys (i + 1))
        refine ⟨?_, fun d _ => by rw [hz]; rfl⟩
        rw [hz]
        simp [qM, brP, YMFlow.Lib.Gaussian.polyF, bracket_eq_zero Γ J hP, YMFlow.Lib.Gaussian.polyK_zero]
      · exact ⟨(polyF_MG Γ J hP (hYs (i + 1)) (by omega)).symm,
          degLE_mono (MG_degLE Γ J hP (hYs (i + 1))) (by omega)⟩
    rw [key.1, ih (j - i) (by omega) _ (D + i + 1) key.2]
    congr 1
    omega

theorem bridge (N : ℕ) : M2.PolyBridge.Bridge N := by
  intro Lc Lf Γ J Ys P D hΓ hsym hYs hP j B
  rw [polyFn_Ys, polyFn_fP]
  exact bridge_poly Γ hΓ hsym J Ys hYs B j P D hP

theorem integ (N : ℕ) : M2.PolyBridge.Integ N := by
  intro Lc Lf Γ J Ys P D j B v _ js _ _
  have h := fun q => integrable_gaussT Γ q (applyJT J B) B 1
  simp only [Real.sqrt_one, one_smul] at h
  refine ⟨(h (YMFlow.Lib.Gaussian.polyF P D * ∏ i, YMFlow.Lib.Gaussian.polyF (Ys (js i)) (js i + 2))).congr (ae_of_all _ fun x => ?_),
    (h (∏ i, YMFlow.Lib.Gaussian.polyF (Ys (js i)) (js i + 2))).congr (ae_of_all _ fun x => ?_)⟩ <;>
  simp [polyFn_eq, map_mul, map_prod]

end YMFlow.Lib.Poly
