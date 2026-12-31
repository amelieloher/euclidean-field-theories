module

public import YMFlow.M456.Proofs.QuadApprox.Scalar
public import YMFlow.Lib.Taylor.Taylor10
public import YMFlow.Lib.Torus.PA1
public import YMFlow.Lib.Gaussian.PH2

/-!
# l.quadapprox, helper: vanishing on gradients and symmetry

`curl* 1_p` is orthogonal to the finitely supported gradients; a kernel of the class annihilates them
(Lib `cls_vanishesOnGrad`), so `K` preserves this orthogonality for absolutely summable fields; the tensors
`Ev u D` built from such fields vanish on gradients, and so do their lifts. `𝒦` and its polynomials preserve
symmetry.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace YMFlow.M456.Proofs.QuadApprox

open YMFlow

variable {N : ℕ} {K : Kern}

/-- `Σ_e u_e (∇φ)_e = 0` for every finitely supported `φ`. -/
def PerpGrad (u : Link ℤ → ℝ) : Prop := ∀ φ : Pt ℤ →₀ ℝ, ∑' e, u e * gradFin φ e = 0

/-- The scalar matrix `s` vanishes on gradients in its second slot. -/
def SVanish (s : Link ℤ → Link ℤ → ℝ) : Prop := ∀ (φ : Pt ℤ →₀ ℝ) (e : Link ℤ), ∑' e', s e e' * gradFin φ e' = 0

theorem summable_mul_gradFin (u : Link ℤ → ℝ) (φ : Pt ℤ →₀ ℝ) : Summable fun e => u e * gradFin φ e :=
  summable_of_hasFiniteSupport (Set.Finite.subset (gradFin φ).hasFiniteSupport fun e he => by
    simp only [Function.mem_support] at he ⊢
    exact right_ne_zero_of_mul he)

theorem perpGrad_curlTest (p : Plaq ℤ) : PerpGrad (curlTest p) := by
  intro φ
  rw [YMFlow.Lib.Torus.tsum_curlTest_mul, ← YMFlow.Lib.Torus.curl_eq_sum]
  have : curl (fun e => gradFin φ e) p = curl (grad (⇑φ)) p := by
    unfold curl
    simp only [gradFin_apply]
  rw [this, YMFlow.Lib.Poly.curl_grad']

theorem perpGrad_act {η ν S : ℝ} (hcl : InClass η ν K) (hη : 0 < η) (hK : YMFlow.Lib.Misc.RowB K S)
    {u : Link ℤ → ℝ} (hu : Summable fun e => |u e|) : PerpGrad (K.act u) := by
  intro φ
  have hK0 := YMFlow.Lib.Taylor.cls_vanishesOnGrad hcl hη φ
  have hsupp : ∀ e ∉ (gradFin φ).support, K.act u e * gradFin φ e = 0 := fun e he => by
    rw [Finsupp.notMem_support_iff.1 he, mul_zero]
  rw [tsum_eq_sum hsupp]
  simp only [Kern.act, smul_eq_mul]
  simp_rw [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun e _ => (summable_mul_of_l1 hK hu e).mul_right _]
  have h2 : ∀ f, ∑ e ∈ (gradFin φ).support, K e f * u f * gradFin φ e = u f * ∑' e, K f e * gradFin φ e := by
    intro f
    rw [tsum_eq_sum (s := (gradFin φ).support) fun e he => by rw [Finsupp.notMem_support_iff.1 he, mul_zero],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [hcl.isSymm e f]; ring
  simp_rw [h2, hK0, mul_zero, tsum_zero]

theorem perpGrad_iterate {η ν S : ℝ} (hcl : InClass η ν K) (hη : 0 < η) (hK : YMFlow.Lib.Misc.RowB K S)
    {u : Link ℤ → ℝ} (hu : Summable fun e => |u e|) (hp : PerpGrad u) (n : ℕ) :
    PerpGrad ((K.act (M := ℝ))^[n] u) := by
  cases n with
  | zero => exact hp
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact perpGrad_act hcl hη hK (l1_iterate hcl.isSymm hK hu n)

theorem sVanish_add {s t : Link ℤ → Link ℤ → ℝ} (hs : SVanish s) (ht : SVanish t) : SVanish (s + t) := by
  intro φ e
  simp only [Pi.add_apply, add_mul]
  rw [Summable.tsum_add (summable_mul_gradFin _ φ) (summable_mul_gradFin _ φ), hs, ht, add_zero]

theorem sVanish_smul {s : Link ℤ → Link ℤ → ℝ} (hs : SVanish s) (a : ℝ) : SVanish (a • s) := by
  intro φ e
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [tsum_mul_left, hs, mul_zero]

theorem sVanish_sum {ι : Type} (S : Finset ι) (s : ι → Link ℤ → Link ℤ → ℝ) (hs : ∀ i ∈ S, SVanish (s i)) :
    SVanish (∑ i ∈ S, s i) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro φ e; simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact sVanish_add (hs a (Finset.mem_insert_self a S)) (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))

theorem sVanish_tens (u : Link ℤ → ℝ) {v : Link ℤ → ℝ} (hv : PerpGrad v) : SVanish (tens u v) := by
  intro φ e
  simp only [tens, mul_assoc]
  rw [tsum_mul_left, hv, mul_zero]

theorem sVanish_Ev {u : ℕ → Link ℤ → ℝ} (hu : ∀ a, PerpGrad (u a)) (D : MvPolynomial (Fin 2) ℝ) :
    SVanish (Ev u D) :=
  sVanish_sum _ _ fun _ _ => sVanish_smul (sVanish_tens _ (hu _)) _

theorem vanishesOnGrad_liftM {s : Link ℤ → Link ℤ → ℝ} (hs : SVanish s) : (liftM (N := N) s).VanishesOnGrad := by
  intro φ x α'
  simp only [liftM]
  by_cases h : x.2 = α'
  · simp only [h, if_true]
    exact hs φ x.1
  · simp only [h, if_false, zero_mul, tsum_zero]

/-! ## Symmetry -/

theorem isSymm_add {q q' : LMat N} (hq : q.IsSymm) (hq' : q'.IsSymm) : (q + q').IsSymm := fun x y => by
  simp only [Pi.add_apply, hq x y, hq' x y]

theorem isSymm_smul {q : LMat N} (hq : q.IsSymm) (a : ℝ) : (a • q).IsSymm := fun x y => by
  simp only [Pi.smul_apply, hq x y]

theorem isSymm_polyCalK (hK : K.IsSymm) {q : LMat N} (hq : q.IsSymm) (P : ℝ[X]) : (polyCalK K P q).IsSymm := by
  classical
  have hit : ∀ n, ((calK K)^[n] q).IsSymm := by
    intro n
    induction n with
    | zero => exact hq
    | succ n ih => rw [Function.iterate_succ_apply']; exact Lib.Gaussian.calK_symm hK ih
  unfold polyCalK polyApply
  induction P.support using Finset.induction_on with
  | empty => intro x y; simp
  | insert a S ha ih => rw [Finset.sum_insert ha]; exact isSymm_add (isSymm_smul (hit a) _) ih

end YMFlow.M456.Proofs.QuadApprox
