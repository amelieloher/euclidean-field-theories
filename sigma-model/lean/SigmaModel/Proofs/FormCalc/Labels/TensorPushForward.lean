module

public import SigmaModel.Statements.FormCalc.RotLabels
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # TensorPushForward
Weighted integration by parts and naturality of the exterior derivative at L3902–L3904
and L4485–L4492.
-/

public section

open MeasureTheory Set Function Finset

namespace SigmaModel.FormCalc

variable {κ E : Type*} [Fintype κ]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem alt_sum_slot {j : ℕ} (F : (Fin (j + 1) → κ) → ℝ) (hF : IsAltArray F)
    (g : κ → (Fin j → κ) → ℝ) (k : Fin (j + 1)) :
    (∑ J, F J * ((-1 : ℝ) ^ k.val * g (J k) (k.removeNth J))) =
      ∑ I, ∑ a, F (Fin.cons a I) * g a I := by
  rw [sum_comm, ← Fintype.sum_prod_type
    (fun p : κ × (Fin j → κ) => F (Fin.cons p.1 p.2) * g p.1 p.2)]
  refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ => κ) k) _ _ ?_).symm
  rintro ⟨a, I⟩
  let J := Fin.insertNth (α := fun _ => κ) k a I
  change F (Fin.cons a I) * g a I = F J * ((-1 : ℝ) ^ k.val * g (J k) (k.removeNth J))
  have hs : ((Equiv.Perm.sign k.cycleRange.symm : ℤ) : ℝ) = (-1 : ℝ) ^ k.val := by
    simp [Fin.sign_cycleRange]
  have h := hF k.cycleRange.symm (k.insertNth a I)
  rw [Fin.insertNth_comp_cycleRange_symm, hs] at h
  rw [h]
  simp [J, mul_assoc, mul_left_comm]

private theorem sum_coord_exterior {j : ℕ} (F : (Fin (j + 1) → κ) → ℝ) (hF : IsAltArray F)
    (g : κ → (Fin j → κ) → ℝ) :
    (∑ J, F J * ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val * g (J k) (k.removeNth J)) =
      (j + 1 : ℝ) * ∑ I, ∑ a, F (Fin.cons a I) * g a I := by
  simp only [mul_sum]
  rw [sum_comm]
  simp only [alt_sum_slot F hF g, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, mul_sum]

variable [DecidableEq κ]

open Bg (coordDeriv)

private theorem pulled_coeff_smooth {j : ℕ} {O : Set (κ → ℝ)}
    {Ψ : (κ → ℝ) → E} {φ : E → E [⋀^Fin j]→L[ℝ] ℝ}
    (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O) (hφ : ContDiff ℝ 1 φ) (I : Fin j → κ) :
    ContDiffOn ℝ 1 (fun z => φ (Ψ z) (fun k => fderiv ℝ Ψ z (Pi.single (I k) 1))) O := by
  intro z hz
  have hΨ' := hΨ.contDiffAt (hO.mem_nhds hz)
  have hu : ContDiffAt ℝ 1 (fun y k => fderiv ℝ Ψ y (Pi.single (I k) 1)) z := by
    apply contDiffAt_pi.mpr
    intro k
    exact (hΨ'.fderiv_right le_rfl).clm_apply contDiffAt_const
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin j => E)
      ((E [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).flipMultilinear
  have he := ContinuousMultilinearMap.contDiff (𝕜 := ℝ) (ι := Fin j) (E := fun _ => E)
    (F := (E [⋀^Fin j]→L[ℝ] ℝ) →L[ℝ] ℝ) (n := (1 : WithTop ℕ∞)) ev
  have hv := he.contDiffAt.comp z hu
  have hφ' := hφ.contDiffAt.comp z (hΨ'.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
  simpa only [ev, Function.comp_apply, ContinuousLinearMap.flipMultilinear_apply_apply,
    ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
    ContinuousAlternatingMap.coe_toContinuousMultilinearMap] using
    (hv.clm_apply hφ').contDiffWithinAt (s := O)

omit [Fintype κ] [DecidableEq κ] in
private theorem tsupport_subset_of_zero_off {f : (κ → ℝ) → ℝ} {K : Set (κ → ℝ)}
    (hK : IsClosed K) (hf : ∀ z ∉ K, f z = 0) : tsupport f ⊆ K := by
  refine closure_minimal (fun z hz => ?_) hK
  by_contra h
  exact mem_support.mp hz (hf z h)

omit [DecidableEq κ] in
private theorem smooth_on_tsupport {f : (κ → ℝ) → ℝ} {O : Set (κ → ℝ)}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O) (hs : tsupport f ⊆ O) : ContDiff ℝ 1 f := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact hf.contDiffAt (hO.mem_nhds hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hs h)))

omit [DecidableEq κ] in
private theorem mul_integrable_on_tsupport {u g : (κ → ℝ) → ℝ} {O : Set (κ → ℝ)}
    (hO : IsOpen O) (hu : Continuous u) (huc : HasCompactSupport u) (hus : tsupport u ⊆ O)
    (hg : ContinuousOn g O) : Integrable (fun z => u z * g z) := by
  have hsub : tsupport (fun z => u z * g z) ⊆ tsupport u := tsupport_mul_subset_left
  have hcont : Continuous (fun z => u z * g z) :=
    continuous_of_tsupport (fun z hz => hu.continuousAt.mul
      ((hg z (hus (hsub hz))).continuousAt (hO.mem_nhds (hus (hsub hz)))))
  exact hcont.integrable_of_hasCompactSupport huc.mul_right

private theorem weighted_coeff_fderiv {D f : (κ → ℝ) → ℝ} {z : κ → ℝ}
    (hD : DifferentiableAt ℝ D z) (hf : DifferentiableAt ℝ f z) (a : κ) :
    -fderiv ℝ (fun y => f y * Real.exp (-D y)) z (Pi.single a 1) =
      (-coordDeriv a f z + coordDeriv a D z * f z) * Real.exp (-D z) := by
  have hn : DifferentiableAt ℝ (fun y => -D y) z := hD.neg
  have he : DifferentiableAt ℝ (fun y => Real.exp (-D y)) z := hn.exp
  rw [fderiv_fun_mul hf he, fderiv_exp hn, fderiv_fun_neg]
  simp only [coordDeriv, add_apply, smul_apply, smul_eq_mul, neg_apply]
  ring

private theorem weighted_coord_ibp {O : Set (κ → ℝ)} {D f g : (κ → ℝ) → ℝ}
    (hO : IsOpen O) (hD : ContDiffOn ℝ 1 D O) (hf : ContDiffOn ℝ 1 f O)
    (hg : ContDiffOn ℝ 1 g O) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ O) (a : κ) :
    let L := fun z => (-coordDeriv a f z + coordDeriv a D z * f z) * g z * Real.exp (-D z)
    let R := fun z => f z * coordDeriv a g z * Real.exp (-D z)
    Integrable L ∧ Integrable R ∧ (∫ z, L z) = ∫ z, R z := by
  intro L R
  let w := fun z => f z * Real.exp (-D z)
  let v : κ → ℝ := Pi.single a 1
  have hsub : tsupport w ⊆ tsupport f := tsupport_mul_subset_left
  have hw : ContDiff ℝ 1 w := smooth_on_tsupport hO (hf.mul hD.neg.exp) (hsub.trans hfs)
  have hwc : HasCompactSupport w := hfc.mul_right
  have hw' : Continuous (fun z => fderiv ℝ w z v) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hg' : ContinuousOn (fun z => fderiv ℝ g z v) O :=
    (hg.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have hi₀ := mul_integrable_on_tsupport hO hw.continuous hwc (hsub.trans hfs) hg.continuousOn
  have hi₁ := mul_integrable_on_tsupport hO hw' (hwc.fderiv_apply ℝ v)
    ((tsupport_fderiv_apply_subset ℝ v).trans (hsub.trans hfs)) hg.continuousOn
  have hi₂ := mul_integrable_on_tsupport hO hw.continuous hwc (hsub.trans hfs) hg'
  have hL : L = fun z => -(fderiv ℝ w z v * g z) := by
    funext z
    by_cases hz : z ∈ O
    · have h := weighted_coeff_fderiv
        ((hD.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero)
        ((hf.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero) a
      change -(fderiv ℝ w z v) = _ at h
      dsimp only [L]
      rw [← mul_right_comm, ← h, neg_mul]
    · have hnf : z ∉ tsupport f := fun h => hz (hfs h)
      have hzero : f z = 0 := notMem_support.mp (fun h => hnf (subset_tsupport f h))
      have hd : coordDeriv a f z = 0 := by
        rw [coordDeriv, fderiv_of_notMem_tsupport ℝ hnf, zero_apply]
      have hdw : fderiv ℝ w z = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hnf (hsub h))
      simp [L, hd, hdw, hzero]
  have hR : R = fun z => w z * fderiv ℝ g z v := by
    funext z
    exact mul_right_comm _ _ _
  rw [hL, hR]
  refine ⟨hi₁.neg, hi₂, ?_⟩
  rw [integral_neg]
  exact (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun z _ => hw.differentiable one_ne_zero z)
    (fun z hz => (hg.contDiffAt (hO.mem_nhds (hfs (hsub hz)))).differentiableAt one_ne_zero)).symm

omit [DecidableEq κ] in
private theorem integral_double_sum {ι : Type*} [Fintype ι]
    (T : ι → κ → (κ → ℝ) → ℝ) (hT : ∀ i a, Integrable (T i a)) :
    (∫ z, ∑ i, ∑ a, T i a z) = ∑ i, ∑ a, ∫ z, T i a z := by
  rw [integral_finsetSum univ
    (fun i _ => integrable_finsetSum univ (fun a _ => hT i a))]
  exact sum_congr rfl fun i _ => integral_finsetSum univ (fun a _ => hT i a)

private theorem weighted_adjoint {j : ℕ} {O : Set (κ → ℝ)} {D : (κ → ℝ) → ℝ}
    {F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ} (g : (Fin j → κ) → (κ → ℝ) → ℝ)
    (hO : IsOpen O) (hD : ContDiffOn ℝ 1 D O) (hF : ContDiffOn ℝ 1 F O)
    (hFcs : HasCompactSupport F) (hFO : tsupport F ⊆ O) (hg : ∀ I, ContDiffOn ℝ 1 (g I) O) :
    (∫ z, (∑ I, tensorDiv D F z I * g I z) * Real.exp (-D z)) =
      ∫ z, (∑ I, ∑ a, F z (Fin.cons a I) * coordDeriv a (g I) z) * Real.exp (-D z) := by
  let f (I : Fin j → κ) (a : κ) (z : κ → ℝ) := F z (Fin.cons a I)
  let L (I : Fin j → κ) (a : κ) (z : κ → ℝ) :=
    (-coordDeriv a (f I a) z + coordDeriv a D z * f I a z) * g I z * Real.exp (-D z)
  let R (I : Fin j → κ) (a : κ) (z : κ → ℝ) :=
    f I a z * coordDeriv a (g I) z * Real.exp (-D z)
  have hsub (I : Fin j → κ) (a : κ) : tsupport (f I a) ⊆ tsupport F :=
    tsupport_subset_of_zero_off isClosed_closure fun z hz =>
      congrFun (notMem_support.mp (fun h => hz (subset_tsupport F h))) (Fin.cons a I)
  have hibp (I : Fin j → κ) (a : κ) :
      Integrable (L I a) ∧ Integrable (R I a) ∧ (∫ z, L I a z) = ∫ z, R I a z :=
    weighted_coord_ibp hO hD (contDiffOn_pi.mp hF _) (hg I)
      (hFcs.of_isClosed_subset isClosed_closure (hsub I a)) ((hsub I a).trans hFO) a
  simp only [tensorDiv, sum_mul]
  change (∫ z, ∑ I, ∑ a, L I a z) = ∫ z, ∑ I, ∑ a, R I a z
  rw [integral_double_sum L (fun i a => (hibp i a).1),
    integral_double_sum R (fun i a => (hibp i a).2.1)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => (hibp i a).2.2

private theorem pulled_exterior {j : ℕ} {Ψ : (κ → ℝ) → E}
    {φ : E → E [⋀^Fin j]→L[ℝ] ℝ} {z : κ → ℝ}
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hφ : DifferentiableAt ℝ φ (Ψ z)) (J : Fin (j + 1) → κ) :
    let g (I : Fin j → κ) (y : κ → ℝ) :=
      φ (Ψ y) (fun k => fderiv ℝ Ψ y (Pi.single (I k) 1))
    extDeriv φ (Ψ z) (fun k => fderiv ℝ Ψ z (Pi.single (J k) 1)) =
      ∑ k : Fin (j + 1), (-1 : ℝ) ^ k.val * coordDeriv (J k) (g (k.removeNth J)) z := by
  intro g
  let ω (y : κ → ℝ) := (φ (Ψ y)).compContinuousLinearMap (fderiv ℝ Ψ y)
  have hω : DifferentiableAt ℝ ω z :=
    (hφ.comp z (hΨ.differentiableAt two_ne_zero)).continuousAlternatingMapCompContinuousLinearMap
      ((hΨ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  let v (k : Fin (j + 1)) : κ → ℝ := Pi.single (J k) 1
  have h := extDeriv_pullback hφ hΨ (by simp)
  calc
    _ = extDeriv ω z v := (congrArg (fun B => B v) h).symm
    _ = _ := by
      rw [extDeriv_apply hω]
      refine sum_congr rfl fun k _ => ?_
      have hgk : (fun y => ω y (k.removeNth v)) = g (k.removeNth J) := by
        funext y
        rw [show ω y (k.removeNth v) = φ (Ψ y) (fderiv ℝ Ψ y ∘ k.removeNth v) from
          ContinuousAlternatingMap.compContinuousLinearMap_apply ..]
        rfl
      rw [hgk]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, coordDeriv, v]

private theorem exterior_pairing {j : ℕ} {O : Set (κ → ℝ)} {Ψ : (κ → ℝ) → E}
    {φ : E → E [⋀^Fin j]→L[ℝ] ℝ} (F : (κ → ℝ) → (Fin (j + 1) → κ) → ℝ)
    (hO : IsOpen O) (hΨ : ContDiffOn ℝ 2 Ψ O) (hφ : ContDiff ℝ 1 φ)
    (hAlt : ∀ z, IsAltArray (F z)) (hFO : tsupport F ⊆ O) (z : κ → ℝ) :
    let g (I : Fin j → κ) (y : κ → ℝ) :=
      φ (Ψ y) (fun k => fderiv ℝ Ψ y (Pi.single (I k) 1))
    (∑ J, F z J * extDeriv φ (Ψ z) (fun k => fderiv ℝ Ψ z (Pi.single (J k) 1))) =
      (j + 1 : ℝ) * ∑ I, ∑ a, F z (Fin.cons a I) * coordDeriv a (g I) z := by
  intro g
  by_cases hz : z ∈ O
  · simp only [pulled_exterior (hΨ.contDiffAt (hO.mem_nhds hz))
      (hφ.differentiable one_ne_zero (Ψ z))]
    exact sum_coord_exterior (F z) (hAlt z) (fun a I => coordDeriv a (g I) z)
  · have hF : F z = 0 := notMem_support.mp (fun h => hz (hFO (subset_tsupport F h)))
    simp [hF]

theorem TensorPushForward.proof : TensorPushForward.Stmt := by
  intro κ E _ _ _ _ j O D Ψ F φ hO hD hΨ hF hAlt hFcs hFO hφ
  rw [weighted_adjoint _ hO hD hF hFcs hFO (pulled_coeff_smooth hO hΨ hφ)]
  simp_rw [exterior_pairing F hO hΨ hφ hAlt hFO, mul_assoc]
  rw [integral_const_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have h : (j.factorial : ℝ) ≠ 0 := by positivity
  have hj : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end SigmaModel.FormCalc
