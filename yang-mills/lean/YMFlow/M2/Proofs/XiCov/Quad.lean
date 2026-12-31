module

public import YMFlow.M2.Statements.Common
public import YMFlow.Lib.OneStep.OneStep06

/-!
# t.xi.cov, helper: the covariance of the quadratic parts of two plaquettes

For plaquettes `p`, `p'` the Hessian of `ρ(U(p))` at the flat field is `t_e t_f δ_ab`, `t_e = (curl 1_e)(p)`,
so that the Wick sum `quadCov` is `d/2 · curlCov Γ p p' · curlCov Γ p' p` (05:230-232). The kernel `Γ` of
`C_m` is symmetric when its symbol is Hermitian, so this is `d/2 · curlCov Γ p p'²`.
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.XiCov

open YMFlow YMFlow.Lib.OneStep MeasureTheory Matrix

variable {N : ℕ} {ε : ℝ}

/-- `ρ(U(p + je₄))` is the Wilson term of the plaquette `plaqJ j`. -/
theorem plaqFn_eq_wil (j : ℕ) : plaqFn (N := N) j = wilsonCoverTerm (plaqJ j) := rfl

/-- The Hessian of `ρ(U(p))` at the flat field, at every pair of links. -/
private theorem quadCoeff_wil (p : Plaq ℤ) (e f : Link ℤ) (a b : LieIdx N) :
    quadCoeff (wilsonCoverTerm (N := N) p) (linkOf p) e f a b =
      curl (unitField e) p * curl (unitField f) p * (if a = b then 1 else 0) := by
  unfold quadCoeff
  by_cases he : e ∈ linkOf p
  · by_cases hf : f ∈ linkOf p
    · rw [dif_pos he, dif_pos hf, derivX_wil_two, Sv_Tp_single, Sv_Tp_single, real_inner_smul_left,
        real_inner_smul_right, (lieBasis N).inner_eq_ite]
      ring
    · rw [dif_pos he, dif_neg hf, curl_unitField_of_not_mem f p hf]
      ring
  · rw [dif_neg he, curl_unitField_of_not_mem e p he]
    ring

/-- A sum over the links of `p` weighted by `(curl 1_e)(p)` is the signed sum over the four links. -/
private theorem sum_linkOf (p : Plaq ℤ) (φ : Link ℤ → ℝ) :
    ∑ e ∈ linkOf p, curl (unitField e) p * φ e = ∑ s : Fin 4, plaqSign s * φ (p.links s) := by
  simp_rw [curl_unitField_eq, Fin.sum_univ_four]
  simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, links_mem, if_true]
  simp [plaqSign]
  ring

/-- The bilinear sum of the curls is `curlCov`. -/
private theorem sum_curl_curl (Γ : Kern) (p p' : Plaq ℤ) :
    ∑ f ∈ linkOf p, ∑ g ∈ linkOf p', curl (unitField f) p * Γ f g * curl (unitField g) p' =
      curlCov Γ p p' := by
  have h1 : ∀ f, ∑ g ∈ linkOf p', curl (unitField f) p * Γ f g * curl (unitField g) p' =
      curl (unitField f) p * ∑ s' : Fin 4, plaqSign s' * Γ f (p'.links s') := by
    intro f
    rw [← sum_linkOf p' (Γ f), Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  simp_rw [h1]
  rw [sum_linkOf p (fun f => ∑ s' : Fin 4, plaqSign s' * Γ f (p'.links s'))]
  unfold curlCov
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s' _ => by ring

/-- The four-fold sum of the Wick rule factorises. -/
private theorem sum_four {α : Type} (s t : Finset α) (A B : α → α → ℝ) (d : ℝ) :
    1 / 2 * ∑ e ∈ s, ∑ f ∈ s, ∑ g ∈ t, ∑ h ∈ t, d * (A f g * B h e) =
      d / 2 * (∑ f ∈ s, ∑ g ∈ t, A f g) * ∑ h ∈ t, ∑ e ∈ s, B h e := by
  have hB : ∑ h ∈ t, ∑ e ∈ s, B h e = ∑ e ∈ s, ∑ h ∈ t, B h e := Finset.sum_comm
  rw [hB, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- **The Wick sum for two plaquettes**: `quadCov m ρ(U(p)) ρ(U(p')) = d/2 · curlCov Γ p p' · curlCov Γ p' p`. -/
theorem quadCov_wil (K : Construction N ε) (m : ℕ) (p p' : Plaq ℤ) :
    K.quadCov m (wilsonCoverTerm p) (wilsonCoverTerm p') (linkOf p) (linkOf p') =
      (Module.finrank ℝ (Lie N) : ℝ) / 2 *
        curlCov (covKernel (Kseq K.params m).transInv) p p' *
        curlCov (covKernel (Kseq K.params m).transInv) p' p := by
  set Γ := covKernel (Kseq K.params m).transInv with hΓ
  set d : ℝ := (Module.finrank ℝ (Lie N) : ℝ) with hd
  set A : Link ℤ → Link ℤ → ℝ := fun f g => curl (unitField f) p * Γ f g * curl (unitField g) p'
  set B : Link ℤ → Link ℤ → ℝ := fun h e => curl (unitField h) p' * Γ h e * curl (unitField e) p
  have hdelta : ∑ a : LieIdx N, ∑ b : LieIdx N,
      (if a = b then (1 : ℝ) else 0) * (if b = a then 1 else 0) = d := by
    simp [hd]
  have hterm : ∀ e f g h, ∑ a : LieIdx N, ∑ b : LieIdx N,
      quadCoeff (wilsonCoverTerm (N := N) p) (linkOf p) e f a b * Γ f g *
        quadCoeff (wilsonCoverTerm (N := N) p') (linkOf p') g h b a * Γ h e = d * (A f g * B h e) := by
    intro e f g h
    simp_rw [quadCoeff_wil]
    rw [← hdelta, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [A, B]
    ring
  unfold Construction.quadCov
  rw [← hΓ]
  simp_rw [hterm]
  rw [← sum_curl_curl Γ p p', ← sum_curl_curl Γ p' p]
  exact sum_four (linkOf p) (linkOf p') A B d

/-- The kernel of a pointwise Hermitian symbol is symmetric. -/
theorem covKernel_symm_of_herm {Y : (Dir → ℝ) → Matrix Dir Dir ℂ} (hY : ∀ k, (Y k).IsHermitian)
    (e e' : Link ℤ) : covKernel Y e e' = covKernel Y e' e := by
  unfold covKernel
  congr 1
  rw [← Complex.conj_re, ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hk : Y k e.2 e'.2 = star (Y k e'.2 e.2) := ((hY k).apply e.2 e'.2).symm
  simp only [hk, map_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- `curlCov` of a symmetric kernel is symmetric. -/
theorem curlCov_symm {Γ : Kern} (hΓ : ∀ e e', Γ e e' = Γ e' e) (p p' : Plaq ℤ) :
    curlCov Γ p' p = curlCov Γ p p' := by
  unfold curlCov
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [hΓ]
  ring

end YMFlow.M2.Proofs.XiCov
