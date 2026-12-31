module

public import YMFlow.M2.Proofs.HeatGauss.Rec2
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.Torus.Torus07

/-!
# x.heatgauss, helper: Gaussian moments on the torus

The Gaussian field with covariance `Γ^Λ` vanishes a.s. on the tree links (variance `0`), `J^Λ B` vanishes there, so a
function of `JB + Z` which is a polynomial for fields vanishing on the tree has the expectation `T p (JB, B)`
(`gauss_moment`). `S_J F` evaluated at `B` is `F` at `(JB, B)` (`evalFin_substJ`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MvPolynomial Finset
open scoped Matrix

namespace YMFlow.M2.Proofs.HeatGauss

open YMFlow YMFlow.M2

variable {N : ℕ}

variable {ε : ℝ}

/-- A function of `A₀ + Z` which is a polynomial on the fields vanishing on the tree is a.s. the polynomial at
`V + M x`, `M` the selection of the free fine links. -/
theorem ae_moment_eq (K : Construction N ε) (Kq : Kern) (Lc Lf : ℕ+) (hΓ : CovPSDT N (gammaT K.params Lc Lf Kq))
    (B : Field (Torus Lc) (Lie N)) (A0 : Field (Torus Lf) (Lie N)) (hA0 : ∀ e, inTreeT K.b e → A0 e = 0)
    (F : Field (Torus Lf) (Lie N) → ℝ) (p : MvPolynomial (MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) ℝ)
    (hF : ∀ A : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      F A = eval (Lib.Gaussian.coordV (Sum.elim (fun x => A x.1) B)) p) :
    ∀ᵐ x ∂(multivariateGaussian 0 (covMatT (N := N) (gammaT K.params Lc Lf Kq))),
      F (A0 + fieldOfCoord x) = eval (fun a => Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => A0 x.1) B) a +
        (Lib.Torus.selM (Co := Link (Torus Lc)) (N := N) (Subtype.val : FreeT K.b Lf → Link (Torus Lf)) 1 *ᵥ x.ofLp) a) p := by
  filter_upwards [Lib.Torus.ae_tree_zero K.b _ hΓ (fun e he => Lib.Torus.gammaT_tree K Kq he e)] with x hx
  rw [hF _ (fun e he => by simp [hA0 e he, hx e he])]
  refine congrArg (fun W => eval W p) (funext fun a => ?_)
  rw [← Lib.Torus.coordV_shift Subtype.val 1 _ x a]
  refine congrArg (fun X => Lib.Gaussian.coordV X a) (funext fun e => ?_)
  rcases e with y | c
  · simp [Real.sqrt_one]
  · simp

/-- The expectation of a function of `A₀ + Z` which is a polynomial on the fields vanishing on the tree. -/
theorem gauss_moment (K : Construction N ε) (Kq : Kern) (Lc Lf : ℕ+) (hΓ : CovPSDT N (gammaT K.params Lc Lf Kq))
    (B : Field (Torus Lc) (Lie N)) (A0 : Field (Torus Lf) (Lie N)) (hA0 : ∀ e, inTreeT K.b e → A0 e = 0)
    (F : Field (Torus Lf) (Lie N) → ℝ) (p : MvPolynomial (MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) ℝ)
    (hF : ∀ A : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      F A = eval (Lib.Gaussian.coordV (Sum.elim (fun x => A x.1) B)) p) :
    gaussExpT (N := N) (gammaT K.params Lc Lf Kq) (fun Z => F (A0 + Z)) =
      eval (Lib.Gaussian.coordV (Sum.elim (fun x => A0 x.1) B)) (Lib.Gaussian.heatT (Lib.Gaussian.ghat (gammaTor K Kq Lc Lf)) p) := by
  classical
  unfold gaussExpT
  set V := Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => A0 x.1) B)
  have hsel := Lib.Gaussian.integral_eval_mulVec (covMatT (N := N) (gammaT K.params Lc Lf Kq)) hΓ
    (Lib.Torus.selM (Co := Link (Torus Lc)) (N := N) (Subtype.val : FreeT K.b Lf → Link (Torus Lf)) 1) V p
  have hcov : (fun a b => ((Lib.Torus.selM (Co := Link (Torus Lc)) (N := N)
      (Subtype.val : FreeT K.b Lf → Link (Torus Lf)) 1 * covMatT (N := N) (gammaT K.params Lc Lf Kq) *
      (Lib.Torus.selM Subtype.val 1)ᵀ : Matrix (MSlot (FreeT K.b Lf) (Link (Torus Lc)) N)
        (MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) ℝ) a b)) = Lib.Gaussian.ghat (gammaTor K Kq Lc Lf) := by
    funext a b
    rw [Lib.Torus.selM_cov _ zero_le_one, one_mul]
    rfl
  rw [hcov] at hsel
  rw [← hsel]
  exact integral_congr_ae (ae_moment_eq K Kq Lc Lf hΓ B A0 hA0 F p hF)

/-- Such a function of `A₀ + Z` is integrable. -/
theorem integrable_moment (K : Construction N ε) (Kq : Kern) (Lc Lf : ℕ+)
    (hΓ : CovPSDT N (gammaT K.params Lc Lf Kq))
    (B : Field (Torus Lc) (Lie N)) (A0 : Field (Torus Lf) (Lie N)) (hA0 : ∀ e, inTreeT K.b e → A0 e = 0)
    (F : Field (Torus Lf) (Lie N) → ℝ) (p : MvPolynomial (MSlot (FreeT K.b Lf) (Link (Torus Lc)) N) ℝ)
    (hF : ∀ A : Field (Torus Lf) (Lie N), (∀ e, inTreeT K.b e → A e = 0) →
      F A = eval (Lib.Gaussian.coordV (Sum.elim (fun x => A x.1) B)) p) :
    Integrable (fun x => F (A0 + fieldOfCoord x))
      (multivariateGaussian 0 (covMatT (N := N) (gammaT K.params Lc Lf Kq))) := by
  classical
  set M := Lib.Torus.selM (Co := Link (Torus Lc)) (N := N) (Subtype.val : FreeT K.b Lf → Link (Torus Lf)) 1
  have h := Lib.Gaussian.integrable_evA (M * covMatT (N := N) (gammaT K.params Lc Lf Kq) * Mᵀ)
    (Lib.Gaussian.coordV (Sum.elim (fun x : FreeT K.b Lf => A0 x.1) B)) p
  rw [← map_matCLM_multivariateGaussian hΓ M] at h
  have h2 := (integrable_map_measure (Lib.Gaussian.continuous_evA _ _).aestronglyMeasurable
    (matCLM M).continuous.aemeasurable).1 h
  refine h2.congr ?_
  filter_upwards [ae_moment_eq K Kq Lc Lf hΓ B A0 hA0 F p hF] with x hx
  rw [hx]
  rfl

theorem evalFin_substJ {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Co] (J : Fi → Co → ℝ) {d : ℕ}
    (F : MKern Fi Co N d) (B : Co →₀ Lie N) :
    (MKern.substJ J F).evalFin B = kernEvalT F (Sum.elim (fun x => ∑ c, J x c • B c) (fun c => B c)) := by
  set X : Fi ⊕ Co → Lie N := Sum.elim (fun x => ∑ c, J x c • B c) (fun c => B c)
  have hX : ∀ (e : Fi ⊕ Co) (α : LieIdx N),
      ∑ c, slotS J e c * inner ℝ (lieBasis N α) (B c) = inner ℝ (lieBasis N α) (X e) := by
    intro e α
    rcases e with x | c'
    · simp [X, slotS, inner_sum, inner_smul_right]
    · simp [X, slotS]
  have h1 : (MKern.substJ J F).evalFin B = ∑ c : Fin d → Co, ∑ α : Fin d → LieIdx N,
      MKern.substJ J F (fun i => (c i, α i)) * ∏ i, inner ℝ (lieBasis N (α i)) (B (c i)) := by
    unfold CKern.evalFin
    refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc => Finset.sum_eq_zero fun α _ => ?_
    rw [Fintype.mem_piFinset] at hc
    push Not at hc
    obtain ⟨i, hi⟩ := hc
    rw [Finsupp.notMem_support_iff] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, inner_zero_right]), mul_zero]
  rw [h1]
  unfold kernEvalT
  rw [← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fi ⊕ Co) (fun _ => LieIdx N)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  simp only [← hX, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  simp only [MKern.substJ, substTerm, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun α _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

end YMFlow.M2.Proofs.HeatGauss
