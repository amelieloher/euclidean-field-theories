module

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import YMFlow.M1.Defs.Lemmas
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Gaussian.Gaussian01
public import YMFlow.Lib.Gaussian.Gaussian02
public import YMFlow.Lib.Gaussian.Gaussian03
public import YMFlow.Lib.LatticeSym.LatticeSym02

/-!
# YMFlow.Lib.Poly.Poly02

Library subject `Poly`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M2.Proofs.HeatOps.Basic`
- `YMFlow.M2.Proofs.HeatOps.Subst`
- `YMFlow.M2.Proofs.PolyBridge.Eval`
- `YMFlow.M2.Proofs.PolyBridge.Subst`
- `YMFlow.M2.Proofs.PolyBridge.Brack`
- `YMFlow.M2.Proofs.PolyBridge.Funs`
- `YMFlow.M2.Proofs.PolyBridge.Interp`
- `YMFlow.M2.Proofs.PolyBridge.Cov`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Poly

open scoped ENNReal NNReal
open Function
open YMFlow YMFlow.M2
variable {N : ℕ}

theorem posDiam_le {X R : Type} [CommRing R] [CoordAbs R] (pos : X → Pt R) {d : ℕ} (es : Fin d → X) {D : ℕ}
    (h : ∀ a b, pdist (pos (es a)) (pos (es b)) ≤ D) : YMFlow.M2.posDiam pos es ≤ D :=
  Finset.sup_le fun st _ => h st.1 st.2

theorem pdist_self' {R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] (x : Pt R) : pdist x x = 0 := by
  unfold pdist
  simp [sub_self, YMFlow.M2.CoordAbsLaws.zero]

theorem posDiam_subst_le {Fi Co R : Type} [CommRing R] [CoordAbs R] [YMFlow.M2.CoordAbsLaws R] (pos : Fi ⊕ Co → Pt R)
    {d : ℕ} (e : Fin d → Fi ⊕ Co) (cs : Fin d → Co) :
    YMFlow.M2.posDiam (pos ∘ Sum.inr) cs ≤ YMFlow.M2.posDiam pos e + ∑ k, pdist (pos (e k)) (pos (Sum.inr (cs k))) := by
  refine posDiam_le _ _ fun a b => ?_
  by_cases hab : a = b
  · subst hab
    rw [pdist_self']
    exact Nat.zero_le _
  have h1 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (pos (Sum.inr (cs a))) (pos (e a)) (pos (Sum.inr (cs b)))
  have h2 := YMFlow.Lib.LatticeSym.pdist_triangle_HeatOps (pos (e a)) (pos (e b)) (pos (Sum.inr (cs b)))
  have h3 := YMFlow.Lib.LatticeSym.pdist_le_posDiam pos e a b
  have h4 : pdist (pos (e a)) (pos (Sum.inr (cs a))) + pdist (pos (e b)) (pos (Sum.inr (cs b))) ≤
      ∑ k, pdist (pos (e k)) (pos (Sum.inr (cs k))) := by
    rw [← Finset.sum_pair (f := fun k => pdist (pos (e k)) (pos (Sum.inr (cs k)))) hab]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [YMFlow.Lib.LatticeSym.pdist_comm'_HeatOps (pos (Sum.inr (cs a))) (pos (e a))] at h1
  show pdist (pos (Sum.inr (cs a))) (pos (Sum.inr (cs b))) ≤ _
  omega

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The chain rule for the value of a polynomial at a differentiable point. -/
theorem hasFDerivAt_eval_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → σ → ℝ} {g' : E →L[ℝ] (σ → ℝ)} {x : E} (hg : HasFDerivAt g g' x) (q : MvPolynomial σ ℝ) :
    HasFDerivAt (fun y => eval (g y) q)
      (∑ a, eval (g x) (pderiv a q) • ((ContinuousLinearMap.proj a).comp g')) x := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const c x
  | add p q hp hq =>
    simp only [map_add]
    refine (hp.add hq).congr_fderiv ?_
    simp only [add_smul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    have hx : HasFDerivAt (fun y => g y a) ((ContinuousLinearMap.proj a).comp g') x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ => ℝ) a).hasFDerivAt.comp x hg
    simp only [map_mul, eval_X]
    refine (hp.mul hx).congr_fderiv ?_
    ext v
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, FunLike.coe_sum,
      Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [Finset.sum_congr rfl (fun b _ => add_mul _ _ _), Finset.sum_add_distrib, Finset.mul_sum, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun b _ => by ring
    · rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp

theorem differentiable_eval (q : MvPolynomial σ ℝ) : Differentiable ℝ fun v : σ → ℝ => eval v q :=
  fun v => (hasFDerivAt_eval_comp (hasFDerivAt_id (𝕜 := ℝ) v) q).differentiableAt

/-- The derivative of a polynomial along a line. -/
theorem hasDerivAt_eval_line (V U : σ → ℝ) (q : MvPolynomial σ ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => eval (V + s • U) q) (∑ a, U a * eval (V + s • U) (pderiv a q)) s := by
  have hg : HasFDerivAt (fun s : ℝ => V + s • U) ((ContinuousLinearMap.id ℝ ℝ).smulRight U) s :=
    ((hasFDerivAt_id (𝕜 := ℝ) s).smul_const U).const_add V
  have h := (hasFDerivAt_eval_comp hg q).hasDerivAt
  convert h using 1
  simp [mul_comm]

omit [Fintype σ] [DecidableEq σ] in
/-- A polynomial at an affine image of the Gaussian vector is integrable (any covariance). -/
theorem integrable_eval_affine {κ : Type} [Fintype κ] [DecidableEq κ] (S : Matrix κ κ ℝ) (V : σ → ℝ)
    (M : Matrix σ κ ℝ) (q : MvPolynomial σ ℝ) :
    Integrable (fun x : EuclideanSpace ℝ κ => eval (fun a => V a + (M *ᵥ x.ofLp) a) q)
      (multivariateGaussian 0 S) := by
  have e : ∀ x : EuclideanSpace ℝ κ, eval (fun a => V a + (M *ᵥ x.ofLp) a) q =
      YMFlow.Lib.Gaussian.evA 0 (bind₁ (fun a => C (V a) + ∑ k, C (M a k) * X k) q) x := by
    intro x
    simp only [YMFlow.Lib.Gaussian.evA, Pi.zero_apply, zero_add]
    change _ = eval₂Hom (RingHom.id ℝ) _ _
    rw [eval₂Hom_bind₁]
    change eval _ q = eval _ q
    congr 2
    funext a
    simp [Matrix.mulVec, dotProduct]
  simp only [e]
  exact YMFlow.Lib.Gaussian.integrable_evA S 0 _

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory ProbabilityTheory MvPolynomial
open scoped Matrix
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

/-- The slots of the torus pair. -/
abbrev Sl (Lc Lf : ℕ+) (N : ℕ) : Type := MSlot (Link (Torus Lf)) (Link (Torus Lc)) N

/-- The coordinates of the pair `(A, B)`. -/
abbrev cW (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) : Sl Lc Lf N → ℝ :=
  YMFlow.Lib.Gaussian.coordV (Sum.elim A B)

theorem cW_apply_inl (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (e : Link (Torus Lf))
    (α : LieIdx N) : cW A B (Sum.inl e, α) = inner ℝ (lieBasis N α) (A e) := rfl

theorem cW_apply_inr (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) (c : Link (Torus Lc))
    (α : LieIdx N) : cW A B (Sum.inr c, α) = inner ℝ (lieBasis N α) (B c) := rfl

theorem cW_add (A A' : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N)) :
    cW (A + A') B = cW A B + cW A' 0 := by
  funext a
  rcases a with ⟨e | c, α⟩
  · simp [cW_apply_inl, inner_add_right]
  · simp [cW_apply_inr]

theorem cW_smul (s : ℝ) (A : Field (Torus Lf) (Lie N)) : cW (s • A) (0 : Field (Torus Lc) (Lie N)) =
    s • cW A 0 := by
  funext a
  rcases a with ⟨e | c, α⟩
  · simp [cW_apply_inl, inner_smul_right]
  · simp [cW_apply_inr]

/-- The coordinates of the field `u_β` at the link `e`. -/
theorem cW_atLink_basis (e : Link (Torus Lf)) (β : LieIdx N) :
    cW (atLink e (lieBasis N β)) (0 : Field (Torus Lc) (Lie N)) = Pi.single (Sum.inl e, β) 1 := by
  funext a
  rcases a with ⟨e' | c, α⟩
  · simp only [cW_apply_inl, atLink, Pi.single_apply, Prod.mk.injEq, Sum.inl.injEq]
    by_cases h : e' = e
    · subst h; simp [(lieBasis N).inner_eq_ite, eq_comm]
    · simp [h]
  · simp [cW_apply_inr]

theorem differentiable_cW_atLink (A : Field (Torus Lf) (Lie N)) (B : Field (Torus Lc) (Lie N))
    (e : Link (Torus Lf)) : Differentiable ℝ fun X : Lie N => cW (A + atLink e X) B := by
  rw [differentiable_pi]
  intro a
  rcases a with ⟨e' | c, α⟩
  · simp only [cW_apply_inl, Pi.add_apply, atLink, Pi.single_apply]
    by_cases h : e' = e
    · simp only [h, if_true]
      exact (differentiable_const _).inner ℝ ((differentiable_const _).add differentiable_id)
    · simp only [h, if_false, add_zero]
      exact differentiable_const _
  · simp only [cW_apply_inr]
    exact differentiable_const _

/-- The derivative at `0` in the direction `u_β` of a vector of polynomial functions of `A + (X at e)`. -/
theorem fderiv_polyVec {ι F : Type} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : ι → MvPolynomial (Sl Lc Lf N) ℝ) (v : ι → F) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (e : Link (Torus Lf)) (β : LieIdx N) :
    fderiv ℝ (fun X : Lie N => ∑ i, eval (cW (A + atLink e X) B) (q i) • v i) 0 (lieBasis N β) =
      ∑ i, eval (cW A B) (pderiv (Sum.inl e, β) (q i)) • v i := by
  set G := fun X : Lie N => ∑ i, eval (cW (A + atLink e X) B) (q i) • v i with hG
  have hd : DifferentiableAt ℝ G 0 := by
    refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.smul_const ?_ _
    exact ((differentiable_eval (q i)).comp (differentiable_cW_atLink A B e)) 0
  have h1 : HasDerivAt (fun s : ℝ => G (s • lieBasis N β)) (fderiv ℝ G 0 (lieBasis N β)) 0 := by
    have h0 : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • lieBasis N β) := by
      rw [zero_smul]; exact hd.hasFDerivAt
    have := h0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const (lieBasis N β))
    rw [one_smul] at this
    exact this
  have hline : ∀ s : ℝ, cW (A + atLink e (s • lieBasis N β)) B =
      cW A B + s • (Pi.single (Sum.inl e, β) 1 : Sl Lc Lf N → ℝ) := by
    intro s
    rw [cW_add, ← cW_atLink_basis, ← cW_smul]
    congr 2
    funext f
    simp [atLink, Pi.single_apply]
  have h2 : HasDerivAt (fun s : ℝ => G (s • lieBasis N β))
      (∑ i, eval (cW A B) (pderiv (Sum.inl e, β) (q i)) • v i) 0 := by
    simp only [hG, hline]
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasDerivAt_eval_line (cW A B) (Pi.single (Sum.inl e, β) 1) (q i) 0).smul_const (v i)
    convert this using 2 with i
    congr 1
    rw [Finset.sum_eq_single (Sum.inl e, β) (fun b _ hb => by simp [hb]) (by simp)]
    simp
  exact h1.unique h2

/-- The coordinate gradient of a polynomial function of the fine field. -/
theorem coordGrad_poly (q : MvPolynomial (Sl Lc Lf N) ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (e : Link (Torus Lf)) :
    coordGrad (fun A' => eval (cW A' B) q) A e =
      ∑ α, eval (cW A B) (pderiv (Sum.inl e, α) q) • lieBasis N α := by
  refine (lieBasis N).toBasis.ext_elem fun β => ?_
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [real_inner_comm, inner_coordGrad]
  have h := fderiv_polyVec (fun _ : Unit => q) (fun _ => (1 : ℝ)) A B e β
  simp only [Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, mul_one] at h
  rw [h, inner_sum, Finset.sum_eq_single β (fun α _ hα => by
    rw [inner_smul_right, (lieBasis N).inner_eq_ite, if_neg (Ne.symm hα), mul_zero]) (by simp)]
  rw [inner_smul_right, (lieBasis N).inner_eq_ite, if_pos rfl, mul_one]

/-- The expectation `E[q(A₀ + Z, B)]` of a polynomial under the Gaussian field. -/
def gE (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (Sl Lc Lf N) ℝ) : ℝ :=
  gaussExpT (N := N) Γ fun Z => eval (cW (A0 + Z) B) q

theorem gE_eq_integral (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B q = ∫ x, eval (cW (A0 + Real.sqrt 1 • fieldOfCoord x) B) q
      ∂(multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  simp [gE, gaussExpT]

theorem gE_C_mul (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) (c : ℝ) (q : MvPolynomial (Sl Lc Lf N) ℝ) :
    gE Γ A0 B (C c * q) = c * gE Γ A0 B q := by
  simp only [gE_eq_integral, map_mul, eval_C]
  exact integral_const_mul c _

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}

/-- The kernel of a linear substitution `τ` of the slots (`τ(e, y)`: old slot `e`, new slot `y`). -/
def subK {Y : Type} [Fintype Y] (τ : Fi ⊕ Co → Y → ℝ) {d : ℕ} (F : MKern Fi Co N d) :
    (Fin d → Y × LieIdx N) → ℝ :=
  fun s => ∑ e : Fin d → Fi ⊕ Co, (∏ i, τ (e i) (s i).1) * F (fun i => (e i, (s i).2))

/-- The substituted point: `(τ W)(e, α) = Σ_y τ(e, y) W(y, α)`. -/
def subW {Y : Type} [Fintype Y] (τ : Fi ⊕ Co → Y → ℝ) (W : Y × LieIdx N → ℝ) : MSlot Fi Co N → ℝ :=
  fun a => ∑ y, τ a.1 y * W (y, a.2)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem eval_polyK_subK {Y : Type} [Fintype Y] (τ : Fi ⊕ Co → Y → ℝ) {d : ℕ} (F : MKern Fi Co N d)
    (W : Y × LieIdx N → ℝ) : eval W (YMFlow.Lib.Gaussian.polyK (subK τ F)) = eval (subW τ W) (YMFlow.Lib.Gaussian.polyK F) := by
  rw [YMFlow.Lib.Gaussian.eval_polyK, YMFlow.Lib.Gaussian.eval_polyK]
  simp only [subK, subW, Finset.sum_mul]
  simp_rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Y) (fun _ => LieIdx N)).symm.sum_comp,
    ← (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fi ⊕ Co) (fun _ => LieIdx N)).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun ys _ => ?_
  rw [show (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Fi ⊕ Co) (fun _ => LieIdx N)).symm (e, α) =
    fun i => (e i, α i) from rfl,
    show (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => Y) (fun _ => LieIdx N)).symm (ys, α) =
    fun i => (ys i, α i) from rfl, Finset.prod_mul_distrib]
  ring

omit [DecidableEq Fi] [DecidableEq Co] in
theorem substSlots_eq_subK (σ : Fi ⊕ Co → Fi ⊕ Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) :
    MKern.substSlots σ F = subK σ F := by
  funext s
  simp [MKern.substSlots, subK, tsum_fintype]

omit [DecidableEq Fi] in
theorem substJ_eq_subK (J : Fi → Co → ℝ) {d : ℕ} (F : MKern Fi Co N d) :
    MKern.substJ J F = subK (slotS J) F := by
  funext s
  simp [MKern.substJ, substTerm, subK, tsum_fintype]

/-- `J` applied to the coarse coordinates, on the fine slots. -/
def wJ (J : Fi → Co → ℝ) (W : MSlot Fi Co N → ℝ) : MSlot Fi Co N → ℝ
  | (Sum.inl x, α) => ∑ c, J x c * W (Sum.inr c, α)
  | (Sum.inr c, α) => W (Sum.inr c, α)

/-- The point `ϑ W + (1-ϑ) J W` on the fine slots. -/
def wθ (J : Fi → Co → ℝ) (ϑ : ℝ) (W : MSlot Fi Co N → ℝ) : MSlot Fi Co N → ℝ :=
  fun a => wJ J W a + ϑ * (W a - wJ J W a)

theorem subW_slotTheta (J : Fi → Co → ℝ) (ϑ : ℝ) (W : MSlot Fi Co N → ℝ) :
    subW (slotTheta J ϑ) W = wθ J ϑ W := by
  funext a
  rcases a with ⟨x | c, α⟩
  · simp only [subW, wθ, wJ, Fintype.sum_sum_type, slotTheta]
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [if_true]
    rw [show ∀ u v w : ℝ, ϑ * u + v = w + ϑ * (u - w) ↔ v = (1 - ϑ) * w from fun u v w => by
      constructor <;> intro h <;> linarith]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · simp only [subW, wθ, wJ, Fintype.sum_sum_type, slotTheta, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single c (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp

omit [Fintype Fi] [DecidableEq Fi] in
theorem subW_slotS (J : Fi → Co → ℝ) (W : MSlot Fi Co N → ℝ) :
    subW (slotS J) (fun b : Co × LieIdx N => W (Sum.inr b.1, b.2)) = wJ J W := by
  funext a
  rcases a with ⟨x | c, α⟩
  · simp [subW, wJ, slotS]
  · simp only [subW, wJ, slotS]
    rw [Finset.sum_eq_single c (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem dfine_degLE {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) (x : Fi) (α : LieIdx N) :
    (MFam.dfine P x α).DegLE (D - 1) := by
  intro d hd
  funext s
  simp [MFam.dfine, hP (d + 1) (by omega), MKern.sym]

theorem polyF_dfine (P : MFam Fi Co N) (D : ℕ) (x : Fi) (α : LieIdx N) :
    YMFlow.Lib.Gaussian.polyF (MFam.dfine P x α) D = pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyF P (D + 1)) := by
  unfold YMFlow.Lib.Gaussian.polyF
  rw [Finset.sum_range_succ' (fun d => YMFlow.Lib.Gaussian.polyK (P d)), map_add, map_sum]
  have h0 : pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyK (P 0)) = 0 := by simp [YMFlow.Lib.Gaussian.polyK]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e : MFam.dfine P x α d = fun s => ((d : ℝ) + 1) * (P (d + 1)).sym (Fin.cons (Sum.inl x, α) s) := rfl
  rw [e, YMFlow.Lib.Gaussian.polyK_const_mul, ← YMFlow.Lib.Gaussian.polyK_msym (P (d + 1)), YMFlow.Lib.Gaussian.pderiv_polyK (YMFlow.Lib.Gaussian.isSymK_sym _)]

omit [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem heat_degLE (Γ : Fi → Fi → ℝ) (t : ℝ) {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D) :
    (MFam.heat Γ t Q).DegLE D := by
  intro d hd
  funext s
  have hs : ∀ k, Q.symF (d + 2 * k) = 0 := fun k => by
    funext s'; simp [MFam.symF, hQ (d + 2 * k) (by omega), MKern.sym]
  simp [MFam.heat, YMFlow.Lib.Gaussian.iterate_lapF_eq_zero Γ _ _ d (hs _)]

omit [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
/-- The heat kernel is a finite sum in the powers of `t`. -/
theorem heat_eq_sum (Γ : Fi → Fi → ℝ) (t : ℝ) {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) :
    MFam.heat Γ t Q d s = ∑ k ∈ Finset.range (D + 1), t ^ k / k.factorial * ((MFam.lapF Γ)^[k] Q.symF) d s := by
  unfold MFam.heat
  refine tsum_eq_sum fun k hk => ?_
  simp only [Finset.mem_range, not_lt] at hk
  have hs : Q.symF (d + 2 * k) = 0 := by
    funext s'; simp [MFam.symF, hQ (d + 2 * k) (by omega), MKern.sym]
  rw [YMFlow.Lib.Gaussian.iterate_lapF_eq_zero Γ _ k d hs]
  simp

theorem bracket_degLE (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D)
    (x : Fi) (α : LieIdx N) : (MFam.bracket Γ J P x α).DegLE (D - 1) := by
  intro d hd
  funext s
  simp only [MFam.bracket, Pi.zero_apply]
  refine (intervalIntegral.integral_congr fun ϑ _ => ?_).trans intervalIntegral.integral_zero
  simp only [heat_degLE Γ (1 - ϑ ^ 2) (dfine_degLE hP x α) d hd]
  simp [MKern.substSlots]

omit [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem continuous_heat (Γ : Fi → Fi → ℝ) {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D) (d : ℕ)
    (s : Fin d → MSlot Fi Co N) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun ϑ => MFam.heat Γ (f ϑ) Q d s := by
  simp only [heat_eq_sum Γ _ hQ d s]
  fun_prop

omit [Fintype Fi] [Fintype Co] in
theorem continuous_slotTheta (J : Fi → Co → ℝ) (a b : Fi ⊕ Co) : Continuous fun ϑ => slotTheta J ϑ a b := by
  rcases a with x | c <;> rcases b with y | c'
  · simp only [slotTheta]; split_ifs <;> fun_prop
  · simp only [slotTheta]; fun_prop
  · simp only [slotTheta]; fun_prop
  · simp only [slotTheta]; fun_prop

omit [DecidableEq Fi] [DecidableEq Co] in
theorem continuous_subK {Y : Type} [Fintype Y] {d : ℕ} (τ : ℝ → Fi ⊕ Co → Y → ℝ)
    (hτ : ∀ a b, Continuous fun ϑ => τ ϑ a b) (F : ℝ → MKern Fi Co N d) (hF : ∀ e, Continuous fun ϑ => F ϑ e)
    (s : Fin d → Y × LieIdx N) : Continuous fun ϑ => subK (τ ϑ) (F ϑ) s := by
  unfold subK
  refine continuous_finsetSum _ fun e _ => ?_
  exact (continuous_finsetProd _ fun i _ => hτ _ _).mul (hF _)

theorem continuous_bracketInt (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {Q : MFam Fi Co N} {D : ℕ} (hQ : Q.DegLE D)
    (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    Continuous fun ϑ : ℝ => MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) Q d) s := by
  simp only [substSlots_eq_subK]
  exact continuous_subK (fun ϑ => slotTheta J ϑ) (fun a b => continuous_slotTheta J a b) _
    (fun e => continuous_heat Γ hQ d e (by fun_prop)) s

omit [DecidableEq Fi] [DecidableEq Co] in
/-- The value, after a linear map, of a family of kernels given by interval integrals. -/
theorem eval_polyF_integral (L : MvPolynomial (MSlot Fi Co N) ℝ →ₗ[ℝ] MvPolynomial (MSlot Fi Co N) ℝ)
    (F : ℝ → MFam Fi Co N) (hF : ∀ d s, Continuous fun ϑ => F ϑ d s) (D : ℕ) (W : MSlot Fi Co N → ℝ)
    (a b : ℝ) :
    eval W (L (YMFlow.Lib.Gaussian.polyF (fun d s => ∫ ϑ in a..b, F ϑ d s) D)) = ∫ ϑ in a..b, eval W (L (YMFlow.Lib.Gaussian.polyF (F ϑ) D)) := by
  have e : ∀ G : MFam Fi Co N, eval W (L (YMFlow.Lib.Gaussian.polyF G D)) =
      ∑ d ∈ Finset.range (D + 1), ∑ s : Fin d → MSlot Fi Co N, G d s * eval W (L (∏ i, X (s i))) := by
    intro G
    simp only [YMFlow.Lib.Gaussian.polyF, YMFlow.Lib.Gaussian.polyK, map_sum, ← smul_eq_C_mul, map_smul, smul_eval]
  rw [e]
  simp only [e]
  rw [intervalIntegral.integral_finsetSum (fun d _ => ?_)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun s _ => ?_)]
    · exact Finset.sum_congr rfl fun s _ => (intervalIntegral.integral_mul_const _ _).symm
    · exact ((hF d s).mul continuous_const).intervalIntegrable _ _
  · exact (continuous_finsetSum _ fun s _ => (hF d s).mul continuous_const).intervalIntegrable _ _

/-- Two polynomials with the same values along lines have the same directional derivatives. -/
theorem deriv_eq_of_line {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {q : MvPolynomial σ ℝ} {q' : MvPolynomial τ ℝ} {W U : σ → ℝ} {V U' : τ → ℝ}
    (h : ∀ s : ℝ, eval (W + s • U) q = eval (V + s • U') q') :
    ∑ a, U a * eval W (pderiv a q) = ∑ a, U' a * eval V (pderiv a q') := by
  have h1 := hasDerivAt_eval_line W U q 0
  have h2 := hasDerivAt_eval_line V U' q' 0
  simp only [zero_smul, add_zero] at h1 h2
  rw [show (fun s : ℝ => eval (W + s • U) q) = fun s => eval (V + s • U') q' from funext h] at h1
  exact h1.unique h2

/-- `∂_{(y,β)}` of the substituted kernel at a fine slot. -/
theorem eval_pderiv_subK_theta (J : Fi → Co → ℝ) (ϑ : ℝ) {d : ℕ} (F : MKern Fi Co N d) (W : MSlot Fi Co N → ℝ)
    (y : Fi) (β : LieIdx N) :
    eval W (pderiv (Sum.inl y, β) (YMFlow.Lib.Gaussian.polyK (subK (slotTheta J ϑ) F))) =
      ϑ * eval (wθ J ϑ W) (pderiv (Sum.inl y, β) (YMFlow.Lib.Gaussian.polyK F)) := by
  set c : MSlot Fi Co N := (Sum.inl y, β)
  have hU : subW (slotTheta J ϑ) (Pi.single c 1 : MSlot Fi Co N → ℝ) = ϑ • Pi.single c 1 := by
    funext a
    rcases a with ⟨x | c', α⟩
    · simp only [subW, Fintype.sum_sum_type, slotTheta, Pi.smul_apply, smul_eq_mul, c]
      rw [Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)]
      by_cases hx : x = y
      · subst hx; by_cases hα : α = β <;> simp [hα]
      · simp [hx, Pi.single_apply]
    · simp [subW, slotTheta, c, Pi.single_apply]
  have hlin : ∀ s : ℝ, eval (W + s • Pi.single c 1) (YMFlow.Lib.Gaussian.polyK (subK (slotTheta J ϑ) F)) =
      eval (wθ J ϑ W + s • (ϑ • Pi.single c 1)) (YMFlow.Lib.Gaussian.polyK F) := by
    intro s
    rw [eval_polyK_subK, ← subW_slotTheta, ← hU]
    congr 2
    funext a
    simp [subW, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
  have := deriv_eq_of_line hlin
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)] at this
  simpa using this

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The heat polynomial with the covariance `t G` is a polynomial in `t`. -/
theorem eval_heatN_smul (G : σ → σ → ℝ) (M : ℕ) (t : ℝ) (q : MvPolynomial σ ℝ) (V : σ → ℝ) :
    eval V (YMFlow.Lib.Gaussian.heatN (fun a b => t * G a b) M q) =
      ∑ m ∈ Finset.range M, t ^ m / m.factorial * eval V ((YMFlow.Lib.Gaussian.lapP G)^[m] q) := by
  simp only [YMFlow.Lib.Gaussian.heatN, YMFlow.Lib.Gaussian.iterate_lapP_smul, map_sum, map_mul, eval_C]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem continuous_evalHeat (G : σ → σ → ℝ) (M : ℕ) (q : MvPolynomial σ ℝ) {f : ℝ → ℝ} {V : ℝ → σ → ℝ}
    (hf : Continuous f) (hV : Continuous V) :
    Continuous fun ϑ => eval (V ϑ) (YMFlow.Lib.Gaussian.heatN (fun a b => f ϑ * G a b) M q) := by
  simp only [eval_heatN_smul]
  refine continuous_finsetSum _ fun m _ => (hf.pow m |>.div_const _).mul ?_
  exact (differentiable_eval _).continuous.comp hV

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}

omit [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] in
theorem degLE_mono {P : MFam Fi Co N} {D D' : ℕ} (hP : P.DegLE D) (h : D ≤ D') : P.DegLE D' :=
  fun d hd => hP d (by omega)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem polyF_succ_of_degLE {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) : YMFlow.Lib.Gaussian.polyF P (D + 1) = YMFlow.Lib.Gaussian.polyF P D := by
  unfold YMFlow.Lib.Gaussian.polyF
  rw [Finset.sum_range_succ, hP (D + 1) (by omega), YMFlow.Lib.Gaussian.polyK_zero, add_zero]

omit [DecidableEq Fi] [DecidableEq Co] in
/-- Kernels above the degree do not change the polynomial. -/
theorem polyF_of_degLE {P : MFam Fi Co N} {D T : ℕ} (hP : P.DegLE D) (h : D ≤ T) : YMFlow.Lib.Gaussian.polyF P T = YMFlow.Lib.Gaussian.polyF P D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => rfl
  | succ k ih => rw [← add_assoc, polyF_succ_of_degLE (degLE_mono hP (by omega)), ih (by omega)]

omit [Fintype Fi] [DecidableEq Fi] [DecidableEq Co] in
theorem wθ_eq_line (J : Fi → Co → ℝ) (ϑ : ℝ) (W : MSlot Fi Co N → ℝ) :
    wθ J ϑ W = wJ J W + ϑ • (W - wJ J W) := by
  funext a; simp [wθ]

omit [Fintype Fi] [DecidableEq Fi] [DecidableEq Co] in
theorem continuous_wθ (J : Fi → Co → ℝ) (W : MSlot Fi Co N → ℝ) : Continuous fun ϑ => wθ J ϑ W := by
  simp only [wθ_eq_line]
  fun_prop

/-- The polynomial `br_{x,α}` of the kernel `f_{[x,α]}`. -/
def brP (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (P : MFam Fi Co N) (D : ℕ) (x : Fi) (α : LieIdx N) :
    MvPolynomial (MSlot Fi Co N) ℝ :=
  YMFlow.Lib.Gaussian.polyF (MFam.bracket Γ J P x α) D

/-- `YMFlow.Lib.Gaussian.polyF` of the heat flow of `∂p`, `P` of degree at most `D`. -/
theorem polyF_heat_dfine (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) {P : MFam Fi Co N} {D : ℕ}
    (hP : P.DegLE D) (x : Fi) (α : LieIdx N) (t : ℝ) :
    YMFlow.Lib.Gaussian.polyF (MFam.heat Γ t (MFam.dfine P x α)) D =
      YMFlow.Lib.Gaussian.heatN (fun a b => t * YMFlow.Lib.Gaussian.ghat Γ a b) (D + 1) (pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyF P D)) := by
  rw [show YMFlow.Lib.Gaussian.polyF (MFam.heat Γ t (MFam.dfine P x α)) D =
      ∑ d ∈ Finset.range (D + 1), YMFlow.Lib.Gaussian.polyK (MFam.heat Γ t (MFam.dfine P x α) d) from rfl,
    YMFlow.Lib.Gaussian.polyK_heat Γ hΓ t _ D (degLE_mono (dfine_degLE hP x α) (by omega))]
  congr 1
  rw [polyF_dfine, polyF_succ_of_degLE hP]

/-- The value of `br_{x,α}`. -/
theorem eval_brP (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (J : Fi → Co → ℝ) {P : MFam Fi Co N} {D : ℕ}
    (hP : P.DegLE D) (x : Fi) (α : LieIdx N) (W : MSlot Fi Co N → ℝ) :
    eval W (brP Γ J P D x α) = ∫ ϑ in (0 : ℝ)..1, eval (wθ J ϑ W)
      (YMFlow.Lib.Gaussian.heatN (fun a b => (1 - ϑ ^ 2) * YMFlow.Lib.Gaussian.ghat Γ a b) (D + 1) (pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyF P D))) := by
  have h := eval_polyF_integral LinearMap.id
    (fun ϑ d s => MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s)
    (fun d s => continuous_bracketInt Γ J (dfine_degLE hP x α) d s) D W 0 1
  simp only [LinearMap.id_apply] at h
  unfold brP
  rw [show MFam.bracket Γ J P x α = fun d s => ∫ ϑ in (0 : ℝ)..1,
    MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s from rfl, h]
  refine intervalIntegral.integral_congr fun ϑ _ => ?_
  unfold YMFlow.Lib.Gaussian.polyF
  simp only [substSlots_eq_subK, map_sum, eval_polyK_subK, subW_slotTheta]
  rw [← map_sum]
  change eval (wθ J ϑ W) (YMFlow.Lib.Gaussian.polyF (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α)) D) = _
  rw [polyF_heat_dfine Γ hΓ hP]
  simp only [YMFlow.Lib.Gaussian.polyF, map_sum]

/-- The value of `∂_{yβ} br_{x,α}`. -/
theorem eval_pderiv_brP (Γ : Fi → Fi → ℝ) (hΓ : ∀ x y, Γ x y = Γ y x) (J : Fi → Co → ℝ) {P : MFam Fi Co N}
    {D : ℕ} (hP : P.DegLE D) (x : Fi) (α : LieIdx N) (y : Fi) (β : LieIdx N) (W : MSlot Fi Co N → ℝ) :
    eval W (pderiv (Sum.inl y, β) (brP Γ J P D x α)) = ∫ ϑ in (0 : ℝ)..1, ϑ * eval (wθ J ϑ W)
      (YMFlow.Lib.Gaussian.heatN (fun a b => (1 - ϑ ^ 2) * YMFlow.Lib.Gaussian.ghat Γ a b) (D + 1)
        (pderiv (Sum.inl y, β) (pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyF P D)))) := by
  have h := eval_polyF_integral ((pderiv (Sum.inl y, β) : Derivation ℝ (MvPolynomial (MSlot Fi Co N) ℝ)
    (MvPolynomial (MSlot Fi Co N) ℝ)) : MvPolynomial (MSlot Fi Co N) ℝ →ₗ[ℝ] MvPolynomial (MSlot Fi Co N) ℝ)
    (fun ϑ d s => MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s)
    (fun d s => continuous_bracketInt Γ J (dfine_degLE hP x α) d s) D W 0 1
  simp only [Derivation.coeFn_coe] at h
  unfold brP
  rw [show MFam.bracket Γ J P x α = fun d s => ∫ ϑ in (0 : ℝ)..1,
    MKern.substSlots (slotTheta J ϑ) (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α) d) s from rfl, h]
  refine intervalIntegral.integral_congr fun ϑ _ => ?_
  unfold YMFlow.Lib.Gaussian.polyF
  simp only [substSlots_eq_subK, map_sum, eval_pderiv_subK_theta, ← Finset.mul_sum]
  congr 1
  rw [← map_sum, ← map_sum]
  change eval (wθ J ϑ W) (pderiv _ (YMFlow.Lib.Gaussian.polyF (MFam.heat Γ (1 - ϑ ^ 2) (MFam.dfine P x α)) D)) = _
  rw [polyF_heat_dfine Γ hΓ hP, YMFlow.Lib.Gaussian.pderiv_heatN]
  simp only [YMFlow.Lib.Gaussian.polyF, map_sum]

omit [DecidableEq Fi] [DecidableEq Co] in
/-- The polynomial of a product of kernels on complementary slots. -/
theorem polyK_split {p p' d : ℕ} (h : p + p' = d) (F : MKern Fi Co N p) (G : MKern Fi Co N p') :
    YMFlow.Lib.Gaussian.polyK (fun s : Fin d → MSlot Fi Co N => F (splitL h s) * G (splitR h s)) = YMFlow.Lib.Gaussian.polyK F * YMFlow.Lib.Gaussian.polyK G := by
  subst h
  unfold YMFlow.Lib.Gaussian.polyK
  rw [Finset.sum_mul_sum, ← (Fin.appendEquiv p p').sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
  have hL : splitL (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₁ := by
    funext i; simp [splitL]
  have hR : splitR (rfl : p + p' = p + p') ((Fin.appendEquiv p p') (s₁, s₂)) = s₂ := by
    funext i; simp [splitR]
  dsimp only
  rw [hL, hR]
  simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, Fin.prod_univ_add, map_mul]
  ring

theorem sum_range_of_vanish {R : Type} [AddCommMonoid R] (X : ℕ → R) {D T : ℕ} (hX : ∀ a, D < a → X a = 0)
    (h : D ≤ T) : ∑ a ∈ Finset.range (T + 1), X a = ∑ a ∈ Finset.range (D + 1), X a := by
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun a ha ha' => ?_).symm
  simp only [Finset.mem_range] at ha ha'
  exact hX a (by omega)

/-- The truncated Cauchy product of two finitely supported sequences. -/
theorem cauchy_trunc {R : Type} [CommSemiring R] (X Y : ℕ → R) {D1 D2 M : ℕ} (hX : ∀ a, D1 < a → X a = 0)
    (hY : ∀ b, D2 < b → Y b = 0) (h : D1 + D2 ≤ M) :
    ∑ d ∈ Finset.range (M + 1), ∑ a ∈ Finset.range (d + 1), X a * Y (d - a) =
      (∑ a ∈ Finset.range (D1 + 1), X a) * ∑ b ∈ Finset.range (D2 + 1), Y b := by
  rw [Finset.sum_comm' (t' := Finset.range (M + 1)) (s' := fun a => Finset.Ico a (M + 1))
    (fun d a => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have e : ∀ a ∈ Finset.range (M + 1), ∑ d ∈ Finset.Ico a (M + 1), X a * Y (d - a) =
      X a * ∑ b ∈ Finset.range (D2 + 1), Y b := by
    intro a ha
    rw [Finset.sum_Ico_eq_sum_range, ← Finset.mul_sum]
    simp only [Nat.add_sub_cancel_left]
    by_cases ha' : a ≤ D1
    · congr 1
      rw [show M + 1 - a = (M - a) + 1 by simp at ha; omega]
      exact sum_range_of_vanish Y hY (by omega)
    · rw [hX a (by omega), zero_mul, zero_mul]
  rw [Finset.sum_congr rfl e, ← Finset.sum_mul, sum_range_of_vanish X hX (by omega)]

theorem polyK_MG_deg (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (G P : MFam Fi Co N) (d : ℕ) :
    YMFlow.Lib.Gaussian.polyK (MFam.MG Γ J G P d) = ∑ a ∈ Finset.range (d + 1), ∑ t : Fi × Fi × LieIdx N,
      C (Γ t.1 t.2.1) * YMFlow.Lib.Gaussian.polyK (MFam.bracket Γ J P t.1 t.2.2 a) * YMFlow.Lib.Gaussian.polyK (MFam.dfine G t.2.1 t.2.2 (d - a)) := by
  unfold MFam.MG
  rw [YMFlow.Lib.Gaussian.polyK_msym, YMFlow.Lib.Gaussian.polyK_sum, ← Fin.sum_univ_eq_sum_range (fun a => ∑ t : Fi × Fi × LieIdx N,
      C (Γ t.1 t.2.1) * YMFlow.Lib.Gaussian.polyK (MFam.bracket Γ J P t.1 t.2.2 a) * YMFlow.Lib.Gaussian.polyK (MFam.dfine G t.2.1 t.2.2 (d - a)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [tsum_fintype]
  rw [YMFlow.Lib.Gaussian.polyK_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_assoc]
  rw [YMFlow.Lib.Gaussian.polyK_const_mul, polyK_split]

/-- The polynomial of the kernel `MFam.MG Γ J G P`: `Σ Γ(x,y) br_{xα} ∂_{yα} g`. -/
theorem polyF_MG (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) {G P : MFam Fi Co N} {D D' M : ℕ} (hP : P.DegLE D)
    (hG : G.DegLE D') (hM : D - 1 + (D' - 1) ≤ M) :
    YMFlow.Lib.Gaussian.polyF (MFam.MG Γ J G P) M = ∑ x, ∑ y, ∑ α, C (Γ x y) * brP Γ J P D x α *
      pderiv (Sum.inl y, α) (YMFlow.Lib.Gaussian.polyF G D') := by
  unfold YMFlow.Lib.Gaussian.polyF
  simp only [polyK_MG_deg]
  conv_lhs => arg 2; ext d; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun α _ => ?_
  simp only [mul_assoc]
  simp only [← Finset.mul_sum]
  congr 1
  have hX : ∀ a, D - 1 < a → YMFlow.Lib.Gaussian.polyK (MFam.bracket Γ J P x α a) = 0 := fun a ha => by
    rw [bracket_degLE Γ J hP x α a ha, YMFlow.Lib.Gaussian.polyK_zero]
  have hY : ∀ b, D' - 1 < b → YMFlow.Lib.Gaussian.polyK (MFam.dfine G y α b) = 0 := fun b hb => by
    rw [dfine_degLE hG y α b hb, YMFlow.Lib.Gaussian.polyK_zero]
  rw [cauchy_trunc _ _ hX hY hM, brP]
  have e1 : YMFlow.Lib.Gaussian.polyF (MFam.bracket Γ J P x α) D =
      ∑ a ∈ Finset.range (D - 1 + 1), YMFlow.Lib.Gaussian.polyK (MFam.bracket Γ J P x α a) :=
    sum_range_of_vanish _ hX (by omega)
  have e2 : pderiv (Sum.inl y, α) (∑ d ∈ Finset.range (D' + 1), YMFlow.Lib.Gaussian.polyK (G d)) =
      ∑ b ∈ Finset.range (D' - 1 + 1), YMFlow.Lib.Gaussian.polyK (MFam.dfine G y α b) := by
    rw [show ∑ d ∈ Finset.range (D' + 1), YMFlow.Lib.Gaussian.polyK (G d) = YMFlow.Lib.Gaussian.polyF G (D' + 1) from (polyF_succ_of_degLE hG).symm,
      ← polyF_dfine]
    exact sum_range_of_vanish _ hY (by omega)
  rw [e1, e2]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem wJ_cW (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : wJ J (cW A B) = cW (applyJT J B) B := by
  funext a
  rcases a with ⟨x | c, α⟩
  · simp [wJ, cW_apply_inl, cW_apply_inr, applyJT, inner_sum, inner_smul_right]
  · simp [wJ, cW_apply_inr]

theorem wθ_cW (J : Link (Torus Lf) → Link (Torus Lc) → ℝ) (ϑ : ℝ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : wθ J ϑ (cW A B) = cW (ϑ • A + (1 - ϑ) • applyJT J B) B := by
  funext a
  rw [wθ, wJ_cW]
  rcases a with ⟨x | c, α⟩
  · simp only [cW_apply_inl, Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right]
    ring
  · simp [cW_apply_inr]

theorem polyFn_eq (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (A : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) : M2.PolyBridge.polyFn P D A B = eval (cW A B) (YMFlow.Lib.Gaussian.polyF P D) :=
  YMFlow.Lib.Gaussian.polyEvalT_eq P D _

theorem polyFn_fun (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (B : Field (Torus Lc) (Lie N)) :
    (fun A' => M2.PolyBridge.polyFn P D A' B) = fun A' => eval (cW A' B) (YMFlow.Lib.Gaussian.polyF P D) :=
  funext fun A' => polyFn_eq P D A' B

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}

/-- `Σ_{m<M} m t^{m-1}/m! e_m = Σ_{m<M} t^m/m! e_{m+1}` when `e_M = 0`. -/
theorem sum_shift_deriv (t : ℝ) (e : ℕ → ℝ) (M : ℕ) (hM : e M = 0) :
    ∑ m ∈ Finset.range M, (m : ℝ) * t ^ (m - 1) / m.factorial * e m =
      ∑ m ∈ Finset.range M, t ^ m / m.factorial * e (m + 1) := by
  cases M with
  | zero => simp
  | succ M =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hM, mul_zero, add_zero]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field_simp

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {Fi Co : Type} [Fintype Fi] [Fintype Co] [DecidableEq Fi] [DecidableEq Co] {N : ℕ}
variable (Γ : Fi → Fi → ℝ) (J : Fi → Co → ℝ) (W : MSlot Fi Co N → ℝ) (M : ℕ)

/-- The heat-flow value along the interpolation. -/
def kθ (q : MvPolynomial (MSlot Fi Co N) ℝ) (ϑ : ℝ) : ℝ :=
  eval (wθ J ϑ W) (YMFlow.Lib.Gaussian.heatN (fun a b => (1 - ϑ ^ 2) * YMFlow.Lib.Gaussian.ghat Γ a b) M q)

theorem continuous_kθ (q : MvPolynomial (MSlot Fi Co N) ℝ) : Continuous (kθ Γ J W M q) :=
  continuous_evalHeat _ _ _ (by fun_prop) (continuous_wθ J W)

omit [DecidableEq Fi] [DecidableEq Co] in
theorem kθ_C_mul (c : ℝ) (p : MvPolynomial (MSlot Fi Co N) ℝ) (ϑ : ℝ) :
    kθ Γ J W M (C c * p) ϑ = c * kθ Γ J W M p ϑ := by
  simp [kθ, YMFlow.Lib.Gaussian.heatN_C_mul]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem kθ_sum {ι : Type} (s : Finset ι) (q : ι → MvPolynomial (MSlot Fi Co N) ℝ) (ϑ : ℝ) :
    kθ Γ J W M (∑ i ∈ s, q i) ϑ = ∑ i ∈ s, kθ Γ J W M (q i) ϑ := by
  simp [kθ, YMFlow.Lib.Gaussian.heatN_sum]

omit [DecidableEq Fi] [DecidableEq Co] in
theorem kθ_lap (q : MvPolynomial (MSlot Fi Co N) ℝ) (ϑ : ℝ) :
    kθ Γ J W M (YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ) q) ϑ =
      ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b / 2 * kθ Γ J W M (pderiv a (pderiv b q)) ϑ := by
  unfold YMFlow.Lib.Gaussian.lapP
  rw [kθ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kθ_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact kθ_C_mul Γ J W M (YMFlow.Lib.Gaussian.ghat Γ a b / 2) (pderiv a (pderiv b q)) ϑ

/-- The derivative of the interpolation. -/
theorem hasDerivAt_interp (p : MvPolynomial (MSlot Fi Co N) ℝ) (hp : p.totalDegree < 2 * M) (ϑ : ℝ) :
    HasDerivAt (kθ Γ J W M p)
      (∑ a, (W a - wJ J W a) * kθ Γ J W M (pderiv a p) ϑ -
        ϑ * ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b * kθ Γ J W M (pderiv a (pderiv b p)) ϑ) ϑ := by
  set Δ := W - wJ J W
  set t := 1 - ϑ ^ 2
  have hk : ∀ q, kθ Γ J W M q = fun ϑ => ∑ m ∈ Finset.range M,
      (1 - ϑ ^ 2) ^ m / m.factorial * eval (wJ J W + ϑ • Δ) ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] q) := by
    intro q
    funext ϑ
    rw [kθ, eval_heatN_smul, wθ_eq_line]
  rw [hk]
  have hD := HasDerivAt.fun_sum (u := Finset.range M) fun m _ =>
    ((((hasDerivAt_pow 2 ϑ).const_sub 1).pow m).div_const (m.factorial : ℝ)).mul
      (hasDerivAt_eval_line (wJ J W) Δ ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] p) ϑ)
  have hX : ∑ m ∈ Finset.range M, (m : ℝ) * t ^ (m - 1) / m.factorial *
      eval (wJ J W + ϑ • Δ) ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] p) =
      ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b / 2 * kθ Γ J W M (pderiv a (pderiv b p)) ϑ := by
    rw [sum_shift_deriv t _ M (by rw [YMFlow.Lib.Gaussian.iterate_lapP_eq_zero _ hp, map_zero]), ← kθ_lap, hk]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Function.iterate_succ_apply]
  have hY : ∑ m ∈ Finset.range M, t ^ m / m.factorial *
      ∑ a, Δ a * eval (wJ J W + ϑ • Δ) (pderiv a ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] p)) =
      ∑ a, (W a - wJ J W a) * kθ Γ J W M (pderiv a p) ϑ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [YMFlow.Lib.Gaussian.pderiv_iterate_lapP]
    simp only [Δ, Pi.sub_apply]
    ring
  have hS : ϑ * ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b * kθ Γ J W M (pderiv a (pderiv b p)) ϑ =
      2 * ϑ * ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b / 2 * kθ Γ J W M (pderiv a (pderiv b p)) ϑ := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hT : ∑ a, (W a - wJ J W a) * kθ Γ J W M (pderiv a p) ϑ -
      ϑ * ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b * kθ Γ J W M (pderiv a (pderiv b p)) ϑ =
      ∑ m ∈ Finset.range M, (-(2 * ϑ) * ((m : ℝ) * t ^ (m - 1) / m.factorial *
        eval (wJ J W + ϑ • Δ) ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] p)) + t ^ m / m.factorial *
        ∑ a, Δ a * eval (wJ J W + ϑ • Δ) (pderiv a ((YMFlow.Lib.Gaussian.lapP (YMFlow.Lib.Gaussian.ghat Γ))^[m] p))) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hX, hY]
    linear_combination (-1 : ℝ) * hS
  refine hD.congr_deriv ?_
  rw [hT]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Pi.pow_apply, t]
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring

/-- **The interpolation identity** for polynomials. -/
theorem interp_poly (hΓ : ∀ x y, Γ x y = Γ y x) {P : MFam Fi Co N} {D : ℕ} (hP : P.DegLE D) :
    eval W (YMFlow.Lib.Gaussian.polyF P D) - eval (wJ J W) (YMFlow.Lib.Gaussian.heatT (YMFlow.Lib.Gaussian.ghat Γ) (YMFlow.Lib.Gaussian.polyF P D)) =
      ∑ x, ∑ α, (W (Sum.inl x, α) - wJ J W (Sum.inl x, α)) * eval W (brP Γ J P D x α) -
        ∑ x, ∑ y, ∑ α, Γ x y * eval W (pderiv (Sum.inl y, α) (brP Γ J P D x α)) := by
  have hdeg : (YMFlow.Lib.Gaussian.polyF P D).totalDegree < 2 * (D + 1) := by have := YMFlow.Lib.Gaussian.totalDegree_polyF P D; omega
  have hcont : ∀ q, Continuous (kθ Γ J W (D + 1) q) := continuous_kθ Γ J W (D + 1)
  -- the endpoints
  have h1 : kθ Γ J W (D + 1) (YMFlow.Lib.Gaussian.polyF P D) 1 = eval W (YMFlow.Lib.Gaussian.polyF P D) := by
    rw [kθ, eval_heatN_smul, Finset.sum_eq_single 0 (fun m _ hm => by simp [hm]) (by simp)]
    have : wθ J 1 W = W := by funext a; simp [wθ]
    simp [this]
  have h0 : kθ Γ J W (D + 1) (YMFlow.Lib.Gaussian.polyF P D) 0 = eval (wJ J W) (YMFlow.Lib.Gaussian.heatT (YMFlow.Lib.Gaussian.ghat Γ) (YMFlow.Lib.Gaussian.polyF P D)) := by
    rw [kθ, YMFlow.Lib.Gaussian.heatN_eq_heatT _ (by have := YMFlow.Lib.Gaussian.totalDegree_polyF P D; omega)]
    have : wθ J 0 W = wJ J W := by funext a; simp [wθ]
    simp only [this, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_mul]
  -- the fundamental theorem of calculus
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun ϑ _ => hasDerivAt_interp Γ J W (D + 1) (YMFlow.Lib.Gaussian.polyF P D) hdeg ϑ) (by
      refine Continuous.intervalIntegrable ?_ _ _
      refine (continuous_finsetSum _ fun a _ => continuous_const.mul (hcont _)).sub
        (continuous_id.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hcont _))))
  rw [h1, h0] at hftc
  rw [← hftc]
  rw [intervalIntegral.integral_sub ?_ ?_]; rotate_left
  · exact (continuous_finsetSum _ fun a _ => continuous_const.mul (hcont _)).intervalIntegrable _ _
  · exact (continuous_id.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          continuous_const.mul (hcont _))).intervalIntegrable _ _
  congr 1
  · rw [intervalIntegral.integral_finsetSum fun a _ => ?_]; swap
    · exact (continuous_const.mul (hcont _)).intervalIntegrable _ _
    simp only [intervalIntegral.integral_const_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    simp only [wJ, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun α _ => ?_
    rw [eval_brP Γ hΓ J hP]
    rfl
  · have e : ∀ ϑ : ℝ, ϑ * ∑ a, ∑ b, YMFlow.Lib.Gaussian.ghat Γ a b * kθ Γ J W (D + 1) (pderiv a (pderiv b (YMFlow.Lib.Gaussian.polyF P D))) ϑ =
        ∑ x, ∑ y, ∑ α, Γ x y * (ϑ * kθ Γ J W (D + 1)
          (pderiv (Sum.inl y, α) (pderiv (Sum.inl x, α) (YMFlow.Lib.Gaussian.polyF P D))) ϑ) := by
      intro ϑ
      rw [YMFlow.Lib.Gaussian.sum_ghat Γ _ (fun a b h => by simp [h]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [YMFlow.Lib.Gaussian.ghat, if_true]
      rw [YMFlow.Lib.Gaussian.pderiv_comm]
      ring
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun x _ => ?_]; swap
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun α _ => ?_
      exact continuous_const.mul (continuous_id.mul (hcont _))
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_finsetSum fun y _ => ?_]; swap
    · refine Continuous.intervalIntegrable ?_ _ _
      refine continuous_finsetSum _ fun α _ => ?_
      exact continuous_const.mul (continuous_id.mul (hcont _))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [intervalIntegral.integral_finsetSum fun α _ => ?_]; swap
    · exact (continuous_const.mul (continuous_id.mul (hcont _))).intervalIntegrable _ _
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [intervalIntegral.integral_const_mul, eval_pderiv_brP Γ hΓ J hP]
    rfl

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow

theorem gE_polyFn {N : ℕ} {Lc Lf : ℕ+} (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ)
    (P : MFam (Link (Torus Lf)) (Link (Torus Lc)) N) (D : ℕ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) :
    gaussExpT (N := N) Γ (fun Z => M2.PolyBridge.polyFn P D (A0 + Z) B) = gE Γ A0 B (YMFlow.Lib.Gaussian.polyF P D) := by
  simp only [gE, polyFn_eq]

end YMFlow.Lib.Poly

namespace YMFlow.Lib.Poly

open MeasureTheory MvPolynomial
open YMFlow
variable {N : ℕ} {Lc Lf : ℕ+}

theorem gE_congr (Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ) (A0 : Field (Torus Lf) (Lie N))
    (B : Field (Torus Lc) (Lie N)) {p q : MvPolynomial (Sl Lc Lf N) ℝ}
    (h : ∀ Z : Field (Torus Lf) (Lie N), eval (cW (A0 + Z) B) p = eval (cW (A0 + Z) B) q) :
    gE Γ A0 B p = gE Γ A0 B q := by
  unfold gE gaussExpT
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => h _)

end YMFlow.Lib.Poly
