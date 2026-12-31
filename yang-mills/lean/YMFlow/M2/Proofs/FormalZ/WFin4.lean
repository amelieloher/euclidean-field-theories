module

public import YMFlow.M2.Proofs.FormalZ.WFin3
import YMFlow.Lib.Gaussian.Gaussian02
import YMFlow.Lib.Misc.Misc10
import YMFlow.Lib.OneStep.OneStep02
import YMFlow.Lib.Ward.Ward01

/-!
# x.formalz, helper (`PartWick`): the identity for a polynomial truncated to finitely many fine links

`trunc S F` keeps the kernels of `F` at the slots which are fine links of a finite set `S`. For it the value at `B` of
`S_J T_1` is the finite sum of the M1 terms `gaussTerm Γ (JB)` at the links of `S`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal Matrix
open Function MeasureTheory ProbabilityTheory MvPolynomial

namespace YMFlow.M2.Proofs.FormalZ

open YMFlow YMFlow.M2

variable {N : ℕ}

/-- A term at links of a finite family, as an integral against the Gaussian law of the whole family. -/
theorem term_gauss {Fi' : Type} [Fintype Fi'] [DecidableEq Fi'] (Γ : Kern) (φ : Fi' → Link ℤ)
    (μ : Field ℤ (Lie N)) (hG : (Matrix.of fun i j => Γ (φ i) (φ j)).PosSemidef) {D : ℕ} (e' : Fin D → Fi')
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin D => Lie N) ℝ)
    (hint : Integrable (fun x => F (fun i => μ (φ (e' i)) + ∑ a, x (i, a) • lieBasis N a))
      (multivariateGaussian 0 (covMatGen (scalarCov Γ) fun i => φ (e' i)))) :
    Integrable (fun x : EuclideanSpace ℝ (Fi' × LieIdx N) =>
        F (fun i => μ (φ (e' i)) + ∑ a, x (e' i, a) • lieBasis N a)) (multivariateGaussian 0 (covK Γ φ)) ∧
      ∫ x : EuclideanSpace ℝ (Fi' × LieIdx N), F (fun i => μ (φ (e' i)) + ∑ a, x (e' i, a) • lieBasis N a)
          ∂(multivariateGaussian 0 (covK Γ φ)) = gaussTerm Γ μ (fun i => φ (e' i)) F := by
  have hm := map_matCLM_multivariateGaussian (covK_psd (N := N) Γ φ hG) (selE (N := N) e')
  rw [selE_cov] at hm
  have hc := continuous_gaussIntegrand (fun i => μ (φ (e' i))) (lieBasis N) F
  have e : ∀ x : EuclideanSpace ℝ (Fi' × LieIdx N),
      F (fun i => μ (φ (e' i)) + ∑ a, (matCLM (selE (N := N) e') x) (i, a) • lieBasis N a) =
        F (fun i => μ (φ (e' i)) + ∑ a, x (e' i, a) • lieBasis N a) := by
    intro x
    simp only [matCLM_apply, selE_mulVec]
  refine ⟨?_, ?_⟩
  · rw [← hm] at hint
    have h := (integrable_map_measure hc.aestronglyMeasurable (matCLM _).continuous.aemeasurable).1 hint
    exact h.congr (Filter.Eventually.of_forall e)
  · change _ = ∫ x, _ ∂(multivariateGaussian 0 (covMatGen (scalarCov Γ) fun i => φ (e' i)))
    rw [← hm, integral_map (matCLM _).continuous.aemeasurable hc.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (e x).symm)

/-- **The finite identity** `T_1 F'[μ∘φ] = Σ_{D,e'} E[P^{(D)}(φ e')[μ + Z]]`. -/
theorem fin_expect {Fi' : Type} [Fintype Fi'] [DecidableEq Fi'] (Γ : Kern) (hΓ : ∀ e e', Γ e e' = Γ e' e)
    (φ : Fi' → Link ℤ) (μ : Field ℤ (Lie N)) (hG : (Matrix.of fun i j => Γ (φ i) (φ j)).PosSemidef) {d : ℕ}
    (P : Poly N d) (F' : MFam Fi' Empty N) (hd : F'.DegLE d)
    (hF : ∀ D (e' : Fin D → Fi') (α : Fin D → LieIdx N),
      F' D (fun i => (Sum.inl (e' i), α i)) = P.coef D (fun i => φ (e' i)) (fun i => lieBasis N (α i)))
    (hint : ∀ D, D ∈ Finset.range (d + 1) → ∀ es : Fin D → Link ℤ,
      Integrable (fun x => P.coef D es (fun i => μ (es i) + ∑ a, x (i, a) • lieBasis N a))
        (multivariateGaussian 0 (covMatGen (scalarCov Γ) es))) :
    M2.polyEvalT (MFam.heat (fun x y => Γ (φ x) (φ y)) 1 F') d (Sum.elim (fun y => μ (φ y)) Empty.elim) =
      ∑ D ∈ Finset.range (d + 1), ∑ e' : Fin D → Fi',
        gaussTerm Γ μ (fun i => φ (e' i)) (P.coef D fun i => φ (e' i)) := by
  rw [Lib.Gaussian.heat_gauss (fun x y => Γ (φ x) (φ y)) (fun x y => hΓ _ _) 1 F' d hd (covK (N := N) Γ φ)
    (covK_psd Γ φ hG) (selF Fi' N) (selF_cov Γ φ)]
  simp only [integrand_eq φ μ P F' hF]
  have ht := fun D (hD : D ∈ Finset.range (d + 1)) (e' : Fin D → Fi') =>
    term_gauss Γ φ μ hG e' (P.coef D fun i => φ (e' i)) (hint D hD _)
  rw [integral_finsetSum _ fun D hD => integrable_finsetSum _ fun e' _ => (ht D hD e').1]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [integral_finsetSum _ fun e' _ => (ht D hD e').1]
  exact Finset.sum_congr rfl fun e' _ => (ht D hD e').2

/-! ## The truncation -/

open Classical in
/-- The kernels at the slots of a finite set of fine links. -/
def trunc {Fi Co : Type} (S : Finset Fi) (F : MFam Fi Co N) : MFam Fi Co N := fun _ s =>
  if InR (Subtype.val : {x // x ∈ S} → Fi) s then F _ s else 0

theorem trunc_le {Fi Co : Type} (S : Finset Fi) (F : MFam Fi Co N) (d : ℕ) (s : Fin d → MSlot Fi Co N) :
    ‖trunc S F d s‖ₑ ≤ ‖F d s‖ₑ := by
  unfold trunc
  split_ifs <;> simp

theorem trunc_supp {Fi Co : Type} (S : Finset Fi) (F : MFam Fi Co N) (d : ℕ) :
    SuppK (Subtype.val : {x // x ∈ S} → Fi) (trunc S F d) := fun _ hs => if_neg hs

theorem trunc_degLE {Fi Co : Type} (S : Finset Fi) {F : MFam Fi Co N} {d : ℕ} (hF : F.DegLE d) :
    (trunc S F).DegLE d := by
  intro D hD
  funext s
  simp [trunc, hF D hD]

theorem toFine_MdegLE (b : ℕ) {f : ZPoly N} {D : ℕ} (hf : f.DegLE D) : (f.toFine b).DegLE D :=
  fun d hd => Lib.Ward.toFine_zero_of f d (hf d hd)

/-- Every link of `es` is in `S`. -/
def InS {b : ℕ} (S : Finset (FineZ b)) {D : ℕ} (es : Fin D → Link ℤ) : Prop := ∀ i, ∃ x ∈ S, es i = x.1

open Classical in
/-- **The identity for a truncated polynomial.** -/
theorem trunc_eval {ε : ℝ} (K : Construction N ε) (Kq : Kern) (S : Finset (FineZ K.b)) {d : ℕ} (P : Poly N d)
    (B : Field ℤ (Lie N)) (hJB : ∀ e, Summable fun c => |Kq.jmap K.params e c| * ‖B c‖)
    (hG : ∀ {ι : Type} [Fintype ι] (φ : ι → Link ℤ),
      (Matrix.of fun i j => Kq.gamma K.params (φ i) (φ j)).PosSemidef)
    (hint : ∀ D, D ∈ Finset.range (d + 1) → ∀ es : Fin D → Link ℤ,
      Integrable (fun x => P.coef D es (fun i => (Kq.jmap K.params).act B (es i) + ∑ a, x (i, a) • lieBasis N a))
        (multivariateGaussian 0 (covMatGen (scalarCov (Kq.gamma K.params)) es))) :
    ZPoly.eval (MFam.gaussAvg (gammaZ K Kq) (jZ K Kq) (trunc S (P.toZ.toFine K.b))) B =
      ∑ D ∈ Finset.range (d + 1), ∑' es : Fin D → Link ℤ,
        if InS S es then gaussTerm (Kq.gamma K.params) ((Kq.jmap K.params).act B) es (P.coef D es) else 0 := by
  let ι : {x // x ∈ S} → FineZ K.b := Subtype.val
  let φ : {x // x ∈ S} → Link ℤ := fun x => x.1.1
  have hι : Injective ι := Subtype.val_injective
  have hφ : Injective φ := Subtype.val_injective.comp Subtype.val_injective
  set F := trunc S (P.toZ.toFine K.b) with hFdef
  have hFd : F.DegLE d := trunc_degLE S (toFine_MdegLE K.b (Lib.OneStep.toZ_degLE P))
  obtain ⟨h1, h2⟩ := heat_restr ι hι (gammaZ K Kq) 1 F (trunc_supp S _)
  have hFr : (restr ι F).DegLE d := fun D hD => by
    funext s
    simp only [restr, hFd D hD]
    rfl
  rw [eval_subst φ (Kq.jmap K.params) B (fun x => hJB _) _ (restr ι (MFam.heat (gammaZ K Kq) 1 F)) (Dm := d)
    (fun D hD => ?_) (fun D s => ?_)]
  · rw [h2]
    have hc : ∀ D (e' : Fin D → {x // x ∈ S}) (α : Fin D → LieIdx N),
        restr ι F D (fun i => (Sum.inl (e' i), α i)) =
          P.coef D (fun i => φ (e' i)) (fun i => lieBasis N (α i)) := by
      intro D e' α
      have hin : InR (Co := Link ℤ) (N := N) ι (liftK ι fun i => (Sum.inl (e' i), α i)) := fun i => ⟨e' i, rfl⟩
      simp only [restr, hFdef, trunc]
      rw [if_pos hin]
      have hl : ∀ i, ((liftK (Co := Link ℤ) ι (fun i => ((Sum.inl (e' i) : _ ⊕ Empty), α i))) i).1.isLeft = true :=
        fun i => rfl
      simp only [ZPoly.toFine, fineSlots, dif_pos hl]
      rfl
    refine (fin_expect (Kq.gamma K.params) (Lib.Misc.gamma_symm K.params Kq) φ ((Kq.jmap K.params).act B) (hG φ) P
      (restr ι F) hFr hc hint).trans ?_
    refine Finset.sum_congr rfl fun D _ => ?_
    have hinj : Injective fun (e' : Fin D → {x // x ∈ S}) (i : Fin D) => φ (e' i) := fun e e' h =>
      funext fun i => hφ (congrFun h i)
    rw [← hinj.tsum_eq, tsum_fintype]
    · refine Finset.sum_congr rfl fun e' _ => (if_pos ?_).symm
      exact fun i => ⟨(e' i).1, (e' i).2, rfl⟩
    · intro es hes
      have h : InS S es := by
        by_contra hcon
        exact hes (if_neg hcon)
      choose x hx hx' using h
      exact ⟨fun i => ⟨x i, hx i⟩, funext fun i => (hx' i).symm⟩
  · rw [h2]
    exact Lib.Ward.heat_zero_of _ 1 _ (fun D => d < D) (fun D h => by omega) hFr D hD
  · exact substJ_restr ι hι (jZ K Kq) _ (h1 D) s

end YMFlow.M2.Proofs.FormalZ
