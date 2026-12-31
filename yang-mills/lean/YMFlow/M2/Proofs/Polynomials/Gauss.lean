module

public import YMFlow.M2.Proofs.Polynomials.RBound
public import YMFlow.M2.Statements.OneStep
public import YMFlow.M2.Statements.Heat
public import YMFlow.Lib.Graphs.Graphs04

/-!
# Polynomials, helper: the Gaussian domain clauses

For the polynomial `f` of the lemma (by x.normequiv `PartLocal`, the value of kernels `P` of degree at most `d`)
and the vertices `Y_j` (by x.vertices `PartTorus`, the value of the torus seeds at fields which vanish on `𝒯`),
the products of (e.formalaverage) are integrable (x.polybridge `Integ`): the coordinates of the Gaussian field
on the links of `𝒯` vanish almost surely (`Γ^Λ` vanishes there), and so does `J^ΛB`, so the vertices are the
polynomials almost surely. `𝓡` is continuous and bounded (`RBound`), so the covariance with it is in its
domain (`GaussCovDomain`); `Γ^Λ` is positive semidefinite by x.gaussequation `PartPSD`.
-/

@[expose] public section

noncomputable section

namespace YMFlow.M2.Proofs.Polynomials

open YMFlow MeasureTheory ProbabilityTheory

variable {N : ℕ}

/-! ## The Gaussian field on the tree -/

/-- A coordinate with variance zero vanishes almost surely. -/
theorem ae_coord_zero {L : ℕ+} {Γ : Link (Torus L) → Link (Torus L) → ℝ} (hS : CovPSDT N Γ)
    (i : Link (Torus L) × LieIdx N) (hi : Γ i.1 i.1 = 0) :
    ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ), x i = 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) hS (i := i)
  have hii : covMatT (N := N) Γ i i = 0 := by simp [covMatT, hi]
  rw [hii] at hmp
  simp only [PiLp.zero_apply, Real.toNNReal_zero, gaussianReal_zero_var] at hmp
  rw [ae_iff]
  have hs : MeasurableSet {y : ℝ | y ≠ 0} := (measurableSet_singleton 0).compl
  have := hmp.measure_preimage hs.nullMeasurableSet
  simp only [Set.preimage_setOf_eq] at this
  rw [this, Measure.dirac_apply' _ hs]
  simp

/-- The Gaussian field vanishes almost surely on the links where `Γ` has a zero diagonal. -/
theorem ae_tree_zero {b : ℕ} {L : ℕ+} {Γ : Link (Torus L) → Link (Torus L) → ℝ} (hS : CovPSDT N Γ)
    (hΓ : ∀ e, inTreeT b e → Γ e e = 0) :
    ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ), ∀ e, inTreeT b e → fieldOfCoord x e = 0 := by
  have h : ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ),
      ∀ i : {i : Link (Torus L) × LieIdx N // inTreeT b i.1}, x i.1 = 0 :=
    ae_all_iff.2 fun i => ae_coord_zero hS i.1 (hΓ _ i.2)
  filter_upwards [h] with x hx e he
  unfold fieldOfCoord
  exact Finset.sum_eq_zero fun a _ => by rw [hx ⟨(e, a), he⟩, zero_smul]

theorem gammaT_tree (p : BlockParams) (Lc Lf : ℕ+) (Kk : Kern) (e e' : Link (Torus Lf)) (he : inTreeT p.b e) :
    gammaT p Lc Lf Kk e e' = 0 := by
  unfold gammaT
  rw [dif_neg (fun h => h.1 he)]

/-! ## Kernels on the free links as kernels on all links -/

section Ext

variable {b : ℕ} {Lf : ℕ+} {Co : Type} [Fintype Co]

/-- The slot map `(FreeT ⊕ Co) × 𝔤-index → (Link ⊕ Co) × 𝔤-index`. -/
def slotMap (b : ℕ) (Lf : ℕ+) (Co : Type) (N : ℕ) :
    MSlot (FreeT b Lf) Co N → MSlot (Link (Torus Lf)) Co N :=
  fun x => (Sum.map Subtype.val id x.1, x.2)

omit [Fintype Co] in
theorem slotMap_injective : Function.Injective (slotMap b Lf Co N) := by
  intro x y h
  simp only [slotMap, Prod.mk.injEq] at h
  exact Prod.ext (Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ h.1) h.2

/-- A kernel on the free fine links, extended by zero to all fine links. -/
def extK {d : ℕ} (F : MKern (FreeT b Lf) Co N d) : MKern (Link (Torus Lf)) Co N d :=
  Function.extend (fun s : Fin d → MSlot (FreeT b Lf) Co N => slotMap b Lf Co N ∘ s) F 0

theorem kernEvalT_extK {d : ℕ} (F : MKern (FreeT b Lf) Co N d) (A : Field (Torus Lf) (Lie N))
    (B : Co → Lie N) :
    kernEvalT (extK F) (Sum.elim A B) = kernEvalT F (Sum.elim (fun x : FreeT b Lf => A x.1) B) := by
  classical
  have hinj : Function.Injective (fun s : Fin d → MSlot (FreeT b Lf) Co N => slotMap b Lf Co N ∘ s) :=
    slotMap_injective.comp_left
  unfold kernEvalT
  symm
  refine Fintype.sum_of_injective _ hinj _ _ (fun s hs => ?_) (fun s => ?_)
  · rw [extK, Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hs ⟨a, ha⟩)]
    simp
  · rw [extK, hinj.extend_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    show _ = inner ℝ (lieBasis N (s i).2) (Sum.elim A B (Sum.map Subtype.val id (s i).1))
    rcases (s i) with ⟨x | x, a⟩ <;> rfl

theorem polyEvalT_extK (P : (d : ℕ) → MKern (FreeT b Lf) Co N d) (D : ℕ) (A : Field (Torus Lf) (Lie N))
    (B : Co → Lie N) :
    polyEvalT (fun d => extK (P d)) D (Sum.elim A B) =
      polyEvalT P D (Sum.elim (fun x : FreeT b Lf => A x.1) B) :=
  Finset.sum_congr rfl fun d _ => kernEvalT_extK (P d) A B

end Ext

/-! ## Transfer of `FormalIntegrable` -/

theorem formalIntegrable_congr {Lc Lf : ℕ+} {Γ : Link (Torus Lf) → Link (Torus Lf) → ℝ}
    {J : Link (Torus Lf) → Link (Torus Lc) → ℝ}
    {Y Y' : ℕ → Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ}
    {f f' : Field (Torus Lf) (Lie N) → Field (Torus Lc) (Lie N) → ℝ} {n : ℕ} {B : Field (Torus Lc) (Lie N)}
    (h : FormalIntegrable Γ J Y f n B)
    (hae : ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) Γ),
      f' (applyJT J B + fieldOfCoord x) B = f (applyJT J B + fieldOfCoord x) B ∧
        ∀ j, 1 ≤ j → Y' j (applyJT J B + fieldOfCoord x) B = Y j (applyJT J B + fieldOfCoord x) B) :
    FormalIntegrable Γ J Y' f' n B := by
  intro v hv js hjs hsum
  obtain ⟨h1, h2⟩ := h v hv js hjs hsum
  refine ⟨h1.congr ?_, h2.congr ?_⟩
  · filter_upwards [hae] with x hx
    rw [hx.1]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (hx.2 _ (hjs i)).symm
  · filter_upwards [hae] with x hx
    exact Finset.prod_congr rfl fun i _ => (hx.2 _ (hjs i)).symm

/-! ## The domain clauses for the data -/

variable {ε : ℝ} {K : Construction N ε} {c : ℝ} {Cj : ℕ → ℝ} {q : ℕ} {u CW : ℝ} {CR : ℝ → ℝ → ℝ}

/-- `Γ^Λ` is positive semidefinite (x.gaussequation `PartPSD`). -/
theorem covPSDT_data (hGE : M2.GaussEquation.Stmt N ε K)
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1)) :
    CovPSDT N (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)) :=
  (hGE.1 c Cj (W F m hm1.prev 0) CW (hW.2.2.1 F m hm1.prev) F m hm1).2

/-- Almost surely, `JB + Z` vanishes on `𝒯`. -/
theorem ae_arg_tree {W0 : LocalAction N c Cj} (F : Flow K) (m : ℕ)
    (hS : CovPSDT N (torusGamma K W0 (F.side (m + 1)) (F.side m))) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N) (torusGamma K W0 (F.side (m + 1)) (F.side m))),
      ∀ e, inTreeT K.b e →
        (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) W0.kernel) B + fieldOfCoord x) e = 0 := by
  have h := ae_tree_zero (b := K.b) hS fun e he =>
    gammaT_tree K.params (F.side (m + 1)) (F.side m) W0.kernel e e he
  filter_upwards [h] with x hx e he
  rw [Pi.add_apply, hx e he, YMFlow.Lib.Graphs.applyJT_tree K.params _ _ _ B (e := e) he, add_zero]

/-- **`FormalIntegrable` for a local polynomial and the vertices of the data.** -/
theorem formalIntegrable_data (hGE : M2.GaussEquation.Stmt N ε K) (hPB : M2.PolyBridge.Stmt N)
    (hNE : M2.NormEquiv.Stmt N) (hV : M2.Vertices.Stmt N ε K) (H : HaarChart N)
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (ν : ℝ) (d : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (hdeg : f.totalDegree ≤ d)
    (hloc : IsLocalAt (F.side_succ hm1) f 𝒴 ν) (n : ℕ) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    FormalIntegrable (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel)
      (fun j => torusYj K (W F m hm1.prev) H j) (localEval f) n B := by
  obtain ⟨P, -, -, hP⟩ := (hNE.2.2.2 K.b (F.side (m + 1)) (F.side m) (F.side_succ hm1) 𝒴 ν d).1 f hdeg hloc
  set Ys : ℕ → MFam (Link (Torus (F.side m))) (Link (Torus (F.side (m + 1)))) N := fun i d' =>
    extK (seedT K H q (actionForms (W F m hm1.prev)) (F.side (m + 1)) (F.side m) i d')
  have hI := hPB.2.2.2.2.2.2.2.1 (F.side (m + 1)) (F.side m)
    (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) Ys P d n B
  refine formalIntegrable_congr hI ?_
  filter_upwards [ae_arg_tree F m (covPSDT_data hGE hW F m hm1) B] with x hx
  refine ⟨(hP _ _).symm, fun j hj => ?_⟩
  rw [hV.2.2.2.1 c Cj q (W F m hm1.prev) H (F.side (m + 1)) (F.side m) (F.side_succ hm1) j hj _ B hx]
  exact (polyEvalT_extK _ _ _ B).symm

/-- The local polynomial at `JB + Z` is integrable (x.polybridge `Integ` at the order `0`). -/
theorem integrable_localEval (hPB : M2.PolyBridge.Stmt N) (hNE : M2.NormEquiv.Stmt N) (F : Flow K) (m : ℕ)
    (hm1 : F.Def (m + 1)) (Γ : Link (Torus (F.side m)) → Link (Torus (F.side m)) → ℝ)
    (J : Link (Torus (F.side m)) → Link (Torus (F.side (m + 1))) → ℝ)
    (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (ν : ℝ) (d : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (hdeg : f.totalDegree ≤ d)
    (hloc : IsLocalAt (F.side_succ hm1) f 𝒴 ν) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    Integrable (fun x => localEval f (applyJT J B + fieldOfCoord x) B)
      (multivariateGaussian 0 (covMatT (N := N) Γ)) := by
  obtain ⟨P, -, -, hP⟩ := (hNE.2.2.2 K.b (F.side (m + 1)) (F.side m) (F.side_succ hm1) 𝒴 ν d).1 f hdeg hloc
  have hI := hPB.2.2.2.2.2.2.2.1 (F.side (m + 1)) (F.side m) Γ J (fun _ _ _ => 0) P d 0 B 0 le_rfl
    Fin.elim0 (fun i => i.elim0) (by simp)
  refine hI.1.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact hP _ _

/-- **The covariance with `𝓡` is in its domain** at every coarse field. -/
theorem gaussCovDomain_data (hGE : M2.GaussEquation.Stmt N ε K) (hPB : M2.PolyBridge.Stmt N)
    (hNE : M2.NormEquiv.Stmt N) (hR : M2.Remainder.Stmt N ε K)
    {W : (F : Flow K) → (m : ℕ) → F.Def m → Fin (q + 1) → LocalAction N c Cj}
    (hW : M2.OneStepDataWith K q W u CW CR) (F : Flow K) (m : ℕ) (hm1 : F.Def (m + 1))
    (𝒴 : Finset (Pt (Torus (F.side (m + 1))))) (ν : ℝ) (d : ℕ)
    (f : MvPolynomial (LocalVar K.b (F.side (m + 1)) (F.side m) N) ℝ) (hdeg : f.totalDegree ≤ d)
    (hloc : IsLocalAt (F.side_succ hm1) f 𝒴 ν) (B : Field (Torus (F.side (m + 1))) (Lie N)) :
    M2.GaussCovDomain (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
      (fun Z => localEval f (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + Z) B)
      (fun Z => remainderR F m hm1.prev (W F m hm1.prev)
        (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + Z)) := by
  have hS := covPSDT_data hGE hW F m hm1
  have hf := integrable_localEval hPB hNE F m hm1 (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))
    (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) 𝒴 ν d f hdeg hloc B
  obtain ⟨M, hM⟩ := exists_abs_remainderR_le F m hm1.prev (W F m hm1.prev)
  have hRc := continuous_remainderR hR F m hm1.prev (W F m hm1.prev)
  have hRm : AEStronglyMeasurable (fun x => remainderR F m hm1.prev (W F m hm1.prev)
      (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + fieldOfCoord x))
      (multivariateGaussian 0 (covMatT (N := N) (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m)))) :=
    (hRc.comp (continuous_const.add YMFlow.Lib.Gaussian.continuous_fieldOfCoord)).aestronglyMeasurable
  have hRb : ∀ᵐ x ∂multivariateGaussian 0 (covMatT (N := N)
      (torusGamma K (W F m hm1.prev 0) (F.side (m + 1)) (F.side m))),
      ‖remainderR F m hm1.prev (W F m hm1.prev)
        (applyJT (jmapT K.params (F.side (m + 1)) (F.side m) (W F m hm1.prev 0).kernel) B + fieldOfCoord x)‖
        ≤ M :=
    Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hM _
  exact ⟨hS, hf, Integrable.of_bound hRm M hRb, hf.mul_bdd hRm hRb⟩

end YMFlow.M2.Proofs.Polynomials
