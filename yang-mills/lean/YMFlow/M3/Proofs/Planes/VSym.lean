module

public import YMFlow.M3.Proofs.Planes.Ray
public import YMFlow.M3.Proofs.Planes.Polar
public import YMFlow.Paper.Defs.AppBLat
public import YMFlow.Paper.Defs.Perturbative
public import YMFlow.Lib.Misc.XT2

/-!
# l.planes, helper: the vertices at `t = 0` are invariant under the permutations of the axes

`π` acts on points by `x ↦ x ∘ π⁻¹` (`pP`, AppBLat `ptSites.perm`) and on links by `(x,i) ↦ (x ∘ π⁻¹, πi)` (`lL`,
`linkSites.perm`). At `t = 0`, `Υ = 1` and `U^{(0)} = 1`. For a local action `F(A) = W(exp(A)) - W(1)` is invariant
(`LocalAction.symm` with the symmetry `⟨π, no flips, 0⟩`), and by the rays (`iteratedDeriv_diff_smul`) and the
polarization (`polar`, `iteratedFDeriv_comp_perm'`) so are the derivatives `transDerivW W X 0` of the orders `1..4`.
The derivatives of `-log 𝔥` and of `𝒟(A)` are derivatives of invariant functions (`dirDeriv_comp_lL`).
-/

@[expose] public section

noncomputable section

namespace YMFlow.M3.Proofs.Planes

open YMFlow

variable {N : ℕ} {c : ℝ} {Cj : ℕ → ℝ}

/-! ## The permutations of the axes -/

/-- `(x,i) ↦ (x ∘ π⁻¹, πi)` on the links. -/
def lL (π : Equiv.Perm Dir) : Link ℤ ≃ Link ℤ := (Lib.Torus.permPt π).prodCongr π

theorem lL_apply (π : Equiv.Perm Dir) (e : Link ℤ) : lL π e = (Lib.Torus.permPt π e.1, π e.2) := rfl

theorem tgt_lL (π : Equiv.Perm Dir) (e : Link ℤ) : (lL π e).tgt = Lib.Torus.permPt π e.tgt := by
  show Lib.Torus.permPt π e.1 + unit (π e.2) = Lib.Torus.permPt π (e.1 + unit e.2)
  rw [Lib.Torus.permPt_add, Lib.Torus.permPt_unit]

/-- The symmetry `x ↦ x ∘ π⁻¹` of `ℤ⁴`. -/
def symP (π : Equiv.Perm Dir) : Sym ℤ := ⟨π, fun _ => false, 0⟩

theorem symP_apply (π : Equiv.Perm Dir) (x : Pt ℤ) : (symP π).apply x = Lib.Torus.permPt π x := by
  funext k
  simp [Sym.apply, Sym.sgn, symP, Lib.Torus.permPt]

theorem symP_pull {G : Type} [Group G] (π : Equiv.Perm Dir) (U : Link ℤ → G) :
    (symP π).pull U = U ∘ lL π := by
  funext e
  have h : (symP π).applyLink e = (lL π e, true) := by
    simp only [Sym.applyLink]
    show (((symP π).apply e.1, π e.2), true) = _
    rw [symP_apply]; rfl
  simp only [Sym.pull, h, if_true, Function.comp_apply]

/-! ## `t = 0` -/

theorem finDiff_expMul {S : Finset (Link ℤ)} {A : Field ℤ (Lie N)} (hA : ∀ e ∉ S, A e = 0) :
    FinDiff (1 : Field ℤ (SU N)) (expMul A 1) := by
  refine S.finite_toSet.subset fun f hf => ?_
  by_contra h
  exact hf (by simp [expMul, hA f h, Lib.SUChart.expSU_zero'])

/-- **`W(exp(A∘σ)) - W(1) = W(exp(A)) - W(1)`** for a local action and `A` of finite support. -/
theorem diff_perm (W : LocalAction N c Cj) (π : Equiv.Perm Dir) {S : Finset (Link ℤ)} {A : Field ℤ (Lie N)}
    (hA : ∀ e ∉ S, A e = 0) :
    W.toLocalTerms.diff 1 (expMul (A ∘ lL π) 1) = W.toLocalTerms.diff 1 (expMul A 1) := by
  rw [← W.symm (symP π) _ _ (finDiff_expMul hA), symP_pull, symP_pull]
  rfl

/-! ## Derivatives of invariant functions -/

theorem atLink_lL (π : Equiv.Perm Dir) (e : Link ℤ) (Y : Lie N) :
    atLink (lL π e) Y ∘ lL π = atLink e Y := by
  funext f
  simp only [Function.comp_apply, atLink, Pi.single_apply, (lL π).injective.eq_iff]

theorem dirDeriv_comp_lL (π : Equiv.Perm Dir) (F : Field ℤ (Lie N) → ℝ) {l : ℕ} (es : Fin l → Link ℤ)
    (Ys : Fin l → Lie N) :
    dirDeriv (fun A => F (A ∘ lL π)) 0 (fun m => lL π (es m)) Ys = dirDeriv F 0 es Ys := by
  unfold dirDeriv
  refine congrArg (fun g => iteratedFDeriv ℝ l g 0 (fun i => Pi.single i 1)) (funext fun t => ?_)
  show F _ = F _
  congr 1
  funext f
  simp only [zero_add, Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← atLink_lL π (es i) (Ys i)]
  rfl

/-! ## The derivatives of a local action along the links of the cell -/

theorem BY_smul (r : ℝ) (A : Field ℤ (Lie N)) (Y : Finset (Link ℤ)) : Lib.Series.BY_Image (r • A) Y = r • Lib.Series.BY_Image A Y := rfl

theorem BY_sum {ι : Type} (s : Finset ι) (A : ι → Field ℤ (Lie N)) (Y : Finset (Link ℤ)) :
    Lib.Series.BY_Image (∑ i ∈ s, A i) Y = ∑ i ∈ s, Lib.Series.BY_Image (A i) Y := by
  funext e
  simp [Lib.Series.BY_Image, Finset.sum_apply]

theorem fT_expMul (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) (A : Field ℤ (Lie N)) :
    Lib.Series.fT W p (expMul A 1) = chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) 1 (Lib.Series.BY_Image A (shiftLinks p.1 p.2)) := by
  unfold chart Lib.Series.fT
  refine Lib.Torus.dependsOn_shift (W.dep p.2) p.1 _ _ fun e he => ?_
  simp only [expMul, extendZero, Finset.mem_coe.1 he, dite_true, Lib.Series.BY_Image]

/-- **The derivative of one term at `0`.** -/
theorem dirDeriv_term (W : LocalTerms N c Cj) (p : Pt ℤ × Finset (Link ℤ)) {l : ℕ} (es : Fin l → Link ℤ)
    (Ys : Fin l → Lie N) :
    dirDeriv (fun A => W.a p.2 (translate p.1 (expMul A 1))) 0 es Ys =
      iteratedFDeriv ℝ l (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) 1) 0
        (fun i => Lib.Series.BY_Image (atLink (es i) (Ys i)) (shiftLinks p.1 p.2)) := by
  set r := fun i => Lib.Series.BY_Image (atLink (es i) (Ys i)) (shiftLinks p.1 p.2)
  have hs : (fun t : Fin l → ℝ => W.a p.2 (translate p.1 (expMul (0 + ∑ i, t i • atLink (es i) (Ys i)) 1))) =
      fun t => chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) 1 (0 + Lib.Misc.sliceL r t) := by
    funext t
    rw [zero_add, zero_add, Lib.Misc.sliceL_apply,
      show (∑ i, t i • r i) = Lib.Series.BY_Image (∑ i, t i • atLink (es i) (Ys i)) (shiftLinks p.1 p.2) by
        simp only [r, BY_sum, BY_smul]]
    exact fT_expMul W p _
  unfold dirDeriv
  rw [hs]
  have h := Lib.Taylor.contDiffAt_chart_fT W p 1 (n := l)
  rw [show (0 : shiftLinks p.1 p.2 → Lie N) = 0 + Lib.Misc.sliceL r 0 by simp] at h
  rw [iteratedFDeriv_comp_affine' (Lib.Misc.sliceL r) h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Lib.Misc.sliceL_single, map_zero, add_zero]

/-- The field `w_δ = Σ_{i∈δ} Yᵢ 1_{eᵢ}`. -/
def wD {l : ℕ} (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) (δ : Fin l → Bool) : Field ℤ (Lie N) :=
  ∑ i, if δ i then atLink (es i) (Ys i) else 0

theorem wD_supp {l : ℕ} (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) (δ : Fin l → Bool) :
    ∀ e ∉ Finset.univ.image es, wD es Ys δ e = 0 := by
  intro e he
  simp only [wD, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : e ≠ es i := fun h => he (Finset.mem_image.2 ⟨i, Finset.mem_univ _, h.symm⟩)
  split_ifs <;> simp [atLink, Pi.single_eq_of_ne this]

theorem wD_lL (π : Equiv.Perm Dir) {l : ℕ} (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) (δ : Fin l → Bool) :
    wD (fun m => lL π (es m)) Ys δ ∘ lL π = wD es Ys δ := by
  funext f
  simp only [wD, Function.comp_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact congrFun (atLink_lL π (es i) (Ys i)) f
  · rfl

/-- `Q(w) = d^l/ds^l (W(exp(sw)) - W(1))|₀`. -/
def Qd (W : LocalTerms N c Cj) (l : ℕ) (w : Field ℤ (Lie N)) : ℝ :=
  iteratedDeriv l (fun s : ℝ => W.diff 1 (expMul (s • w) 1)) 0

/-- **Polarization of the derivatives of a local action at the flat field.** -/
theorem transDerivW_polar (W : LocalTerms N c Cj) (X : Lie N) {l : ℕ} [NeZero l] (hl : l ≤ 4)
    (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) :
    (l.factorial : ℝ) * transDerivW W X 0 es Ys =
      ∑ δ : Fin l → Bool, (∏ i, if δ i then (1 : ℝ) else -1) * Qd W l (wD es Ys δ) := by
  have hl1 : 1 ≤ l := Nat.one_le_iff_ne_zero.2 (NeZero.ne l)
  have hQ := fun δ => iteratedDeriv_diff_smul W 1 (wD_supp es Ys δ) hl1 hl
  have e1 : ∀ δ : Fin l → Bool, (∏ i, if δ i then (1 : ℝ) else -1) * Qd W l (wD es Ys δ) =
      ∑' p, (∏ i, if δ i then (1 : ℝ) else -1) * iteratedFDeriv ℝ l (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) 1) 0
        (fun _ => Lib.Series.BY_Image (wD es Ys δ) (shiftLinks p.1 p.2)) := by
    intro δ
    rw [Qd, (hQ δ).1, tsum_mul_left]
  rw [Finset.sum_congr rfl fun δ _ => e1 δ, ← Summable.tsum_finsetSum fun δ _ => (hQ δ).2.mul_left _]
  unfold transDerivW
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  simp only [Lib.Misc.transField_zero]
  rw [dirDeriv_term]
  set M := iteratedFDeriv ℝ l (chart (Lib.Series.fT W p) (shiftLinks p.1 p.2) 1) 0
  have hsym : ∀ τ : Equiv.Perm (Fin l), M ((fun i => Lib.Series.BY_Image (atLink (es i) (Ys i)) (shiftLinks p.1 p.2)) ∘ τ) =
      M (fun i => Lib.Series.BY_Image (atLink (es i) (Ys i)) (shiftLinks p.1 p.2)) :=
    fun τ => iteratedFDeriv_comp_perm' (Lib.Taylor.contDiffAt_chart_fT W p 1) τ _
  have hp := polar M (fun i => Lib.Series.BY_Image (atLink (es i) (Ys i)) (shiftLinks p.1 p.2))
  simp only [hsym, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hp
  rw [← hp]
  refine Finset.sum_congr rfl fun δ _ => ?_
  congr 2
  funext _
  simp only [wD, BY_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · funext f; rfl

/-- **The derivatives of a local action at the flat field are invariant under the permutations.** -/
theorem transDerivW_perm (W : LocalAction N c Cj) (X : Lie N) (π : Equiv.Perm Dir) {l : ℕ} [NeZero l]
    (hl : l ≤ 4) (es : Fin l → Link ℤ) (Ys : Fin l → Lie N) :
    transDerivW W.toLocalTerms X 0 (fun m => lL π (es m)) Ys = transDerivW W.toLocalTerms X 0 es Ys := by
  have hf : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero l)
  refine mul_left_cancel₀ hf ?_
  rw [transDerivW_polar _ X hl, transDerivW_polar _ X hl]
  refine Finset.sum_congr rfl fun δ _ => ?_
  congr 1
  refine congrArg (fun g => iteratedDeriv l g 0) (funext fun s => ?_)
  have hs : s • wD es Ys δ = (s • wD (fun m => lL π (es m)) Ys δ) ∘ lL π := by
    rw [← wD_lL π es Ys δ]; rfl
  show W.toLocalTerms.diff 1 (expMul (s • wD (fun m => lL π (es m)) Ys δ) 1) =
    W.toLocalTerms.diff 1 (expMul (s • wD es Ys δ) 1)
  rw [hs]
  refine (diff_perm W π (S := Finset.univ.image fun m => lL π (es m)) fun e he => ?_).symm
  simp [wD_supp _ Ys δ e he]

/-! ## The vertices at order `0` -/

/-- The permutation of a field label. -/
def lF (π : Equiv.Perm Dir) : FLab N ≃ FLab N := (lL π).prodCongr (Equiv.refl _)

theorem lF_apply (π : Equiv.Perm Dir) (i : FLab N) : lF π i = (lL π i.1, i.2) := rfl

/-- **`Φ^{(l)}` at `t = 0` is invariant under the permutations.** -/
theorem phiVert_perm (W : LocalAction N c Cj) (X : Lie N) (π : Equiv.Perm Dir) {l : ℕ} [NeZero l] (hl : l ≤ 4)
    (is : Fin l → FLab N) :
    phiVert W.toLocalTerms X (fun m => lF π (is m)) 0 = phiVert W.toLocalTerms X is 0 := by
  simp only [phiVert, Fin.isValue, Fin.val_zero, Lib.Taylor.taylorCoeff_zero_eq, lF_apply]
  exact transDerivW_perm W X π hl _ _

theorem negLogHaar_perm (H : HaarChart N) (X : Lie N) (π : Equiv.Perm Dir) (A : Field ℤ (Lie N)) :
    negLogHaar H X 0 (A ∘ lL π) = negLogHaar H X 0 A := by
  simp only [negLogHaar, Lib.Misc.Upsilon_zero, Function.comp_apply]
  exact (lL π).tsum_eq fun e => logUpsilonNeg H (matAct 1 (A e))

/-- **`𝒲''` at `t = 0` is invariant under the permutations.** -/
theorem calWVert_perm (W1 : LocalAction N c Cj) (H : HaarChart N) (X : Lie N) (π : Equiv.Perm Dir)
    (is : Fin 2 → FLab N) :
    calWVert W1.toLocalTerms H X (fun m => lF π (is m)) 0 = calWVert W1.toLocalTerms H X is 0 := by
  simp only [calWVert, Fin.isValue, Fin.val_zero, Lib.Taylor.taylorCoeff_zero_eq, lF_apply]
  have h : dirDeriv (negLogHaar H X 0) 0 (fun m => lL π (is m).1) (fun m => lieBasis N (is m).2) =
      dirDeriv (negLogHaar H X 0) 0 (fun m => (is m).1) (fun m => lieBasis N (is m).2) := by
    simpa only [negLogHaar_perm] using dirDeriv_comp_lL π (negLogHaar H X 0) (fun m => (is m).1)
      (fun m => lieBasis N (is m).2)
  rw [transDerivW_perm W1 X π (by norm_num), h]

theorem transDA_zero (X : Lie N) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    transDA X 0 A φ e = gaugeDerivD 1 A φ e := by
  simp only [transDA, Lib.Misc.Upsilon_zero, Lib.SUChart.matAct_one, Lib.Laplace.magField_zero]

theorem tgt_pP (π : Equiv.Perm Dir) (x : Pt ℤ) (i : Dir) : Link.tgt (Lib.Torus.permPt π x, π i) = Lib.Torus.permPt π (Link.tgt (x, i)) :=
  tgt_lL π (x, i)

theorem gaugeDerivD_perm (π : Equiv.Perm Dir) (A : Field ℤ (Lie N)) (φ : Pt ℤ → Lie N) (e : Link ℤ) :
    gaugeDerivD 1 (A ∘ lL π) (φ ∘ Lib.Torus.permPt π) e = gaugeDerivD 1 A φ (lL π e) := by
  simp only [gaugeDerivD, gaugeAct, expMul, Function.comp_apply, lL_apply, Pi.one_apply, tgt_pP]

/-- **`𝒟_{is}` at `t = 0` is invariant under the permutations.** -/
theorem Dker_perm (X : Lie N) (π : Equiv.Perm Dir) {l : ℕ} (is : Fin l → FLab N) (e : Link ℤ) (x : Pt ℤ)
    (α β : LieIdx N) :
    Dker X (fun m => lF π (is m)) 0 (lL π e) (Lib.Torus.permPt π x) α β = Dker X is 0 e x α β := by
  have hs : (Pi.single x (lieBasis N β) : Pt ℤ → Lie N) = Pi.single (Lib.Torus.permPt π x) (lieBasis N β) ∘ Lib.Torus.permPt π := by
    funext y
    simp only [Function.comp_apply, Pi.single_apply, (Lib.Torus.permPt π).injective.eq_iff]
  have hG : (fun A => inner ℝ (lieBasis N α) (transDA X 0 A (Pi.single (Lib.Torus.permPt π x) (lieBasis N β)) (lL π e))) =
      fun A => inner ℝ (lieBasis N α) (transDA X 0 (A ∘ lL π) (Pi.single x (lieBasis N β)) e) := by
    funext A
    rw [transDA_zero, transDA_zero, hs, gaugeDerivD_perm]
  have h := dirDeriv_comp_lL π
    (fun A => inner ℝ (lieBasis N α) (transDA X 0 A (Pi.single x (lieBasis N β)) e))
    (fun m => (is m).1) (fun m => lieBasis N (is m).2)
  rw [← hG] at h
  unfold Dker
  rw [Fin.val_zero, Lib.Taylor.taylorCoeff_zero_eq, Lib.Taylor.taylorCoeff_zero_eq]
  exact h

end YMFlow.M3.Proofs.Planes
