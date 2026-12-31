module

public import YMFlow.M1.Defs.Derivs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# x.taylorrules: the calculus of slices

`sliceX F B X t = F (B + Σ_i t_i X_i)`; `dirDeriv` is the derivative of a slice at `0` along the unit vectors.
The derivative of a slice at a shifted point along a sub-family is that of the big slice (`iteratedFDeriv_sliceX_sub`),
the first direction can be split off as a derivative in one variable (`hasDerivAt_cons`), and the first two
directions can be exchanged (`iteratedFDeriv_swap01`).
-/

public section

noncomputable section

namespace YMFlow.M2.Proofs.TaylorRules

open YMFlow

variable {N : ℕ}

/-- The slice of `F` at `B` along the fields `X i`. -/
@[expose] def sliceX (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ} (X : Fin k → Field ℤ (Lie N))
    (t : Fin k → ℝ) : ℝ :=
  F (B + ∑ i, t i • X i)

/-- The unit vectors. -/
abbrev ev (k : ℕ) : Fin k → Fin k → ℝ := fun i => Pi.single i 1

theorem dirDeriv_eq_sliceX (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ}
    (fs : Fin k → Link ℤ) (Ys : Fin k → Lie N) :
    dirDeriv F B fs Ys = iteratedFDeriv ℝ k (sliceX F B fun i => atLink (fs i) (Ys i)) 0 (ev k) :=
  rfl

/-- The linear map `u ↦ Σ_l u_l e_{ι l}`. -/
@[expose] def embL {m K : ℕ} (ι : Fin m → Fin K) : (Fin m → ℝ) →L[ℝ] (Fin K → ℝ) :=
  ∑ l : Fin m, (ContinuousLinearMap.proj l).smulRight (Pi.single (ι l) (1 : ℝ))

theorem embL_apply {m K : ℕ} (ι : Fin m → Fin K) (u : Fin m → ℝ) :
    embL ι u = ∑ l, u l • (Pi.single (ι l) (1 : ℝ) : Fin K → ℝ) := by
  simp [embL]

theorem embL_single {m K : ℕ} (ι : Fin m → Fin K) (l : Fin m) :
    embL ι (Pi.single l 1) = Pi.single (ι l) 1 := by
  rw [embL_apply, Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

theorem sum_embL {m K : ℕ} (ι : Fin m → Fin K) (u : Fin m → ℝ) (X : Fin K → Field ℤ (Lie N)) :
    ∑ i, embL ι u i • X i = ∑ l, u l • X (ι l) := by
  simp only [embL_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp [ite_smul]

theorem sliceX_sub (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ) :
    sliceX F (B + ∑ i, p i • X i) (X ∘ ι) = fun u => sliceX F B X (p + embL ι u) := by
  funext u
  simp only [sliceX, Function.comp_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib, sum_embL,
    add_assoc]

/-- The iterated derivative of `u ↦ φ (p + L u)`, `φ` of class `C^j` at `p + L x`. -/
theorem iteratedFDeriv_comp_affine {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : E → ℝ} {p : E} {j : ℕ} (L : E' →L[ℝ] E)
    {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) :
    iteratedFDeriv ℝ j (fun u => φ (p + L u)) x =
      (iteratedFDeriv ℝ j φ (p + L x)).compContinuousLinearMap (fun _ => L) := by
  obtain ⟨U, hUo, hpU, hU⟩ : ∃ U, IsOpen U ∧ p + L x ∈ U ∧ ContDiffOn ℝ j φ U := by
    obtain ⟨U, hU, hUc⟩ := hφ.contDiffOn (m := j) le_rfl (by simp)
    obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hpV, hUc.mono hVU⟩
  set V : Set E := (fun z => p + z) ⁻¹' U
  have hVo : IsOpen V := hUo.preimage (continuous_const.add continuous_id)
  have hψ : ContDiffOn ℝ j (fun z => φ (p + z)) V :=
    hU.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hxV : L x ∈ V := hpU
  have hW : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hψ hVo.uniqueDiffOn hW.uniqueDiffOn hxV le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hW hxV, iteratedFDerivWithin_of_isOpen _ hVo hxV,
    iteratedFDeriv_comp_add_left] at key
  exact key

theorem contDiffAt_comp_affine {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {φ : E → ℝ} {p : E} {j : ℕ∞} (L : E' →L[ℝ] E)
    {x : E'} (hφ : ContDiffAt ℝ j φ (p + L x)) : ContDiffAt ℝ j (fun u => φ (p + L u)) x :=
  hφ.comp x (contDiffAt_const.add L.contDiff.contDiffAt)

/-- The derivative of a slice at a shifted base point along a sub-family. -/
theorem iteratedFDeriv_sliceX_sub (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K j : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ j (sliceX F B X) p) (v : Fin j → Fin m → ℝ) :
    iteratedFDeriv ℝ j (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 v =
      iteratedFDeriv ℝ j (sliceX F B X) p (fun l => embL ι (v l)) := by
  rw [sliceX_sub]
  have h' : ContDiffAt ℝ j (sliceX F B X) (p + embL ι 0) := by simpa using h
  rw [iteratedFDeriv_comp_affine (embL ι) h']
  simp

theorem iteratedFDeriv_sliceX_sub_ev (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ m (sliceX F B X) p) :
    iteratedFDeriv ℝ m (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 (ev m) =
      iteratedFDeriv ℝ m (sliceX F B X) p (fun l => Pi.single (ι l) 1) := by
  rw [iteratedFDeriv_sliceX_sub F B X ι p h]
  simp [embL_single]

theorem contDiffAt_sliceX_sub (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {m K : ℕ} {j : ℕ∞}
    (X : Fin K → Field ℤ (Lie N)) (ι : Fin m → Fin K) (p : Fin K → ℝ)
    (h : ContDiffAt ℝ j (sliceX F B X) p) :
    ContDiffAt ℝ j (sliceX F (B + ∑ i, p i • X i) (X ∘ ι)) 0 := by
  rw [sliceX_sub]
  exact contDiffAt_comp_affine (embL ι) (by simpa using h)

theorem sum_single_smul {K : ℕ} (i₀ : Fin K) (s : ℝ) (X : Fin K → Field ℤ (Lie N)) :
    ∑ i, (Pi.single i₀ s : Fin K → ℝ) i • X i = s • X i₀ := by
  rw [Finset.sum_eq_single i₀]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- **The first direction as a derivative in one variable.** -/
theorem hasDerivAt_cons (F : Field ℤ (Lie N) → ℝ) (B : Field ℤ (Lie N)) {k : ℕ}
    (X : Fin (k + 1) → Field ℤ (Lie N)) (h : ContDiffAt ℝ (k + 1) (sliceX F B X) 0) :
    HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ k (sliceX F (B + s • X 0) (Fin.tail X)) 0 (ev k))
      (iteratedFDeriv ℝ (k + 1) (sliceX F B X) 0 (ev (k + 1))) 0 := by
  set φ := sliceX F B X
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ) 0 :=
    (h.iteratedFDeriv_right (m := 1) (i := k) (by simp [add_comm])).differentiableAt one_ne_zero
  have hl : HasDerivAt (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ))
      (Pi.single 0 1 : Fin (k + 1) → ℝ) 0 := by
    have e : (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ)) =
        fun s => s • (Pi.single 0 1 : Fin (k + 1) → ℝ) := by
      funext s j
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
    rw [e]
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Fin (k + 1) → ℝ)
  have hψ := ((hd.hasFDerivAt.continuousMultilinear_apply_const (fun l : Fin k =>
    (Pi.single l.succ 1 : Fin (k + 1) → ℝ))).comp_hasDerivAt_of_eq (x := (0 : ℝ)) hl (by simp))
  have heq : iteratedFDeriv ℝ (k + 1) φ 0 (ev (k + 1)) =
      ((fderiv ℝ (iteratedFDeriv ℝ k φ) 0).flipMultilinear fun l : Fin k =>
        (Pi.single l.succ 1 : Fin (k + 1) → ℝ)) (Pi.single 0 1) := by
    rw [iteratedFDeriv_succ_apply_left]
    rfl
  rw [heq]
  refine hψ.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ y in nhds (0 : Fin (k + 1) → ℝ), ContDiffAt ℝ k φ y :=
    (h.of_le (by norm_cast; omega)).eventually (by simp)
  have hc : Filter.Tendsto (fun s : ℝ => (Pi.single 0 s : Fin (k + 1) → ℝ)) (nhds 0) (nhds 0) := by
    have := hl.continuousAt.tendsto
    simpa using this
  filter_upwards [hc.eventually hev] with s hs
  have e1 := iteratedFDeriv_sliceX_sub_ev F B X Fin.succ (Pi.single 0 s) hs
  rw [sum_single_smul] at e1
  simp only [Function.comp_apply]
  exact e1

/-- **Exchange of the first two directions** of an iterated derivative of a `C^{k+2}` function. -/
theorem iteratedFDeriv_swap01 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ}
    {x : E} {k : ℕ} (hφ : ContDiffAt ℝ (k + 2) φ x) (v : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) φ x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (k + 2) φ x v := by
  set u := Fin.tail (Fin.tail v)
  set h : E → ℝ := fun z => iteratedFDeriv ℝ k φ z u
  have hh : ContDiffAt ℝ 2 h x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ u).contDiff.contDiffAt.comp x
      (hφ.iteratedFDeriv_right (by norm_cast; omega))
  have hsym := hh.isSymmSndFDerivAt (by simp)
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ w : Fin (k + 2) → E, Fin.tail (Fin.tail w) = u →
      iteratedFDeriv ℝ (k + 2) φ x w = fderiv ℝ (fderiv ℝ h) x (w 0) (w 1) := by
    intro w hw
    have d1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) φ) x :=
      (hφ.iteratedFDeriv_right (m := 1) (i := k + 1) (by norm_cast; omega)).differentiableAt
        one_ne_zero
    rw [d1.iteratedFDeriv_succ_apply_left']
    have hev : (fun y => iteratedFDeriv ℝ (k + 1) φ y (Fin.tail w)) =ᶠ[nhds x]
        fun y => fderiv ℝ h y (w 1) := by
      have : ∀ᶠ y in nhds x, ContDiffAt ℝ (k + 1) φ y :=
        (hφ.of_le (by norm_cast; omega)).eventually (by simp)
      filter_upwards [this] with y hy
      have dy : DifferentiableAt ℝ (iteratedFDeriv ℝ k φ) y :=
        (hy.iteratedFDeriv_right (m := 1) (i := k) (by norm_cast; omega)).differentiableAt
          one_ne_zero
      rw [dy.iteratedFDeriv_succ_apply_left']
      simp only [h, ← hw]
      rfl
    rw [hev.fderiv_eq, fderiv_clm_apply hdh (differentiableAt_const _)]
    simp
  rw [key v rfl, key (v ∘ Equiv.swap 0 1), hsym]
  · simp
  · funext i
    simp only [u, Fin.tail, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]

end YMFlow.M2.Proofs.TaylorRules
