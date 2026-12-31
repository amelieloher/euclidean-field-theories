module

public import YMFlow.M2.Proofs.DetInterp.Var

/-!
# x.detinterp, helper: families of covariant `t`-kernels (11:356-358)

Uniform families are local families; constants and sums; congruences; the inverse of `𝒜_ϑ` is
`Re((1-ϑ) + ϑ𝒲)^{1/2}` (multiplicativity of the calculus), and `∂(𝒜⁻¹) = -𝒜⁻¹(∂𝒜)𝒜⁻¹` (product rule).
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Families

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
  {S : Set ℝ}

theorem family_const {Cc : TKernel ι ι'} {Cz : Pt ℤ → Fin 3 → Matrix ι ι' ℝ}
    (hC : Cc.IsCovariantWith adE adE' Cz) :
    M2.IsCovDiffFamilyLoc adE adE' (fun _ => Cc) (fun _ => 0) S := by
  obtain ⟨c, C, hc, hb⟩ := hC.2.1
  refine ⟨fun _ => Cz, fun _ _ _ => 0, fun _ _ => ⟨hC, cov_zero adE adE'⟩,
    fun _ _ => ⟨1, c, max C 0, one_pos, hc, fun _ _ _ z n i j => ⟨?_, ?_⟩⟩,
    fun _ _ n y y' i j => hasDerivWithinAt_const _ _ _⟩
  · exact (hb z n i j).trans (by gcongr; exact le_max_left _ _)
  · simp only [Matrix.zero_apply, abs_zero]; positivity

theorem family_add {A A' B B' : ℝ → TKernel ι ι'} (hA : M2.IsCovDiffFamilyLoc adE adE' A A' S)
    (hB : M2.IsCovDiffFamilyLoc adE adE' B B' S) :
    M2.IsCovDiffFamilyLoc adE adE' (fun θ => A θ + B θ) (fun θ => A' θ + B' θ) S := by
  obtain ⟨Az, Az', hAc, hAb, hAd⟩ := hA
  obtain ⟨Bz, Bz', hBc, hBb, hBd⟩ := hB
  refine ⟨fun θ z n => Az θ z n + Bz θ z n, fun θ z n => Az' θ z n + Bz' θ z n,
    fun θ hθ => ⟨cov_add (hAc θ hθ).1 (hBc θ hθ).1, cov_add (hAc θ hθ).2 (hBc θ hθ).2⟩,
    fun θ0 hθ0 => ?_, fun θ hθ n y y' i j => (hAd θ hθ n y y' i j).add (hBd θ hθ n y y' i j)⟩
  obtain ⟨ρ1, c1, C1, hρ1, hc1, b1⟩ := hAb θ0 hθ0
  obtain ⟨ρ2, c2, C2, hρ2, hc2, b2⟩ := hBb θ0 hθ0
  refine ⟨min ρ1 ρ2, min c1 c2, max C1 0 + max C2 0, lt_min hρ1 hρ2, lt_min hc1 hc2,
    fun θ hθ hθr z n i j => ?_⟩
  have hd : (0 : ℝ) ≤ pdist z 0 := Nat.cast_nonneg _
  have r1 := b1 θ hθ (hθr.trans_le (min_le_left _ _)) z n i j
  have r2 := b2 θ hθ (hθr.trans_le (min_le_right _ _)) z n i j
  have w : ∀ {x C' c'}, |x| ≤ C' * Real.exp (-(c' * pdist z 0)) → min c1 c2 ≤ c' →
      |x| ≤ max C' 0 * Real.exp (-(min c1 c2 * pdist z 0)) := fun h h1 =>
    bound_mono h (le_max_left _ _) h1 hd (le_max_right _ _)
  have e : ∀ x y : ℝ, |x| ≤ max C1 0 * Real.exp (-(min c1 c2 * pdist z 0)) →
      |y| ≤ max C2 0 * Real.exp (-(min c1 c2 * pdist z 0)) →
      |x + y| ≤ (max C1 0 + max C2 0) * Real.exp (-(min c1 c2 * pdist z 0)) := fun x y hx hy =>
    (abs_add_le x y).trans (by rw [add_mul]; exact add_le_add hx hy)
  exact ⟨e _ _ (w r1.1 (min_le_left _ _)) (w r2.1 (min_le_right _ _)),
    e _ _ (w r1.2 (min_le_left _ _)) (w r2.2 (min_le_right _ _))⟩

theorem family_congr {O O' O2 O2' : ℝ → TKernel ι ι'} (h : M2.IsCovDiffFamilyLoc adE adE' O O' S)
    (hO : ∀ θ ∈ S, O θ = O2 θ) (hO' : ∀ θ ∈ S, O' θ = O2' θ) :
    M2.IsCovDiffFamilyLoc adE adE' O2 O2' S := by
  obtain ⟨Oz, Oz', hc, hb, hd⟩ := h
  refine ⟨Oz, Oz', fun θ hθ => ?_, hb, fun θ hθ n y y' i j => ?_⟩
  · rw [← hO θ hθ, ← hO' θ hθ]; exact hc θ hθ
  · rw [← hO' θ hθ]
    exact (hd θ hθ n y y' i j).congr (fun s hs => by rw [hO s hs]) (by rw [hO θ hθ])

end Families

section Power

/-- `z ↦ z^r` (real `r`) is holomorphic on the right half plane. -/
theorem diff_cpow (r : ℝ) : DifferentiableOn ℂ (fun z : ℂ => z ^ (r : ℂ)) {z | 0 < z.re} := fun _ hz =>
  (differentiableAt_id.cpow (differentiableAt_const _) (Or.inl hz)).differentiableWithinAt

/-- `z^r` is real on the right half plane. -/
theorem conj_cpow (r : ℝ) : ∀ z ∈ {z : ℂ | 0 < z.re},
    (starRingEnd ℂ z) ^ (r : ℂ) = starRingEnd ℂ (z ^ (r : ℂ)) := fun z hz => by
  have harg : (starRingEnd ℂ z).arg ≠ Real.pi := by
    intro h
    have h1 := Complex.arg_eq_pi_iff.1 h
    simp only [Complex.conj_re] at h1
    exact absurd h1.1 (not_lt.2 (le_of_lt hz))
  have := Complex.cpow_conj (starRingEnd ℂ z) (r : ℂ) harg
  rwa [Complex.conj_ofReal, Complex.conj_conj] at this

theorem rsq_eq : rsq = fun z : ℂ => z ^ (((-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
  funext z; push_cast; ring_nf

/-- `x^r > 0` for `x > 0`. -/
theorem pos_cpow (r : ℝ) : ∀ x : ℝ, 0 < x → 0 < (x : ℂ) ^ (r : ℂ) := fun x hx => by
  rw [← Complex.ofReal_cpow hx.le]
  exact Complex.zero_lt_real.2 (Real.rpow_pos_of_pos hx _)

end Power

section Inverse

variable {ι : Type} [Fintype ι] [DecidableEq ι] {adE : Matrix ι ι ℝ}

/-- `Re f(𝒪)` is the real part of a real `t`-kernel. -/
theorem holo_toC [Nonempty ι] {O : TKernel ι ι} (hO : M2.IsPosCov adE O) (r : ℝ) :
    ((O.holoC fun z => z ^ (r : ℂ)).re).toC = O.holoC fun z => z ^ (r : ℂ) := by
  obtain ⟨Oz, hc, -, hp⟩ := hO
  exact re_toC_of_im (holoC_real hc hp (conj_cpow r))

/-- `Re 𝒪^r · Re 𝒪^s = Re 𝒪^{r+s}`. -/
theorem holo_mul_re [Nonempty ι] {O : TKernel ι ι} (hO : M2.IsPosCov adE O) (r s : ℝ) :
    ((O.holoC fun z => z ^ (r : ℂ)).re).mul ((O.holoC fun z => z ^ (s : ℂ)).re) =
      (O.holoC fun z => z ^ ((r + s : ℝ) : ℂ)).re := by
  obtain ⟨Oz, hc, ha, hp⟩ := hO
  have k1 : KBt ((O.holoC fun z => z ^ (r : ℂ)).re).toC := by
    rw [holo_toC ⟨Oz, hc, ha, hp⟩]; exact (holoC_isCovC hc hp (diff_cpow r)).kbt
  have k2 : KBt ((O.holoC fun z => z ^ (s : ℂ)).re).toC := by
    rw [holo_toC ⟨Oz, hc, ha, hp⟩]; exact (holoC_isCovC hc hp (diff_cpow s)).kbt
  have e := toC_mul k1 k2
  rw [holo_toC ⟨Oz, hc, ha, hp⟩, holo_toC ⟨Oz, hc, ha, hp⟩, ← holoC_mul hc hp (diff_cpow r) (diff_cpow s)] at e
  have e2 : (O.holoC fun z => z ^ (r : ℂ) * z ^ (s : ℂ)) = O.holoC fun z => z ^ ((r + s : ℝ) : ℂ) :=
    holoC_congr hc hp fun z hz => by
      have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl 0 hz
      rw [← Complex.cpow_add _ _ hz0]; push_cast; rfl
  rw [e2] at e
  rw [← re_toC (TKernel.mul _ _), e]

/-- `Re 𝒪^0 = 1`. -/
theorem holo_zero_re [Nonempty ι] {O : TKernel ι ι} (hO : M2.IsPosCov adE O) :
    (O.holoC fun z => z ^ ((0 : ℝ) : ℂ)).re = TKernel.one := by
  obtain ⟨Oz, hc, -, hp⟩ := hO
  have e : (O.holoC fun z => z ^ ((0 : ℝ) : ℂ)) = O.holoC fun _ => 1 :=
    holoC_congr hc hp fun z _ => by simp
  rw [e, holoC_one hc hp, ← one_toC, re_toC]

/-- **`(Re 𝒪^{-1/2})⁻¹ = Re 𝒪^{1/2}`.** -/
theorem inv_rsq [Nonempty ι] {O : TKernel ι ι} (hO : M2.IsPosCov adE O) :
    TKernel.inv (O.holoC fun z => z ^ (((-(1 / 2 : ℝ)) : ℝ) : ℂ)).re =
      (O.holoC fun z => z ^ (((1 / 2 : ℝ)) : ℂ)).re := by
  have hp := posCov_holo hO.choose_spec.1 hO.choose_spec.2.2 hO.choose_spec.2.1 (diff_cpow (-(1 / 2)))
    (conj_cpow _) (pos_cpow _)
  obtain ⟨hIc, h1, -⟩ := inv_props ⟨_, hp.choose_spec.1⟩ (posCov_pd hp)
  have e1 := holo_mul_re hO (1 / 2) (-(1 / 2))
  rw [show (1 / 2 : ℝ) + -(1 / 2) = 0 by ring, holo_zero_re hO] at e1
  have k1 : KBt ((O.holoC fun z => z ^ (((-(1 / 2 : ℝ)) : ℝ) : ℂ)).re).toC := by
    rw [holo_toC hO]; exact (holoC_isCovC hO.choose_spec.1 hO.choose_spec.2.2 (diff_cpow _)).kbt
  have k2 : KBt ((O.holoC fun z => z ^ ((1 / 2 : ℝ) : ℂ)).re).toC := by
    rw [holo_toC hO]; exact (holoC_isCovC hO.choose_spec.1 hO.choose_spec.2.2 (diff_cpow _)).kbt
  exact (rinv_unique k1 k2 (isCov_kbt hIc) e1 h1).symm

end Inverse

end YMFlow.M2.Proofs.DetInterp
