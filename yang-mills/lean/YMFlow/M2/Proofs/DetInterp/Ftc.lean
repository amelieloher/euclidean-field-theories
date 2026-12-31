module

public import YMFlow.M2.Proofs.DetInterp.Blocks
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# x.detinterp, helper: the integral of (e.variation) over `[0,1]` (11:366-368)

The integrand `[t²]Tr(𝒪𝒳 - 𝒪'𝒵)` is bounded on `[0,1]` (kernel bounds uniform in `ϑ`: the families `𝒜_ϑ`,
`𝒜_ϑ⁻¹`, `∂𝒜_ϑ` and the resolvents of `□ + η²`, `∇*∇ + η²`), and it is the right derivative of
`G(ϑ) = 2[t²]𝔈_ϑ - 2[t²]𝔧(𝒜_ϑ) + 2[t²]𝔧(ℬ_ϑ)` up to the factor `-2η²` (`deriv_energy`), hence measurable. The
fundamental theorem of calculus gives `G(1) - G(0) = -2η² ∫_0^1 [t²]Tr(𝒪𝒳 - 𝒪'𝒵) dϑ`.
-/

@[expose] public section

noncomputable section

open YMFlow YMFlow.Lib.Misc Complex Set Filter Topology Metric Matrix MeasureTheory
open scoped ComplexOrder

namespace YMFlow.M2.Proofs.DetInterp

section Unif

/-- Local bounds of a family on a compact set are uniform. -/
theorem unif_of_loc {ι ι' : Type} [Fintype ι] [Fintype ι'] {adE : Matrix ι ι ℝ} {adE' : Matrix ι' ι' ℝ}
    {O O' : ℝ → TKernel ι ι'} {S : Set ℝ} (hS : IsCompact S) (h : M2.IsCovDiffFamilyLoc adE adE' O O' S) :
    M2.IsCovDiffFamily adE adE' O O' S := by
  obtain ⟨Oz, Oz', hcov, hb, hd⟩ := h
  choose! ρ c C hρ hc hbd using hb
  obtain ⟨t, htS, hcover⟩ := hS.elim_nhds_subcover (fun θ₀ => ball θ₀ (ρ θ₀))
    (fun θ₀ hθ₀ => ball_mem_nhds θ₀ (hρ θ₀ hθ₀))
  set cs : Finset ℝ := insert 1 (t.image c)
  set Cs : Finset ℝ := insert 0 (t.image C)
  have hcs : cs.Nonempty := Finset.insert_nonempty _ _
  have hCs : Cs.Nonempty := Finset.insert_nonempty _ _
  have hcpos : 0 < cs.min' hcs := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨θ₀, hθ₀, rfl⟩ := Finset.mem_image.1 hy
      exact hc θ₀ (htS θ₀ hθ₀)
  refine ⟨Oz, Oz', cs.min' hcs, Cs.max' hCs, hcpos, hcov, fun θ hθ z n i j => ?_, hd⟩
  obtain ⟨θ₀, hθ₀t, hθb⟩ : ∃ θ₀ ∈ t, θ ∈ ball θ₀ (ρ θ₀) := by
    simpa only [mem_iUnion, exists_prop] using hcover hθ
  have hd' : |θ - θ₀| < ρ θ₀ := by rw [← Real.dist_eq]; exact hθb
  obtain ⟨b1, b2⟩ := hbd θ₀ (htS θ₀ hθ₀t) θ hθ hd' z n i j
  have hCle : C θ₀ ≤ Cs.max' hCs :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem C hθ₀t))
  have hC0 : 0 ≤ Cs.max' hCs := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hcle : cs.min' hcs ≤ c θ₀ :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c hθ₀t))
  have he := exp_mono hcle (Nat.cast_nonneg (pdist z 0))
  have key : ∀ x, x ≤ C θ₀ * Real.exp (-(c θ₀ * pdist z 0)) →
      x ≤ Cs.max' hCs * Real.exp (-(cs.min' hcs * pdist z 0)) := fun x hx =>
    hx.trans ((mul_le_mul_of_nonneg_right hCle (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left he hC0))
  exact ⟨key _ b1, key _ b2⟩

/-- `|[tⁿ]Tr 𝒪| ≤ |E| C` for a kernel bound `C`. -/
theorem abs_Tr_le {ι : Type} [Fintype ι] {X : TKernel ι ι} {c C : ℝ} {p : ℕ} (h : KBqt c C p X.toC)
    (n : Fin 3) : |X.Tr n| ≤ Fintype.card ι * C := by
  have hi : ∀ i, |X n 0 0 i i| ≤ C := fun i => by
    have := h n 0 0 i i
    simp only [TKernel.toC, KernelM.toC, Matrix.map_apply, norm_real, Real.norm_eq_abs,
      YMFlow.Lib.LatticeSym.pdist_self', Nat.cast_zero, add_zero, one_pow, mul_one, mul_zero, neg_zero,
      Real.exp_zero] at this
    exact this
  simp only [TKernel.Tr, Matrix.trace, Matrix.diag]
  calc |∑ i, X n 0 0 i i| ≤ ∑ i, |X n 0 0 i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp

/-- Uniform kernel bounds of a family with uniformly decaying coefficients. -/
theorem kbqt_fam {ι : Type} [Fintype ι] {adE : Matrix ι ι ℝ} {O O' : ℝ → TKernel ι ι} {S : Set ℝ}
    (h : M2.IsCovDiffFamily adE adE O O' S) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ θ ∈ S, KBqt c C 2 (O θ).toC ∧ KBqt c C 2 (O' θ).toC := by
  obtain ⟨Oz, Oz', c, C, hc, hcov, hb, -⟩ := h
  have h0 : 0 ≤ (1 + mb (cC adE)) ^ 2 * max C 0 * YMFlow.Lib.Series.powA 4 c := by
    have := mb_nonneg (cC adE)
    have := YMFlow.Lib.Series.powA_nonneg 4 hc
    have := le_max_right C 0
    positivity
  refine ⟨c / 2, _, half_pos hc, h0, fun θ hθ => ⟨?_, ?_⟩⟩
  · exact kbqt_realR (hcov θ hθ).1 hc (le_max_right _ _) fun z n i j =>
      (hb θ hθ z n i j).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · exact kbqt_realR (hcov θ hθ).2 hc (le_max_right _ _) fun z n i j =>
      (hb θ hθ z n i j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

theorem kbqt_mul {ι ι' ι'' : Type} [Fintype ι'] {X : TKernel ι ι'} {Y : TKernel ι' ι''} {c C1 C2 : ℝ}
    {p1 p2 : ℕ} (hc : 0 < c) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hX : KBqt c C1 p1 X.toC)
    (hY : KBqt c C2 p2 Y.toC) :
    KBqt (c / 2) (3 * compC (Fintype.card ι') c C1 C2 p2) (p1 + p2) (X.mul Y).toC := by
  rw [toC_mul (KBqt.kbt hc hC1 hX) (KBqt.kbt hc hC2 hY)]
  exact KBqt.cmul hc hC1 hC2 hX hY

end Unif

section Gen

variable {ιP ιT ιF ιG : Type} [Fintype ιP] [DecidableEq ιP] [Fintype ιT] [DecidableEq ιT]
  [Fintype ιF] [DecidableEq ιF] [Fintype ιG] [DecidableEq ιG]
  {adP : Matrix ιP ιP ℝ} {adT : Matrix ιT ιT ℝ} {adF : Matrix ιF ιF ℝ} {adG : Matrix ιG ιG ℝ}

/-- `[t²]Tr(𝒪𝒳 - 𝒪'𝒵)` along the path. -/
abbrev vt (Q : TKernel ιP ιP) (A : TKernel ιP ιT) (B : TKernel ιF ιG) (Gr : TKernel ιP ιF) (η θ : ℝ) : ℝ :=
  ((Kth Q A θ + (Dth Gr A B θ).mul (Dth Gr A B θ).adj + (η ^ 2) • TKernel.one).inv.mul (Xg A θ)).Tr 2 -
    (((Dth Gr A B θ).adj.mul (Dth Gr A B θ) + (η ^ 2) • TKernel.one).inv.mul (Xg B θ)).Tr 2

/-- `G(ϑ) = 2[t²]𝔈_ϑ - 2[t²]𝔧(𝒜_ϑ) + 2[t²]𝔧(ℬ_ϑ)`. -/
abbrev Gf (Q : TKernel ιP ιP) (A : TKernel ιP ιT) (B : TKernel ιF ιG) (Gr : TKernel ιP ιF) (η s : ℝ) : ℝ :=
  2 * regEnergy (Kth Q A s) (Dth Gr A B s) η 2 - 2 * jfrak (pathA A s) 2 + 2 * jfrak (pathA B s) 2

/-- Uniform kernel bounds of `𝒳 = 𝒜_ϑ⁻¹∂𝒜_ϑ` on `[0,1]`. -/
theorem kbqt_X [Nonempty ιP] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A) :
    ∃ c C : ℝ, ∃ p : ℕ, 0 < c ∧ 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) 1, KBqt c C p (Xg A θ).toC := by
  obtain ⟨c1, C1, hc1, hC1, h1⟩ := kbqt_fam (path_family (posCov_W hP hT hA hAi) diff_rsqrt).1
  obtain ⟨c2, C2, hc2, hC2, h2⟩ := kbqt_fam (unif_of_loc isCompact_Icc (famAi hP hT hA hAi))
  refine ⟨min c1 c2 / 2, 3 * compC (Fintype.card ιP) (min c1 c2) C2 C1 2, 2 + 2,
    half_pos (lt_min hc1 hc2), mul_nonneg (by norm_num) (compC_nonneg _ _ _ hC2 hC1), fun θ hθ => ?_⟩
  exact kbqt_mul (lt_min hc1 hc2) hC2 hC1 ((h2 θ hθ).1.mono hC2 (min_le_right _ _) le_rfl le_rfl)
    ((h1 θ hθ).2.mono hC1 (min_le_left _ _) le_rfl le_rfl)

/-- Uniform kernel bounds of the resolvents `(□ + η²)⁻¹`, `(∇*∇ + η²)⁻¹` on `[0,1]`. -/
theorem kbqt_box [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) {η : ℝ} (hη : 0 < η) :
    ∃ m M : ℝ, ∃ p : ℕ, 0 < m ∧ 0 ≤ M ∧ ∀ θ ∈ Icc (0 : ℝ) 1,
      KBqt m M p (Kth Q A θ + (Dth Gr A B θ).mul (Dth Gr A B θ).adj + (η ^ 2) • TKernel.one).inv.toC ∧
      KBqt m M p ((Dth Gr A B θ).adj.mul (Dth Gr A B θ) + (η ^ 2) • TKernel.one).inv.toC := by
  have hS : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have fK := famK hP hT hA hAi hQ
  have fD := famD hP hT hF hG hA hAi hB hBi hGr
  have fbox := unif_of_loc isCompact_Icc (family_add (family_add fK (family_mul hS fD (family_adj hP hF fD)))
    (family_const (S := Icc 0 1) (cov_smul (η ^ 2) (cov_one adP (ι := ιP)))))
  have flap := unif_of_loc isCompact_Icc (family_add (family_mul hS (family_adj hP hF fD) fD)
    (family_const (S := Icc 0 1) (cov_smul (η ^ 2) (cov_one adF (ι := ιF)))))
  have hdom := pathDomain_gen hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hη
  have hinv : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {z | 0 < z.re} := fun z hz =>
    (differentiableAt_inv (fun h => by simp [h] at hz)).differentiableWithinAt
  obtain ⟨c01, R01, m1, M1, p1, hm1, hM1, -, hK1⟩ := holo_family zero_le_one fbox
    (fun s hs => posCov_pd (hdom.2.2.2 s hs).2.2.2.2.1) hinv
  obtain ⟨c02, R02, m2, M2, p2, hm2, hM2, -, hK2⟩ := holo_family zero_le_one flap
    (fun s hs => posCov_pd (hdom.2.2.2 s hs).2.2.2.2.2) hinv
  refine ⟨min m1 m2, max M1 M2, max p1 p2, lt_min hm1 hm2, le_max_of_le_left hM1, fun θ hθ => ⟨?_, ?_⟩⟩
  · obtain ⟨Bz, hBc, -, hBp⟩ := (hdom.2.2.2 θ hθ).2.2.2.2.1
    have h := (hK1 θ hθ).1
    rw [holoC_inv hBc hBp] at h
    exact (kbqt_re h).mono hM1 (min_le_left _ _) (le_max_left _ _) (le_max_left _ _)
  · obtain ⟨Bz, hBc, -, hBp⟩ := (hdom.2.2.2 θ hθ).2.2.2.2.2
    have h := (hK2 θ hθ).1
    rw [holoC_inv hBc hBp] at h
    exact (kbqt_re h).mono hM2 (min_le_right _ _) (le_max_right _ _) (le_max_right _ _)

/-- `[t²]Tr(𝒪𝒳 - 𝒪'𝒵)` is bounded on `[0,1]`. -/
theorem vt_bound [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, ∀ θ ∈ Icc (0 : ℝ) 1, |vt Q A B Gr η θ| ≤ M := by
  obtain ⟨m, M, p, hm, hM, hO⟩ := kbqt_box hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hη
  obtain ⟨cA, CA, pA, hcA, hCA, hXA⟩ := kbqt_X hP hT hA hAi
  obtain ⟨cB, CB, pB, hcB, hCB, hXB⟩ := kbqt_X hF hG hB hBi
  set c := min m (min cA cB)
  have hc : 0 < c := lt_min hm (lt_min hcA hcB)
  refine ⟨Fintype.card ιP * (3 * compC (Fintype.card ιP) c M CA pA) +
    Fintype.card ιF * (3 * compC (Fintype.card ιF) c M CB pB), fun θ hθ => ?_⟩
  have h1 := abs_Tr_le (kbqt_mul hc hM hCA ((hO θ hθ).1.mono hM (min_le_left _ _) le_rfl le_rfl)
    ((hXA θ hθ).mono hCA ((min_le_right _ _).trans (min_le_left _ _)) le_rfl le_rfl)) 2
  have h2 := abs_Tr_le (kbqt_mul hc hM hCB ((hO θ hθ).2.mono hM (min_le_left _ _) le_rfl le_rfl)
    ((hXB θ hθ).mono hCB ((min_le_right _ _).trans (min_le_right _ _)) le_rfl le_rfl)) 2
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **`G(1) - G(0) = -2η² ∫_0^1 [t²]Tr(𝒪𝒳 - 𝒪'𝒵) dϑ`**, the integrand integrable. -/
theorem ftc_gen [Nonempty ιP] [Nonempty ιF] (hP : adP.transpose = -adP) (hT : adT.transpose = -adT)
    (hF : adF.transpose = -adF) (hG : adG.transpose = -adG)
    {A : TKernel ιP ιT} (hA : M2.IsCov adP adT A) (hAi : M2.HasCovInv adP adT A)
    {B : TKernel ιF ιG} (hB : M2.IsCov adF adG B) (hBi : M2.HasCovInv adF adG B)
    {Q : TKernel ιP ιP} (hQ : M2.IsCov adP adP Q) (hQa : Q.adj = Q)
    (hQp : ∀ Qz, Q.IsCovariantWith adP adP Qz → ∀ k, (tSymbol Qz 0 k).PosSemidef)
    {Gr : TKernel ιP ιF} (hGr : M2.IsCov adP adF Gr) (hQG : Q.mul Gr = 0) {η : ℝ} (hη : 0 < η) :
    IntervalIntegrable (vt Q A B Gr η) volume 0 1 ∧
      Gf Q A B Gr η 1 - Gf Q A B Gr η 0 = -(2 * η ^ 2) * ∫ θ in (0 : ℝ)..1, vt Q A B Gr η θ := by
  have hd : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (Gf Q A B Gr η) (-(2 * η ^ 2) * vt Q A B Gr η θ)
      (Icc 0 1) θ := fun θ hθ => deriv_energy hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hQG hη hθ
  have hda : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt (Gf Q A B Gr η) (-(2 * η ^ 2) * vt Q A B Gr η θ) θ :=
    fun θ hθ => (hd θ (Ioo_subset_Icc_self hθ)).hasDerivAt (Icc_mem_nhds hθ.1 hθ.2)
  obtain ⟨M, hM⟩ := vt_bound hP hT hF hG hA hAi hB hBi hQ hQa hQp hGr hη
  have hη2 : -(2 * η ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have eq_vt : ∀ θ ∈ Ioo (0 : ℝ) 1,
      (-(2 * η ^ 2))⁻¹ * derivWithin (Gf Q A B Gr η) (Ici θ) θ = vt Q A B Gr η θ := fun θ hθ => by
    rw [(hda θ hθ).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici θ)]
    field_simp
  have hint : IntervalIntegrable (vt Q A B Gr η) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have hm := (stronglyMeasurable_derivWithin_Ici (Gf Q A B Gr η)).aestronglyMeasurable (μ := volume)
    have hI : IntegrableOn (fun θ => (-(2 * η ^ 2))⁻¹ * derivWithin (Gf Q A B Gr η) (Ici θ) θ)
        (Ioo 0 1) volume := by
      refine Measure.integrableOn_of_bounded (M := M) (by simp) (hm.const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      rw [eq_vt θ hθ, Real.norm_eq_abs]
      exact hM θ (Ioo_subset_Icc_self hθ)
    exact hI.congr_fun (fun θ hθ => eq_vt θ hθ) measurableSet_Ioo
  have hcont : ContinuousOn (Gf Q A B Gr η) (Icc 0 1) := fun θ hθ => (hd θ hθ).continuousWithinAt
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcont
    (fun x hx => (hda x hx).hasDerivWithinAt) (hint.const_mul (-(2 * η ^ 2)))
  rw [intervalIntegral.integral_const_mul] at e
  exact ⟨hint, e.symm⟩

end Gen

end YMFlow.M2.Proofs.DetInterp
