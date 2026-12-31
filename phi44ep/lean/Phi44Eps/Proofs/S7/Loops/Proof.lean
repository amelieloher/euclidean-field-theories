module

public import Phi44Eps.Statements.S7.WeakStatements
import Phi44Eps.Proofs.Foundations.CumulantAlgebra.Reindex
import Phi44Eps.Proofs.Foundations.Kernels.Heat
import Phi44Eps.Proofs.S5.KernelBounds.Heat
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S7.Series.Shape
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Masses and size of the loops

Paper `paper/phi44eps.tex`, lines 219–233, 1753–1758, 1805–1808, 1815–1823, and 2011–2014.
The contact sums are absolutely convergent by `ShapeSeries`.
-/

public section

open scoped ENNReal

namespace Phi44Eps.Proofs

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem summable_without_exp {ι : Type*} {f a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (h : Summable fun i => f i * Real.exp (a i)) : Summable f := by
  refine Summable.of_norm_bounded h.abs fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (ha i))

private theorem contact_hasSum (h : ShapeSeriesConverge ε g lam R) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun x : PinnedFamily Site (2 * n) => contactShape R (shapeWeight ε g lam R) x.1)
      ((R ^ 3 * (R ^ ((n + 1 : ℝ) * alphaExp ε - 3 * n) /
        cutChi ε g lam R ^ (2 * (n + 1)))) * loopSum ε g lam R n) := by
  obtain ⟨c, hc, hsum⟩ := h.contact n hn
  have hs : Summable (fun p : PinnedFamily Site (2 * n) × Site × Site =>
      smoothingKernel R (p.2.1 - p.2.2) *
        signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite p.1.1 p.2.1) p.2.2)) :=
    summable_without_exp (fun p => mul_nonneg hc.le (Real.iSup_nonneg fun _ => norm_nonneg _)) hsum
  let A := R ^ 3 * (R ^ ((n + 1 : ℝ) * alphaExp ε - 3 * n) /
    cutChi ε g lam R ^ (2 * (n + 1)))
  have hcard : Fintype.card (Option (Option (Fin (2 * n)))) / 2 = n + 1 := by
    simp only [Fintype.card_option, Fintype.card_fin]
    omega
  have hw (x : Fin (2 * n) → Site) :
      contactShape R (shapeWeight ε g lam R) x =
        A * ∑' p : Site × Site, smoothingKernel R (p.1 - p.2) *
          signedCumulant (cutLaw ε g lam R 0) (attachSite (attachSite x p.1) p.2) := by
    rw [contactShape, ← tsum_mul_left]
    refine tsum_congr fun p => ?_
    simp only [shapeWeight, hcard, Nat.cast_add, Nat.cast_one, A]
    ring_nf
  have hprod := hs.prod.hasSum
  rw [← hs.tsum_prod] at hprod
  simp_rw [hw]
  exact hprod.mul_left A

private def loopsPinnedPair : Site ≃ PinnedFamily Site 2 where
  toFun z := ⟨![0, z], fun i hi => by
    rw [show i = (0 : Fin 2) from Fin.ext hi]
    rfl⟩
  invFun x := x.1 1
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (x.2 0 rfl).symm
    · rfl

private theorem shapeMass_four :
    shapeMass (shapeWeight ε g lam R : (Fin 4 → Site) → ℝ) = 6 * runningCoupling ε g lam R := by
  have hα : 2 * alphaExp ε - 3 = ε := by unfold alphaExp; ring
  rw [shapeMass, runningCoupling]
  simp only [shapeWeight_fin (ε := ε) (g := g) (lam := lam) (R := R) 2, signedCumulant,
    Fintype.card_fin]
  norm_num [hα, ← tsum_mul_left, tsum_neg]
  field_simp

/-- The contact masses and the zero mass of the profile defect (e.flow.loopmass and e.flow.eta). -/
theorem loopMasses : Phi44Eps.LoopMasses.Stmt := by
  intro ε g lam R hp hR hχ
  have h := shapeSeries ε g lam R hp hR hχ
  have hc₂ := contact_hasSum h (n := 1) le_rfl
  have hc₄ := contact_hasSum h (n := 2) (by decide)
  have hχ0 := h.chi_pos.ne'
  have hg0 := h.coupling_pos.ne'
  have hpow0 := (Real.rpow_pos_of_pos hR (alphaExp ε)).ne'
  have hα : 2 * alphaExp ε - 3 = ε := by unfold alphaExp; ring
  have hpow₂ : R ^ 3 * R ^ (2 * alphaExp ε - 3) = (R ^ alphaExp ε) ^ 2 := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR, ← Real.rpow_natCast (R ^ alphaExp ε) 2,
      ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  have hpow₃ : R ^ 3 * R ^ (3 * alphaExp ε - 6) = R ^ ε * R ^ alphaExp ε := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_add hR, ← Real.rpow_add hR]
    congr 1
    push_cast
    linarith only [hα]
  have hm : massLoop ε g lam R = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 *
      shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 2 → Site) → ℝ) := by
    rw [shapeMass, hc₂.tsum_eq, massLoop, runningMass, scaledChi, Real.rpow_neg hR.le]
    norm_num
    rw [← mul_div_assoc, hpow₂]
    field_simp
  have hs : couplingLoop ε g lam R = alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R /
      (12 * runningCoupling ε g lam R) * shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 4 → Site) → ℝ) := by
    rw [shapeMass, hc₄.tsum_eq, couplingLoop, runningMass, scaledChi, Real.rpow_neg hR.le]
    norm_num
    rw [← mul_div_assoc, hpow₃]
    field_simp
  refine ⟨h, hm, hs, ?_, shapeMass_four⟩
  have hc : HasSum (fun z : Site => contactShape R (shapeWeight ε g lam R) (![0, z] : Fin 2 → Site))
      (shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin 2 → Site) → ℝ)) :=
    loopsPinnedPair.hasSum_iff.mpr hc₂.summable.hasSum
  have hη := (h.profile.2.mul_left (massLoop ε g lam R)).sub
    (hc.mul_left (alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2))
  rwa [mul_one, ← hm, sub_self] at hη

/-- The last two indices index the two sites removed by the contact. -/
private def loopsContactIndices (m : ℕ) : Fin (m + 2) ≃ Option (Option (Fin m)) :=
  finSuccEquivLast.trans (Equiv.optionCongr finSuccEquivLast)

private def loopsContactSites {m : ℕ} (hm : 0 < m)
    (p : PinnedFamily Site m × Site × Site) : PinnedFamily Site (m + 2) :=
  ⟨attachSite (attachSite p.1.1 p.2.1) p.2.2 ∘ loopsContactIndices m, fun i hi => by
    let j : Fin m := ⟨0, hm⟩
    have hij : i = j.castSucc.castSucc := Fin.ext hi
    rw [hij]
    simpa [loopsContactIndices, attachSite] using p.1.2 j rfl⟩

private theorem loopsContactSites_injective {m : ℕ} (hm : 0 < m) :
    Function.Injective (loopsContactSites hm) := by
  intro p q hpq
  have he : attachSite (attachSite p.1.1 p.2.1) p.2.2 = attachSite (attachSite q.1.1 q.2.1) q.2.2 := by
    funext j
    have h := congrFun (congrArg Subtype.val hpq) ((loopsContactIndices m).symm j)
    simpa only [loopsContactSites, Function.comp_apply, Equiv.apply_symm_apply] using h
  exact Prod.ext (Subtype.ext (funext fun i => congrFun he (some (some i))))
    (Prod.ext (congrFun he (some none)) (congrFun he none))

private theorem loops_shapeWeight_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : ι → Site) :
    shapeWeight ε g lam R (x ∘ e) = shapeWeight ε g lam R x := by
  have h := (jointCumulantReindex Field (cutLaw ε g lam R 0) ι κ e fun i φ => φ (x i)).2
  simp only [shapeWeight, signedCumulant, Fintype.card_congr e, Function.comp_apply, h]

private theorem contact_mass_bounds (h : ShapeSeriesConverge ε g lam R) (hR : 0 < R)
    {K : ℝ} (hK : 0 ≤ K)
    (hk : ∀ x, R ^ 3 * smoothingKernel R x ∈ Set.Icc (0 : ℝ) K) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin (2 * n) → Site) → ℝ) ∧
    shapeMass (contactShape R (shapeWeight ε g lam R) : (Fin (2 * n) → Site) → ℝ) ≤
      K * shapeMass (shapeWeight ε g lam R : (Fin (2 * (n + 1)) → Site) → ℝ) := by
  have hm : 0 < 2 * n := by omega
  let f (p : PinnedFamily Site (2 * n) × Site × Site) :=
    R ^ 3 * smoothingKernel R (p.2.1 - p.2.2) *
      shapeWeight ε g lam R (attachSite (attachSite p.1.1 p.2.1) p.2.2)
  let w (q : PinnedFamily Site (2 * n + 2)) := shapeWeight ε g lam R q.1
  have hV := h.shape (n + 1) (by omega)
  have hw (q : PinnedFamily Site (2 * n + 2)) : 0 ≤ w q := by
    dsimp only [w]
    rw [shapeWeight_fin (n + 1)]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg h.chi_pos.le _)) (hV.1 q.1)
  have hws : Summable w := by
    obtain ⟨c, hc, hsum⟩ := hV.2
    have hs := summable_without_exp
      (fun x : PinnedFamily Site (2 * (n + 1)) => mul_nonneg hc.le (Real.iSup_nonneg fun _ => norm_nonneg _))
      hsum
    refine (hs.mul_left (R ^ ((n + 1 : ℕ) * alphaExp ε - 3 * (((n + 1 : ℕ) : ℝ) - 1)) /
      cutChi ε g lam R ^ (2 * (n + 1)))).congr fun q => ?_
    exact (shapeWeight_fin (n + 1) q.1).symm
  have he (p : PinnedFamily Site (2 * n) × Site × Site) :
      shapeWeight ε g lam R (attachSite (attachSite p.1.1 p.2.1) p.2.2) =
        w (loopsContactSites hm p) := (loops_shapeWeight_reindex (loopsContactIndices (2 * n)) _).symm
  have hf0 (p : PinnedFamily Site (2 * n) × Site × Site) : 0 ≤ f p := by
    dsimp only [f]
    rw [he]
    exact mul_nonneg (hk _).1 (hw _)
  have hle (p : PinnedFamily Site (2 * n) × Site × Site) : f p ≤ K * w (loopsContactSites hm p) := by
    dsimp only [f]
    rw [he]
    exact mul_le_mul_of_nonneg_right (hk _).2 (hw _)
  have hKs := hws.mul_left K
  have hinj := loopsContactSites_injective hm
  have hf := (hKs.comp_injective hinj).of_nonneg_of_le hf0 hle
  change (0 ≤ ∑' x : PinnedFamily Site (2 * n), ∑' p : Site × Site, f (x, p)) ∧
    (∑' x : PinnedFamily Site (2 * n), ∑' p : Site × Site, f (x, p)) ≤ K * ∑' q, w q
  rw [← hf.tsum_prod, ← tsum_mul_left]
  exact ⟨tsum_nonneg hf0,
    hf.tsum_le_tsum_of_inj _ hinj (fun q _ => mul_nonneg hK (hw q)) hle hKs⟩

private theorem exists_scaled_heat_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Site,
      R ^ 3 * smoothingKernel R x ∈ Set.Icc (0 : ℝ) K := by
  obtain ⟨D, hD⟩ := heatKernelBounds.1 0 1 (by norm_num)
  let K := max D 0
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨K, hK, fun R hR x => ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have h := hD (R ^ 2) hR2 x [] rfl
  change |heatKernel (R ^ 2) x| ≤
    D * (R ^ 2) ^ (-((3 + (0 : ℕ) : ℝ) / 2)) * Real.exp (-(1 * siteNorm x / √(R ^ 2))) at h
  simp only [Nat.cast_zero, add_zero, one_mul] at h
  have hpow : (R ^ 2) ^ (-(3 / 2) : ℝ) = (R ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le]
    norm_num
  have hheat : 0 ≤ heatKernel (R ^ 2) x := Kernels.heatKernel_nonneg (sq_nonneg R) x
  have hR3 : 0 < R ^ 3 := pow_pos hR0 _
  have hexp : Real.exp (-(siteNorm x / √(R ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
  refine ⟨mul_nonneg hR3.le hheat, ?_⟩
  rw [hpow, abs_of_nonneg hheat] at h
  change R ^ 3 * heatKernel (R ^ 2) x ≤ K
  calc
    _ ≤ R ^ 3 * (K * (R ^ 3)⁻¹ * Real.exp (-(siteNorm x / √(R ^ 2)))) := by
      refine mul_le_mul_of_nonneg_left (h.trans ?_) hR3.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hR3.le)) (Real.exp_pos _).le
    _ = K * Real.exp (-(siteNorm x / √(R ^ 2))) := by
      rw [← mul_assoc, mul_left_comm (R ^ 3) K, mul_inv_cancel₀ hR3.ne', mul_one]
    _ ≤ K := mul_le_of_le_one_right hK hexp

private theorem scaled_chi_eq_gamma (hΓ : Real.Gamma (1 - alphaExp ε / 2) ≠ 0) :
    scaledChi ε g lam R = Real.Gamma (1 - alphaExp ε / 2) * runningMass ε g lam R := by
  rw [runningMass_eq_mul_scaledChi, cutMass, Real.one_rpow, one_div,
    ← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]

/-- Uniform bounds on the loops in the strip `|y_R - 1| ≤ 1/10` (e.flow.loops). -/
theorem loopBounds : Phi44Eps.LoopBounds.Stmt := by
  obtain ⟨K, hK, hk⟩ := exists_scaled_heat_bound
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  let B := max (2 * M) 1
  have hB : 1 ≤ B := le_max_right _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨12 * B ^ 2 * K, ?_⟩
  intro ε g lam R hp hR hχ hy
  have hR0 := zero_lt_one.trans_le hR
  obtain ⟨h, hρ, hσ, -, hμ⟩ := loopMasses ε g lam R hp hR0 hχ
  have hα0 : 0 ≤ alphaExp ε := by unfold alphaExp; linarith only [hp.1]
  have hα2 : alphaExp ε ≤ 2 := by unfold alphaExp; linarith only [hp.2.1]
  have hy0 : 0 ≤ runningMass ε g lam R := by linarith only [(abs_le.mp hy).1]
  have hy2 : runningMass ε g lam R ≤ 2 := by linarith only [(abs_le.mp hy).2]
  have harg : 1 - alphaExp ε / 2 ∈ Set.Icc (1 / 5 : ℝ) 1 := by
    constructor <;> unfold alphaExp <;> linarith only [hp.1, hp.2.1]
  obtain ⟨hΓlo, hΓhi⟩ := hΓ _ harg
  have hΓ0 := hm.trans_le hΓlo
  have hc0 : 0 ≤ scaledChi ε g lam R := by
    rw [scaled_chi_eq_gamma hΓ0.ne']
    exact mul_nonneg hΓ0.le hy0
  have hcB : scaledChi ε g lam R ≤ B := by
    rw [scaled_chi_eq_gamma hΓ0.ne']
    calc
      _ ≤ M * 2 := mul_le_mul hΓhi hy2 hy0 hM.le
      _ = 2 * M := mul_comm _ _
      _ ≤ B := le_max_left _ _
  obtain ⟨hC₂0, hC₂⟩ := contact_mass_bounds h hR0 hK (hk R hR) (n := 1) le_rfl
  obtain ⟨hC₄0, hC₄⟩ := contact_mass_bounds h hR0 hK (hk R hR) (n := 2) (by decide)
  rw [hμ] at hC₂
  have hρ0 : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 := by positivity
  have hσ0 : 0 ≤ alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R /
      (12 * runningCoupling ε g lam R) := by have := h.coupling_pos; positivity
  have hρcoef : alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R ^ 2 / 2 ≤ 2 * B ^ 2 := by
    have hay := mul_le_mul hα2 hy2 hy0 (by norm_num : (0 : ℝ) ≤ 2)
    have hcb : scaledChi ε g lam R ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hc0 hcB 2
    have hp := mul_le_mul hay hcb (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 2 * 2)
    linarith only [hp]
  have hσcoef : alphaExp ε * runningMass ε g lam R * scaledChi ε g lam R / 12 ≤ 12 * B ^ 2 := by
    have hay := mul_le_mul hα2 hy2 hy0 (by norm_num : (0 : ℝ) ≤ 2)
    have hp := mul_le_mul hay hcB hc0 (by norm_num : (0 : ℝ) ≤ 2 * 2)
    have hBB := le_mul_of_one_le_right hB0 hB
    nlinarith only [hp, hBB, hB0]
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [hρ]
    exact mul_nonneg hρ0 hC₂0
  · rw [hρ]
    exact (mul_le_mul hρcoef hC₂ hC₂0 (by positivity)).trans_eq (by ring)
  · rw [hσ]
    exact mul_nonneg hσ0 hC₄0
  · rw [hσ]
    rw [← div_div]
    refine (mul_le_mul (div_le_div_of_nonneg_right hσcoef h.coupling_pos.le) hC₄ hC₄0
      (by have := h.coupling_pos; positivity)).trans_eq ?_
    ring

end Phi44Eps.Proofs
