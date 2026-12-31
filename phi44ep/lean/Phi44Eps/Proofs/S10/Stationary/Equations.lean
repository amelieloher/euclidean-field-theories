module

public import Phi44Eps.Proofs.S10.Stationary.Critical
import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.Stationary.Derivative
import Phi44Eps.Proofs.S10.Stationary.Heat
import Phi44Eps.Proofs.S10.Stationary.Sums
import Phi44Eps.Proofs.S10.Stationary.Weights
import Phi44Eps.Proofs.S7.Loops.Proof
import Phi44Eps.Proofs.S7.Norms.Majorants
import Phi44Eps.Proofs.S7.Norms.Pairing
import Phi44Eps.Proofs.S7.Running.Proof
import Phi44Eps.Proofs.S7.Scaled.Flow
import Phi44Eps.Proofs.S8.Cutoff.ExpMoment

/-!
# The stationary equations

Paper `paper/phi44eps.tex`, lines 3389 and 3542: "For a critical law we integrate (e.flow.y) and (e.flow.dot), for smooth functions `f`, from `R` to `eR`. As `R → ∞`, the left sides tend to zero." Here the mean value
theorem on `[R,eR]` replaces the integral. The equations are those of Section 7: `runningEquations` for `y_R`, and `scaledFlow` for the weights of `P_R` and `μ_{n,R}`.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal Topology

namespace Phi44Eps.Proofs.FixedStationary

open NormFlow

variable {ε lam : ℝ}

/-- If the integrals and the terms of e.flow.dot converge, the limit of the derivative is zero. -/
private theorem stationary_of {X : Type} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E D : ℝ → X → ℝ} {p : X → V} {a : X → ℝ} (ha : ∀ x, ‖p x‖ ≤ a x) {F : V → ℝ}
    (hF : IsPolynomialC1 F) (hd : ∀ᶠ R : ℝ in atTop, 0 < R ∧ (∃ c > 0, LipFamily R (fun x => Real.exp (c * a x)) E) ∧ ∀ x, HasDerivAt (fun r => E r x) (R⁻¹ * D R x) R) {A B C : ℝ}
    (h1 : SumConv (fun R x => E R x * F (R⁻¹ • p x)) A) (h2 : SumConv (fun R x => D R x * F (R⁻¹ • p x)) B)
    (h3 : SumConv (fun R x => E R x * fderiv ℝ F (R⁻¹ • p x) (R⁻¹ • p x)) C) : B - C = 0 := by
  refine limit_eq_zero (hd.mono fun R h => ?_) h1.2 (h2.2.sub h3.2)
  obtain ⟨hR, ⟨c, hc, hl⟩, hd⟩ := h
  exact (hasDerivAt_scaled ha hc hR hl hd hF).2.2.2

section Test

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : V → ℝ}

private theorem growth_of (hF : IsPolynomialC1 F) : PolyGrowth F := by
  obtain ⟨-, A, p, h⟩ := hF
  exact ⟨A, p, fun z => (le_add_of_nonneg_right (norm_nonneg _)).trans (h z)⟩

private theorem continuous_radial (hF : IsPolynomialC1 F) : Continuous fun z => fderiv ℝ F z z := (hF.1.continuous_fderiv one_ne_zero).clm_apply continuous_id

private theorem growth_radial (hF : IsPolynomialC1 F) : PolyGrowth fun z => fderiv ℝ F z z := by
  obtain ⟨-, A, p, h⟩ := hF
  refine ⟨A, p + 1, fun z => ((fderiv ℝ F z).le_opNorm z).trans ?_⟩
  have h1 : ‖fderiv ℝ F z‖ ≤ A * (1 + ‖z‖) ^ p := (le_add_of_nonneg_left (abs_nonneg _)).trans (h z)
  rw [pow_succ, ← mul_assoc]
  exact mul_le_mul h1 (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) ((norm_nonneg _).trans h1)

end Test

/-! ### The numbers -/

/-- `χ̄_R → χ̄_*`. -/
private theorem chi_limit (h : Converges ε lam) : Tendsto (scaledChi ε 1 lam) atTop (𝓝 (fixedMass ε / cutMass ε 1)) := by
  have h0 : cutMass ε 1 ≠ 0 := (Cutoff.cutMass_pos h.param.1 (h.param.2.1.trans (by norm_num)) one_pos).ne'
  refine (h.mass.div_const (cutMass ε 1)).congr fun R => ?_
  rw [runningMass_eq_mul_scaledChi, mul_div_cancel_left₀ _ h0]

/-- `ρ_R → ρ_*`. -/
private theorem loop_limit (h : Converges ε lam) : Tendsto (massLoop ε 1 lam) atTop (𝓝 (fixedLoop ε)) := by
  have e : ∫ _, (1 : ℝ) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2) = ∫ z, spaceHeatKernel 1 (z 2 - z 3) ∂(fixedShape ε 2 : Measure (Fin 4 → Space)) :=
    (integral_configTrace (m := 2) _ continuous_const).trans (integral_congr_ae (Eventually.of_forall fun z => mul_one _))
  have h0 : Tendsto (fun R => shapeMass (contactShape R (shapeWeight ε 1 lam R) : (Fin 2 → Site) → ℝ)) atTop
      (𝓝 (∫ z, spaceHeatKernel 1 (z 2 - z 3) ∂(fixedShape ε 2 : Measure (Fin 4 → Space)))) := by
    rw [← e]
    exact (contact_sumConv (n := 1) h le_rfl (F := fun _ => 1) continuous_const (.of_bounded (B := 1) (by simp))).2.congr fun R => tsum_congr fun x => mul_one _
  refine ((((h.mass.const_mul (alphaExp ε)).mul ((chi_limit h).pow 2)).div_const 2).mul h0).congr' (h.good.mono fun R hR => ?_)
  exact ((loopMasses ε 1 lam R h.param hR.2.1 hR.2.2.chi_lt_top).2.1).symm

/-- **The equation of `y_*`.** -/
theorem mass_stationary (h : Converges ε lam) : alphaExp ε * fixedMass ε * (fixedMass ε - 1) - fixedLoop ε * fixedMass ε = 0 :=
  limit_eq_zero (h.good.mono fun R hR => (runningEquations ε 1 lam R h.param hR.2.1 hR.2.2.chi_lt_top).2.2.2.2.2.1) h.mass
    (((h.mass.const_mul (alphaExp ε)).mul (h.mass.sub_const 1)).sub ((loop_limit h).mul h.mass))

/-! ### The equation of the profile -/

private def pairSites : Site ≃ PinnedFamily Site (2 * 1) where
  toFun z := ⟨(![0, z] : Fin 2 → Site), fun i hi => by
    rw [show i = (0 : Fin 2) from Fin.ext hi]
    rfl⟩
  invFun x := x.1 (1 : Fin 2)
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    change Fin 2 at i
    fin_cases i
    · exact (x.2 (0 : Fin 2) rfl).symm
    · rfl

/-- The weights of `Ṗ_R` (Lemma 7.3). -/
private noncomputable def profileDot (ε lam R : ℝ) (x : Site) : ℝ :=
  alphaExp ε * runningMass ε 1 lam R * (siteConv (jumpWeight ε 1 lam R) (profileWeight ε 1 lam R) x - profileWeight ε 1 lam R x) + profileDefect ε 1 lam R x

/-- **The equation of `P_*`.** -/
theorem profile_stationary (h : Converges ε lam) {f : Space → ℝ} (hf : IsPolynomialC1 f) :
    alphaExp ε * fixedMass ε * ((∫ z, f z ∂((fixedProfile ε).conv heatLaw).conv (fixedProfile ε)) - ∫ z, f z ∂fixedProfile ε) + fixedLoop ε * (∫ z, f z ∂fixedProfile ε) -
      alphaExp ε * fixedMass ε * (fixedMass ε / cutMass ε 1) ^ 2 / 2 * (∫ z, f (z 1 - z 0) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2)) -
      ∫ z, fderiv ℝ f z z ∂fixedProfile ε = 0 := by
  have hc := hf.1.continuous
  have hg := growth_of hf
  have h0 : ∀ᶠ R : ℝ in atTop, ∀ x, 0 ≤ profileWeight ε 1 lam R x := h.good.mono fun R hR => hR.2.2.profile.1
  have hP : PolyConv atTop (fun R => law (profileWeight ε 1 lam R) (scaledSite R)) (fixedProfile ε) := h.profile
  have s1 := SumConv.law hP h0 hc hg
  have s2 := SumConv.law (w := fun R => siteConv (jumpWeight ε 1 lam R) (profileWeight ε 1 lam R)) (p := scaledSite)
    (((h.profile.conv heat_polyConv).conv h.profile).congr (h.good.mono fun R hR => doubleLaw_eq hR.2.2)) (h.good.mono fun R hR => doubleWeight_nonneg hR.2.2) hc hg
  have s3 := (contact_sumConv (n := 1) h le_rfl (F := fun z : Fin 2 → Space => f (z 1 - z 0)) (hc.comp (by fun_prop)) (hg.comp (B := 2) (q := 1) fun z => by
    refine (norm_sub_le _ _).trans ?_
    rw [pow_one]
    linarith [norm_le_pi_norm z 0, norm_le_pi_norm z 1])).comp_equiv pairSites
  replace s3 : SumConv (fun R (x : Site) => contactShape R (shapeWeight ε 1 lam R) (![0, x] : Fin 2 → Site) * f (scaledSite R x))
      (∫ z, f (z 1 - z 0) ∂configTrace (spaceHeatKernel 1) (m := 2) (fixedShape ε 2)) := by
    refine s3.congr fun R x => ?_
    have e : scaledSite R x = scaledSite R x - scaledSite R 0 := by rw [← LatticeOps.scaledSite_sub, sub_zero]
    rw [e]
    rfl
  have s4 := SumConv.law hP h0 (continuous_radial hf) (growth_radial hf)
  have hρ := loop_limit h
  have hy := h.mass.const_mul (alphaExp ε)
  have s5 := ((s2.sub s1).mul hy).add ((s1.mul hρ).sub (s3.mul ((hy.mul ((chi_limit h).pow 2)).div_const 2)))
  have s6 : SumConv (fun R x => profileDot ε lam R x * f (scaledSite R x)) _ := s5.congr fun R x => by
    unfold profileDot profileDefect
    ring
  have h1 := stationary_of (p := siteToSpace) (a := siteNorm) (fun x => le_rfl) hf
    (h.good.mono fun R hR => ⟨hR.2.1, profile_lipFamily h.param hR.2.1 hR.2.2.chi_lt_top, (scaledFlow ε 1 lam R h.param hR.2.1 hR.2.2.chi_lt_top).2.1⟩) s1 s6 s4
  rw [← h1]
  ring

/-! ### The equation of the shapes -/

/-- The weights of `μ̇_{n,R}` (Lemma 7.3). -/
private noncomputable def shapeDot (ε lam : ℝ) (n : ℕ) (R : ℝ) (x : Fin (2 * n) → Site) : ℝ :=
  jumpGenerator ε 1 lam R (shapeWeight ε 1 lam R) x - (3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * massLoop ε 1 lam R) * shapeWeight ε 1 lam R x +
    alphaExp ε * runningMass ε 1 lam R * scaledChi ε 1 lam R / 2 *
      (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3, joinShape R B (shapeWeight ε 1 lam R) (shapeWeight ε 1 lam R) x - contactShape R (shapeWeight ε 1 lam R) x)

/-- **The equation of `μ_{n,*}`**, `n ≥ 2`. -/
theorem shape_stationary (h : Converges ε lam) {n : ℕ} (hn : 2 ≤ n) {f : (Fin (2 * n) → Space) → ℝ} (hf : IsPolynomialC1 f)
    (hinv : ∀ (z : Fin (2 * n) → Space) (c : Space), f (fun i => z i + c) = f z) :
    alphaExp ε * fixedMass ε * ∑ i, ((∫ z, ∫ v, f (z + Pi.single i v) ∂(fixedProfile ε).conv heatLaw ∂fixedShape ε n) - ∫ z, f z ∂fixedShape ε n) -
      (3 * ((n : ℝ) - 1) - n * alphaExp ε - 2 * n * fixedLoop ε) * (∫ z, f z ∂fixedShape ε n) +
      alphaExp ε * fixedMass ε * (fixedMass ε / cutMass ε 1) / 2 *
        (∑ B : Finset (Fin (2 * n)) with Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3,
            (∫ z, f z ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))) -
          ∫ z, f z ∂configTrace (spaceHeatKernel 1) (m := 2 * n) (fixedShape ε (n + 1))) -
      ∫ z, fderiv ℝ f z z ∂fixedShape ε n = 0 := by
  have hn1 : 1 ≤ n := by omega
  have hc := hf.1.continuous
  have hg := growth_of hf
  have h0 : ∀ᶠ R : ℝ in atTop, ∀ x : PinnedFamily Site (2 * n), 0 ≤ shapeWeight ε 1 lam R x.1 := h.good.mono fun R hR x => shapeWeight_pos h.param hR.2.1 hn1 x.1
  have hμ : PolyConv atTop (fun R => law (fun x : PinnedFamily Site (2 * n) => shapeWeight ε 1 lam R x.1) fun x => unitPoints R x.1) (fixedShape ε n) :=
    (h.shape n hn1).congr (Eventually.of_forall fun R => shapeLaw_running n)
  have s1 := SumConv.law hμ h0 hc hg
  have s2 := SumConv.sum univ fun i _ => (jump_sumConv h hn1 i hc hg hinv).sub s1
  have s3 := SumConv.sum (univ.filter fun B : Finset (Fin (2 * n)) => Odd #B ∧ 3 ≤ #B ∧ #B ≤ 2 * n - 3)
    (a := fun B R (x : PinnedFamily Site (2 * n)) => joinShape R B (shapeWeight ε 1 lam R) (shapeWeight ε 1 lam R) x.1 * f (unitPoints R x.1))
    (L := fun B => ∫ z, f z ∂measureJoin heatLaw B (fixedShape ε ((#B + 1) / 2)) (fixedShape ε (n + 1 - (#B + 1) / 2))) fun B hB => by
      obtain ⟨⟨k, hk⟩, h3, h4⟩ := (mem_filter.1 hB).2
      have h5 : #Bᶜ = 2 * n - #B := by rw [card_compl, Fintype.card_fin]
      exact join_sumConv h (by omega) (by omega) hc hg hinv
  have s4 := contact_sumConv h hn1 hc hg
  have s5 := SumConv.law hμ h0 (continuous_radial hf) (growth_radial hf)
  have hy := h.mass.const_mul (alphaExp ε)
  have s6 := ((s2.mul hy).sub (s1.mul (((loop_limit h).const_mul (2 * (n : ℝ))).const_sub (3 * ((n : ℝ) - 1) - n * alphaExp ε)))).add
    ((s3.sub s4).mul ((hy.mul (chi_limit h)).div_const 2))
  have s7 : SumConv (fun R (x : PinnedFamily Site (2 * n)) => shapeDot ε lam n R x.1 * f (unitPoints R x.1)) _ := s6.congr fun R x => by
    simp only [shapeDot, jumpGenerator, ← sub_mul, ← Finset.sum_mul]
    ring
  exact stationary_of (p := fun x : PinnedFamily Site (2 * n) => fun i => siteToSpace (x.1 i)) (a := fun x => familyNorm x.1)
    (fun x => (pi_norm_le_iff_of_nonneg (familyNorm_nonneg x.1)).2 fun i => siteNorm_le_familyNorm x.1 i) hf
    (h.good.mono fun R hR => ⟨hR.2.1, shapeWeight_lip h.param hR.2.1 hR.2.2.chi_lt_top hn1, fun x => (scaledFlow ε 1 lam R h.param hR.2.1 hR.2.2.chi_lt_top).2.2 n hn x.1⟩) s1 s7 s5

end Phi44Eps.Proofs.FixedStationary
