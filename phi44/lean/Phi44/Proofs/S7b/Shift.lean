module

public import Phi44.Statements.S7b.TransportedFormVariation
public import Phi44.Statements.S7b.ColumnContraction
public import Phi44.Statements.S7b.ConditionalLawBounds
public import Phi44.Statements.S7b.TransferBounds
public import Phi44.Statements.S7b.MixtureCoercivity
public import Phi44.Statements.S7.Coercivity
public import Phi44.Statements.S7.BoundsAtEveryField
public import Phi44.Statements.S7.WeightedLaplacianBound
public import Phi44.Statements.S7.WeightRenewal
import Phi44.Proofs.S7b.Shift.Coercive
import Phi44.Proofs.S7b.Shift.FormFinal
import Phi44.Proofs.S7b.Shift.Iteration
import Phi44.Proofs.S7b.Shift.LinkOld
import Phi44.Proofs.S7b.Shift.LinkPrep
import Phi44.Proofs.S7b.Shift.ModeExistence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.ClearExcept

/-! Proposition 7.14 (p.shift, paper lines 1551–1643). -/

public section

open MeasureTheory Filter
open scoped ContDiff Matrix ENNReal Topology

namespace Phi44.Proofs

private theorem shift_near_zero_pos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x :=
  self_mem_nhdsWithin

private theorem shift_near_zero_le {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), x ≤ a :=
  (eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds ha)).mono fun _ h => le_of_lt h

private theorem shift_large_nat (a : ℝ) : ∀ᶠ b : ℕ in atTop, a ≤ (b : ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)

private theorem shift_error_const_nonneg {b : ℕ} {a s C V D Cinv : ℝ}
    (ha : 0 < a / (b : ℝ)) (hs : a / (b : ℝ) < s) (ha' : 0 < a)
    (hV : 0 ≤ V) (_hD : 0 ≤ D) (hI : 0 ≤ Cinv) :
    0 ≤ shiftErrorConst b a s C V D Cinv := by
  have h₁ := (coerciveExpMass_pos (half_pos ha)).le
  have h₂ := (coerciveExpMass_pos (sub_pos.mpr hs)).le
  have h₃ := (coerciveExpMass_pos (half_pos ha')).le
  unfold shiftErrorConst
  positivity

private theorem shift_env_rate {N : ℕ} [NeZero N] {r t : ℝ} (h : r ≤ t)
    (xs : Fin 2 → TorusSite N) : env t 1 xs ≤ env r 1 xs := by
  unfold env
  apply Finset.sum_le_sum
  intro u _
  simp only [Pi.one_apply, one_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h)
    (Finset.sum_nonneg fun _ _ => coercive_dist_nonneg _ _))

theorem transportedFormVariation_of (h1 : TransportedForm.FreshDifference.Stmt)
    (h2 : ModeShift.Stmt) (h3 : ColumnContraction.Stmt) (h4 : ConditionalLawBounds.Stmt)
    (h5 : TransferBounds.Stmt) (h6 : CoercivityWithMultiplier.Stmt)
    (h7 : BoundsAtEveryField.Stmt) (h8 : BoundsAtEveryField.deltaw.Stmt)
    (h9 : WeightRenewal.Stmt) (h10 : MixtureCoercivity.Stmt) (_h11 : GibbsLaw.ExpMoments.Stmt)
    (h12 : HSInverse.OfClassical.Stmt) (h13 : TransportedForm.Regular.Stmt) :
    TransportedFormVariation.Stmt := by
  obtain ⟨_, _, V, hV, h6⟩ := h6
  obtain ⟨c, hc, h7⟩ := h7
  obtain ⟨cMix, hcMix, h10⟩ := h10
  obtain ⟨c₀, hc₀, h1, h3, h4, h5, h6, h10⟩ :=
    (shift_near_zero_pos.and (h1.and (h3.and (h4.and (h5.and (h6.and h10)))))).exists
  unfold TransportedFormVariation.Stmt
  filter_upwards [shift_near_zero_pos, h1, h3, h4, h5, h6, h7, h9, h10] with ϱ hϱ h1 h3 h4 h5 h6 h7 h9 h10
  filter_upwards [shift_near_zero_pos, h1, h3, h4, h5, h6, h7, h9, h10] with κ hκ h1 h3 h4 h5 h6 h7 h9 h10
  filter_upwards [shift_near_zero_pos, h1, h3, h4, h5, h6, h7, h9, h10] with δ hδ h1 h3 h4 h5 h6 h7 h9 h10
  filter_upwards [h1, h3, h4, h5, h6, h7, h9, h10] with Λ h1 h3 h4 h5 h6 h7 h9 h10
  obtain ⟨ζ, hζ, h3, h4, h5, h6, h10⟩ :=
    (shift_near_zero_pos.and (h3.and (h4.and (h5.and (h6.and h10))))).exists
  have hsmallRate : ∀ᶠ s in 𝓝[>] (0 : ℝ), s < ϱ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hϱ)
  filter_upwards [shift_near_zero_pos, hsmallRate, h1, h4, h5, h7, h10] with s hs hsϱ h1 h4 h5 h7 h10
  obtain ⟨C4, hC4, h4⟩ := h4
  obtain ⟨C5, hC5, h5⟩ := h5
  obtain ⟨C0, hC0, h7⟩ := h7
  obtain ⟨C9, hC9, h9⟩ := h9 s ⟨hs, hsϱ⟩
  let C := max 1 C4
  have hC : 1 ≤ C := le_max_left _ _
  let M := Real.exp (4 * c₀) * coerciveExpMass (c₀ / 2)
  have hM : 0 < M := mul_pos (Real.exp_pos _) (coerciveExpMass_pos (half_pos hc₀))
  let E := 2 * Real.exp C
  have hE : 0 < E := by unfold E; positivity
  intro r hr
  let t := min r (min (ϱ / 64) (c₀ / 48))
  have ht : 0 < t := lt_min hr.1 (lt_min (by positivity) (by positivity))
  have htr : t ≤ r := min_le_left _ _
  have htϱ : t ≤ ϱ / 64 := (min_le_right _ _).trans (min_le_left _ _)
  have htc₀ : t ≤ c₀ / 48 := (min_le_right _ _).trans (min_le_right _ _)
  have ht24 : t ≤ c₀ / 24 := htc₀.trans (by linarith only [hc₀])
  obtain ⟨C3, hC3, h3⟩ := h3 2 (Or.inl rfl) t ht (by norm_num; linarith only [htϱ]) C hC
  have hpow : ∀ᶠ b : ℕ in atTop, (b : ℝ) ^ (-ζ) ≤ (1 / 4) / (C * M) := by
    have hh : ∀ᶠ x in 𝓝 (0 : ℝ), x < (1 / 4) / (C * M) := Iio_mem_nhds (by positivity)
    exact (((tendsto_rpow_neg_atTop hζ).comp tendsto_natCast_atTop_atTop).eventually hh).mono
      (fun _ h => h.le)
  filter_upwards [eventually_ge_atTop 3, shift_large_nat (c₀ / s + 1),
    shift_large_nat (c₀ / (4 * t)), shift_large_nat (4 * E * C3), hpow,
    h1 r hr t ht htr htϱ ht24, h3, h4, h5, h6 s ⟨hs, hsϱ⟩, h9, h10]
    with b hb hbs hbt hbC hpow h1 h3 h4 h5 h6 h9 h10
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  let := (show NeZero b from ⟨by omega⟩)
  by_cases hbo : Odd b
  · have hbs' : c₀ / (b : ℝ) < s := by
      apply (div_lt_iff₀ hb').mpr
      have hh := mul_le_mul_of_nonneg_right hbs hs.le
      have hh' : c₀ / s * s = c₀ := div_mul_cancel₀ _ hs.ne'
      linarith only [hh, hh', hs]
    have hbt' : c₀ / (b : ℝ) / 4 ≤ t := by
      have hh := (div_le_iff₀ (show 0 < 4 * t by positivity)).mp hbt
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      exact (div_le_iff₀ hb').mpr (by nlinarith only [hh])
    have hsmall : (C * (b : ℝ) ^ (-ζ)) * M ≤ 1 / 4 := by
      have hh := (le_div_iff₀ (show 0 < C * M by positivity)).mp hpow
      nlinarith only [hh]
    let Cinv := C5 * (b : ℝ) ^ 2
    let D := C9 * (b : ℝ) ^ 4
    let Cerror := shiftErrorConst b c₀ s C V D Cinv
    have hD : 0 ≤ D := by unfold D; positivity
    have hCinv : 0 ≤ Cinv := by unfold Cinv; positivity
    have hCerror : 0 ≤ Cerror := shift_error_const_nonneg (div_pos hc₀ hb') hbs' hc₀ hV.le hD hCinv
    obtain ⟨θmax, hθmax, εmax, hεmax, h9⟩ := h9
    filter_upwards [shift_near_zero_pos, shift_near_zero_le hθmax.1, h1, h3, h7 b hb hbo]
      with θ hθ hθle h1 h3 h7
    have hθI : θ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hθ, hθle.trans hθmax.2⟩
    filter_upwards [h1, h7] with Λ' h1 h7
    filter_upwards [h1, h7] with ς h1 h7
    have hepsAbsorb : 0 < (b : ℝ) ^ 2 / (4 * (Cerror + 1)) := by positivity
    filter_upwards [shift_near_zero_pos, shift_near_zero_le hεmax, shift_near_zero_le hepsAbsorb,
      h1, h3, h4, h5, h6, h10] with ε₀ hε₀ hεmax' hεabs h1 h3 h4 h5 h6 h10
    obtain ⟨Cf, hCf, h1⟩ := h1
    obtain ⟨_, _, h7, _⟩ := h7
    intro Cbar hCbar
    let B := (2 * Cf * Cbar) * ((b : ℝ) ^ 2)⁻¹
    have hB : 0 ≤ B := by unfold B; positivity
    obtain ⟨Cfinal, hCfinal, hfinal⟩ := shift_final_form h8 ht hϱ (mul_pos hκ hδ) hδ.le hc hC0.le hB
    refine ⟨Cfinal, hCfinal, ?_⟩
    intro _ _ N _ hN m n hnm ε H hε Htop Hstep W hw hwNext J Q hJ hQ hQbound hQder a ha haBase
    let K : AdmConstants := ⟨ϱ, s, κ * δ, δ, Λ, Λ', ς, θ⟩
    have hEven (d : ℕ) : Even (chainSide b N d) := by
      rw [chainSide_eq]
      exact hN.mul_left _
    have hεnon : 0 ≤ ε := Htop.1.1.le
    let c' := cMix * ((b : ℝ) ^ 2)⁻¹
    have hc' : 0 < c' := by unfold c'; positivity
    have hMix (d : ℕ) (V₁ : TorusField (b * chainSide b N d) → ℝ)
        (hV₁ : IsMixture K b (m - (d + 1)) (b * chainSide b N d) ε₀ V₁) :
        HasBoundedHigherDerivs V₁ ∧
          ∀ z' : TorusField (chainSide b N d), HessianGE c' (conditionalPotential b V₁ z') := by
      obtain ⟨hsmooth, hcoer⟩ := h10 θ hθI Λ' ς hbo (chainSide b N d) (hEven d)
        (m - (d + 1)) V₁ hV₁
      exact ⟨hsmooth, fun z' => shift_mixture_hessianGE hcMix hc₀.le hζ.le hsmooth hcoer z'⟩
    have hConv (d : ℕ) (hd : d < n) :
        HasBoundedHigherDerivs (H (d + 1)) ∧ ∀ p : TorusField (chainSide b N d),
          HessianGE c' (conditionalPotential b (H (d + 1)) p) :=
      hMix d _ (shift_mixture_self hε (Hstep d hd).1)
    have hReg := h13 b N n H J Q c' hc' hConv hJ hQ
    have hQcont (d : ℕ) (hd : d ≤ n) (x y : TorusSite (chainSide b N d)) :
        ContDiff ℝ 1 fun φ => Q d φ x y := by
      obtain ⟨_, _, hh⟩ := hReg.2.1 d hd
      exact (hh x y).1
    have hMode (d : ℕ) (hd : d < n) (p : TorusField (chainSide b N d)) :
        ∃ q, IsMode b (H (d + 1)) p q :=
      shift_minimizer hc' ((shift_conditional_bounded (hConv d hd).1 p).contDiff.of_le (by simp))
        ((hConv d hd).2 p)
    have hFresh (d : ℕ) (hd : d < n)
        (p z' : TorusField (chainSide b N d)) (q : TorusField (b * chainSide b N d))
        (hq : IsMode b (H (d + 1)) p q) :=
      h1 hbo (chainSide b N d) (hEven d) (m - (d + 1)) ε (H (d + 1)) hε (Hstep d hd).1
        p q (W (d + 1) q) hq (hw (d + 1) (by omega) q).1 (hw (d + 1) (by omega) q).2
        Cbar (Q (d + 1)) hCbar (hQcont (d + 1) (by omega)) (hQbound (d + 1) (by omega))
        (hQder (d + 1) (by omega)) z' (J d z') (fun φ => J d (p + z') (q + φ)) (hJ d hd z')
        ((h2 K b (chainSide b N d) (m - (d + 1)) ε (H (d + 1))
          (Hstep d hd).1 (Hstep d hd).2.1 p q hq).2.2.2.2 z' |>.2 _ (hJ d hd (p + z')))
    refine ⟨fun d hd p q hq => (hFresh d hd p 0 q hq).2.2.1, ?_⟩
    have hEps : ε * Cerror ≤ (b : ℝ) ^ 2 / 4 := by
      have hh := (le_div_iff₀ (show 0 < 4 * (Cerror + 1) by positivity)).mp (hε.trans hεabs)
      nlinarith only [hh, hεnon]
    have hLarge : E * (C3 * (b : ℝ)) ≤ (b : ℝ) ^ 2 / 4 := by
      nlinarith only [mul_le_mul_of_nonneg_right hbC hb'.le]
    have hBclose : ((b : ℝ) ^ 2)⁻¹ * (Cf * Cbar + B * ((b : ℝ) ^ 2 / 2)) = B := by
      unfold B
      field_simp
      ring
    have hAll := shift_bound_of_step (W := W) (r := t) hB hQ
    have hFinalBound : ∀ d ≤ n, ∀ φ z x y, |Q d (φ + z) x y - Q d z x y| ≤
        B * envGrowth t (fun u => √(W d φ u)) ![x, y] z := by
      apply hAll
      intro d hd ih p z' y z
      clear * - d hd ih p z' y z hMode H Hstep W hw hwNext J Q hJ hQ hQcont h13
        hConv hMix hFresh h2 K h4 h5 h6 h7 h9 h3 h12 hbo hEven hε hεnon hε₀ hεmax' hθ hθle hθI
        hC hC3 hV hbs' hbt' htc₀ hc₀ hc' hB hsmall hD hCinv hCerror Cerror
        Cinv D hζ hC0 hc htr hr hb' hBclose hEps hLarge C3 C4 C C9 V
      obtain ⟨q, hq⟩ := hMode d hd p
      let S := hessian (H (d + 1)) 0
      let Δ := hessian (H (d + 1)) q - S
      let w := W (d + 1) q
      let wbar := capacityWeight b ϱ δ Δ w
      let v := columnMatrix b S Δ
      let V₁ := shiftedEnergy (H (d + 1)) q 1 1
      let J₁ := fun φ => J d (p + z') (q + φ)
      let F := fun φ => Q (d + 1) (q + φ) - Q (d + 1) φ
      let μ := conditionalLaw b V₁ z'
      have hStep := (Hstep d hd).1
      have hH := hStep.1.2.1
      have hS := shift_hessian_symm hH.1 (0 : TorusField (b * chainSide b N d))
      have hSconv := shift_hessian_convolution hH
      have hΔ := (shift_hessian_symm hH.1 q).sub hS
      have hw₁ : IsWeight w := (hw (d + 1) (by omega) q).1
      have hcurv : CurvatureBounds (κ * δ) δ Λ ϱ Δ w := (hw (d + 1) (by omega) q).2.1
      obtain ⟨ν, tm, htm, hbase⟩ := hStep.2
      have htm' : tm ∈ Set.Ioc (0 : ℝ) (θ / (b : ℝ) ^ 2) := ⟨hbase.2.1.1, htm⟩
      have htm₁ : tm ∈ Set.Ioc (0 : ℝ) 1 := ⟨htm'.1, hbase.2.1.2.trans (hθI.2.trans (by norm_num))⟩
      have hbase₀ (i j) : |S i j - (refCov b (m - (d + 1)) (b * chainSide b N d) ν tm)⁻¹ i j| ≤
          ε₀ * env s 1 ![i, j] :=
        (hbase.2.2.1 i j).trans (mul_le_mul_of_nonneg_right hε
          (Finset.sum_nonneg fun u _ => mul_nonneg zero_le_one (Real.exp_nonneg _)))
      have hbase₁ (i j) : |S i j - (refCov b (m - (d + 1)) (b * chainSide b N d) ν tm)⁻¹ i j| ≤
          ε₀ * env t 1 ![i, j] :=
        (hbase₀ i j).trans (mul_le_mul_of_nonneg_left
          (shift_env_rate (htr.trans hr.2) ![i, j]) hε₀.le)
      have hRenew := h9 θ ⟨hθ, hθle⟩ ε₀ ⟨hε₀, hεmax'⟩ hbo
        (chainSide b N d) (hEven d) (m - (d + 1)) ν hbase.1 tm htm'
        S hS hSconv hbase₀ Δ w hΔ hw₁ hcurv
      have hblock (j : TorusSite (chainSide b N d)) :
          (∑ i ∈ Finset.univ.filter (inBlock b j), w i) ≤ D * wbar j := by
        have hh := mul_le_mul_of_nonneg_left (hRenew.2.2.2.2.2.1 j) (pow_nonneg hb'.le 4)
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb'.ne'), one_mul] at hh
        exact hh.trans_eq (by unfold D wbar; ring)
      have hvunit := (Matrix.isUnit_iff_isUnit_det _).mp hRenew.2.1.isUnit
      have hcol := (h6 hbo (chainSide b N d) (hEven d) (m - (d + 1)) ν hbase.1 tm htm₁
        S hS hSconv hbase₀ Δ w hΔ hw₁ hcurv).2
      have hvnorm (i j) : |v i j| ≤ V * shiftKernel (c₀ / b) i (scaleSite b j) := by
        have hbo' : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
        have hR := Real.one_le_rpow hbo' hζ.le
        have hcol' := (hcol j).2.2 i
        have he : Real.exp (c₀ * torusDist i (scaleSite b j) / b) * |v i j| ≤ V :=
          (le_mul_of_one_le_left (mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)) hR).trans hcol'
        unfold shiftKernel
        rw [show -(c₀ / (b : ℝ)) * torusDist i (scaleSite b j) =
          -(c₀ * torusDist i (scaleSite b j) / b) by ring, Real.exp_neg, ← div_eq_mul_inv]
        exact (le_div_iff₀ (Real.exp_pos _)).mpr (by rwa [mul_comm])
      have hMode₁ := h2 K b (chainSide b N d) (m - (d + 1)) ε (H (d + 1))
        hStep (Hstep d hd).2.1 p q hq
      have hShift := hMode₁.2.2.2.2 z'
      have hJ₁ : IsTransfer b V₁ z' J₁ := hShift.2 _ (hJ d hd (p + z'))
      have hM₁ := hMode₁.2.2.1 1 1 (by norm_num) le_rfl
      have hMV : IsMixture K b (m - (d + 1)) (b * chainSide b N d) ε₀ V₁ :=
        shift_mixture_mono hε hM₁.1
      have hL := h4 θ hθI Λ' ς hbo (chainSide b N d) (hEven d) (m - (d + 1)) V₁ hMV z'
      have hInv := (h5 θ hθI Λ' ς hbo (chainSide b N d) (hEven d) (m - (d + 1))
        V₁ hMV z').2.2 1 (Or.inl rfl) 4 (by norm_num)
      let zbar := fun i => ∫ φ, φ i ∂μ
      have hKer (i : TorusSite (b * chainSide b N d)) (j : TorusSite (chainSide b N d)) :
          Real.exp (-c₀ * torusDist i (scaleSite b j) / b) =
            shiftKernel (c₀ / b) i (scaleSite b j) := by unfold shiftKernel; congr 1; ring
      have hMean (i) : |zbar i| ≤ C * (1 + (b : ℝ) ^ (-ζ) *
          ∑ y, Real.exp (-c₀ * torusDist i (scaleSite b y) / b) * |z' y|) := by
        have hh := hL.2.2.2.2.2 hM₁.2 i
        have hp : 0 ≤ (b : ℝ) ^ (-ζ) *
            ∑ y, Real.exp (-c₀ * torusDist i (scaleSite b y) / b) * |z' y| := by positivity
        have hcC : C4 ≤ C := le_max_right _ _
        exact hh.trans (by nlinarith only [hC, mul_le_mul_of_nonneg_right hcC hp])
      have hMean' (i) : |zbar i| ≤ C + (C * (b : ℝ) ^ (-ζ)) *
          ∑ y, shiftKernel (c₀ / b) i (scaleSite b y) * |z' y| := by
        simpa only [hKer, mul_add, mul_one, ← mul_assoc] using hMean i
      have hMgf (i) (u : ℝ) :
          Integrable (fun φ => Real.exp (u * (φ i - zbar i))) μ ∧
          (∫ φ, Real.exp (u * (φ i - zbar i)) ∂μ) ≤ Real.exp (C * u ^ 2) := by
        have hh := hL.2.2.2.2.1 i u
        exact ⟨hh.1, hh.2.trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_right 1 C4) (sq_nonneg _)))⟩
      have hcontract (f : (Fin 2 → TorusSite (b * chainSide b N d)) → ℝ)
          (hf : ∀ xs, |f xs| ≤ envGrowth t (fun u => √(w u)) xs zbar) (ys : Fin 2 → TorusSite (chainSide b N d)) :
          |contract (fun _ => v) f ys| ≤ C3 * (b : ℝ) * envGrowth (4 * t) (fun u => √(wbar u)) ys z' :=
        ((h3 hbo (chainSide b N d) (hEven d) (m - (d + 1)) ν hbase.1 tm htm'
          S hS hSconv hbase₁ Δ w hΔ hw₁ hcurv z' zbar hMean).2.2 f).2.2 rfl hf ys
      have hThird (φ) : ∀ xs, |derivEntry 3 (H (d + 1)) φ xs| ≤ ε * env s 1 xs :=
        (h7 (b * chainSide b N d) ((hEven d).mul_left b) (m - (d + 1)) ε (H (d + 1))
          hStep.1 ν hbase.1 tm hbase.2.1 ε hεnon hbase.2.2.1 φ).2.2.2.2.1
      have hcv := hMix d V₁ hMV
      have hOld := shift_old_at_mode hbo h12 hH.1 hq z' hc₀ hbs' hbt' htc₀ hc' hεnon hV.le hD hCinv
        (mul_nonneg hC3.le hb'.le) hB (by positivity) hsmall hThird w (fun x => (hw₁ x).1) wbar hblock
        J₁ hJ₁ v rfl hvunit hvnorm F _ rfl μ rfl zbar
        ((shift_conditional_bounded hcv.1 z').hasPolyHigherDerivs) (hcv.2 z')
        (fun i j => (((hQcont (d + 1) (by omega) i j).continuous.comp
          (continuous_const.add continuous_id)).sub ((hQcont (d + 1) (by omega) i j).continuous)).aestronglyMeasurable)
        (ih q) hMean' hMgf hInv hcontract y z
      have hFr := (hFresh d hd p z' q hq).2.2.2 y z
      have hwBar := hwNext d hd p q hq
      have hh := shift_old_fresh hQ h13 hc' hConv hJ hd p z' q hShift.1 y z hFr.1
      rw [hh, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((b : ℝ) ^ 2)⁻¹)]
      have henv : 0 ≤ envGrowth t (fun u => √(wbar u)) ![y, z] z' := by unfold envGrowth; positivity
      have hSum := (abs_add_le ..).trans (add_le_add hOld hFr.2.2)
      rw [hwBar]
      refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans ?_
      rw [← add_mul, ← mul_assoc]
      calc
        _ ≤ (((b : ℝ) ^ 2)⁻¹ * (Cf * Cbar + B * ((b : ℝ) ^ 2 / 2))) *
            envGrowth t (fun u => √(wbar u)) ![y, z] z' := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) henv
          rw [add_comm (B * _)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (by linarith only [hEps, hLarge]) hB)
        _ = _ := by rw [hBclose]
    obtain ⟨ν, hν, tm, htm, haBase⟩ := haBase
    intro φ
    exact hfinal N (W 0 φ) (hw 0 (Nat.zero_le n) φ).1 a tm ha htm.1.le
      (hessian (H 0) φ) (hessian (H 0) 0) (Q 0 φ - Q 0 0)
      (hw 0 (Nat.zero_le n) φ).2.1
      (h7 N hN m ε (H 0) Htop ν hν tm htm a ha haBase φ).1
      (h7 N hN m ε (H 0) Htop ν hν tm htm a ha haBase 0).1
      (fun x y => by simpa only [add_zero, Matrix.sub_apply] using hFinalBound 0 (Nat.zero_le n) φ 0 x y)
  · filter_upwards [] with θ
    filter_upwards [] with Λ'
    filter_upwards [] with ς
    filter_upwards [] with ε₀
    intro Cbar hCbar
    refine ⟨1, zero_lt_one, ?_⟩
    intro _ h
    exact (hbo h).elim

end Phi44.Proofs
