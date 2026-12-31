module

public import Phi44.Proofs.S12.OneLink.Dx
import Mathlib.Tactic.Linarith

/-!
# The bound on `∂_{φ'(y')} 𝒥` (Lemma 12.1, paper lines 3911–3914)

The derivative `∂_{φ'(y')}𝒥(·, y)` solves `ℋ ∂_{φ'(y')}𝒥 = ∑_z T(y', z) ∂_z 𝒥(·, y)` (`oneLink_coarse_eq`). The datum is bounded in `L⁸` by the
bound of `∂_z𝒥` (`oneLink_dx_bound`) summed over the block of `y'`, which is at distance at least `b|y - y'| - b` from `b y`;
(e.inverse) with `k = 1`, `p = 8` gives the bound.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

/-- The sum over the block of `y'` of the kernel at the site `b y`. -/
theorem oneLink_dy_block {b N' : ℕ} [NeZero b] [NeZero N'] {r : ℝ} (hr : 0 < r) (y y' : TorusSite N') :
    ∑ z : TorusSite (b * N'), blockAvg b N' y' z * Real.exp (-(r / b) * torusDist z (scaleSite b y)) ≤
      ((b : ℝ) ^ 3)⁻¹ * Real.exp r * (Real.exp 1 * coerciveExpMass (1 / b)) * Real.exp (-r * torusDist y' y) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hent : ∀ z, blockAvg b N' y' z = if inBlock b y' z then ((b : ℝ) ^ 3)⁻¹ else 0 := by
    intro z; simp [blockAvg]
  calc ∑ z : TorusSite (b * N'), blockAvg b N' y' z * Real.exp (-(r / b) * torusDist z (scaleSite b y))
      ≤ ∑ z : TorusSite (b * N'), ((b : ℝ) ^ 3)⁻¹ * Real.exp r * Real.exp (-r * torusDist y' y) *
          (if inBlock b y' z then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [hent]
        split_ifs with h
        · have hrad := coercive_block_radius y' z h
          have h1 := coercive_dist_triangle (scaleSite b y') z (scaleSite b y)
          have h2 := coercive_dist_comm (scaleSite b y') z
          have h3 := oneLink_dist_scale (b := b) y' y
          rw [mul_one]
          have e : Real.exp (-(r / b) * torusDist z (scaleSite b y)) ≤ Real.exp r * Real.exp (-r * torusDist y' y) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hrb : 0 ≤ r / b := by positivity
            have : (r / b) * (b * torusDist y' y - b) ≤ (r / b) * torusDist z (scaleSite b y) :=
              mul_le_mul_of_nonneg_left (by linarith) hrb
            have e1 : (r / b) * (b * torusDist y' y - b) = r * torusDist y' y - r := by field_simp
            nlinarith
          calc ((b : ℝ) ^ 3)⁻¹ * Real.exp (-(r / b) * torusDist z (scaleSite b y)) ≤
              ((b : ℝ) ^ 3)⁻¹ * (Real.exp r * Real.exp (-r * torusDist y' y)) :=
                mul_le_mul_of_nonneg_left e (by positivity)
            _ = _ := by ring
        · simp
    _ = ((b : ℝ) ^ 3)⁻¹ * Real.exp r * Real.exp (-r * torusDist y' y) *
          ∑ z : TorusSite (b * N'), (if inBlock b y' z then (1 : ℝ) else 0) := by rw [Finset.mul_sum]
    _ ≤ ((b : ℝ) ^ 3)⁻¹ * Real.exp r * Real.exp (-r * torusDist y' y) * (Real.exp 1 * coerciveExpMass (1 / b)) :=
        mul_le_mul_of_nonneg_left (oneLink_block_card_le y') (by positivity)
    _ = _ := by ring

/-- **The bound on `∂_{φ'(y')}𝒥` in `L⁸`.** -/
public theorem oneLink_dy_bound (b : ℕ) [NeZero b] {r C₁ : ℝ} (hr : 0 < r) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ C3 Gr : ℝ}, r ≤ c₀ → 0 ≤ C3 → 0 ≤ Gr → ContDiff ℝ ∞ V → IsLink b V Jl →
      (∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u)) →
      IsProbabilityMeasure (conditionalLaw b V φ') →
      (∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) →
      OneLinkInv V φ' C₁ c₀ →
      ∀ y : TorusSite N',
      (∀ x u : TorusSite (b * N'),
        eLpNorm (fun φ => sitePartial x (fun χ => Jl φ' χ u y) φ) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C3 * Real.exp (-(r / b) * torusDist u (scaleSite b y)) *
            Real.exp (-(r / b) * torusDist x (scaleSite b y)) * Gr)) →
      (∀ x u : TorusSite (b * N'), ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
        |sitePartial x (fun χ => Jl φ' χ u y) φ| ≤ K * Real.exp (a * ‖φ‖)) →
      ∀ y' : TorusSite N', (∀ u : TorusSite (b * N'), ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
        |sitePartial y' (fun ψ' => Jl ψ' φ u y) φ'| ≤ K * Real.exp (a * ‖φ‖)) →
      ∀ u : TorusSite (b * N'),
        eLpNorm (fun φ => sitePartial y' (fun ψ' => Jl ψ' φ u y) φ') 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C * C3 * Gr * Real.exp (-((r / 2) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-(r / 2) * torusDist y y')) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set κ : ℝ := r / b with hκdef
  have hκ : 0 < κ := by positivity
  have hm := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  have hm1 := coerciveExpMass_pos (show 0 < 1 / (b : ℝ) by positivity)
  refine ⟨C₁ * (b : ℝ) ^ 2 * coerciveExpMass (κ / 2) * (((b : ℝ) ^ 3)⁻¹ * Real.exp r *
    (Real.exp 1 * coerciveExpMass (1 / b))) + 1, by positivity,
    fun {N'} _ V φ' Jl {c₀ C3 Gr} hc₀ hC3 hGr0 hV hJ hG hprob hexp hInv y hS3 hdJ y' hdJ' u => ?_⟩
  have hc₀' : κ ≤ c₀ / b := div_le_div_of_nonneg_right hc₀ hb.le
  set law := conditionalLaw b V φ' with hlaw
  have hfin : IsFiniteMeasure law := inferInstance
  have hblk : ∀ z : TorusSite (b * N'), 0 ≤ blockAvg b N' y' z := fun z => by
    simp only [blockAvg, Matrix.of_apply]; split_ifs <;> positivity
  set F : TorusField (b * N') → (Fin 1 → TorusSite (b * N')) → ℝ :=
    fun φ I => ∑ z, blockAvg b N' y' z * sitePartial z (fun χ => Jl φ' χ (I 0) y) φ with hF
  have hdc : ∀ (z u : TorusSite (b * N')), Continuous fun φ : TorusField (b * N') =>
      sitePartial z (fun χ => Jl φ' χ u y) φ := fun z u => by
    have : (fun φ : TorusField (b * N') => sitePartial z (fun χ => Jl φ' χ u y) φ) =
        fun φ => oneLinkDir (oneLinkCol Jl y u) (oneLinkFieldDir z) (φ', φ) :=
      funext fun φ => sitePartial_slice (F := oneLinkCol Jl y u) ((hG _ y).differentiable (by simp)) φ' z φ
    rw [this]
    exact ((oneLinkDir_contDiff (hG _ y) _).continuous).comp (continuous_const.prodMk continuous_id)
  have hFc : ∀ I, Continuous fun φ => F φ I := fun I =>
    continuous_finsetSum _ fun z _ => continuous_const.mul (hdc z _)
  have hFb : ∀ I, ∃ K a : ℝ, ∀ φ, |F φ I| ≤ K * Real.exp (a * ‖φ‖) := by
    intro I
    choose K a hKa using fun z => hdJ z (I 0)
    refine ⟨∑ z, blockAvg b N' y' z * |K z|, ∑ z, |a z|, fun φ => ?_⟩
    have hφ : 0 ≤ ‖φ‖ := norm_nonneg _
    calc |F φ I| ≤ ∑ z, |blockAvg b N' y' z * sitePartial z (fun χ => Jl φ' χ (I 0) y) φ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z, blockAvg b N' y' z * (|K z| * Real.exp ((∑ z, |a z|) * ‖φ‖)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [abs_mul, abs_of_nonneg (hblk z)]
          refine mul_le_mul_of_nonneg_left ((hKa z φ).trans ?_) (hblk z)
          refine mul_le_mul (le_abs_self _) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (abs_nonneg _)
          have : a z ≤ ∑ z, |a z| := (le_abs_self _).trans
            (Finset.single_le_sum (f := fun z => |a z|) (fun z _ => abs_nonneg _) (Finset.mem_univ z))
          exact mul_le_mul_of_nonneg_right this hφ
      _ = _ := by
          rw [Finset.sum_mul (Finset.univ) (fun z => blockAvg b N' y' z * |K z|)]
          exact Finset.sum_congr rfl fun z _ => by ring
  have hF2 : ∀ I, MemLp (fun φ => F φ I) 2 law := fun I => by
    obtain ⟨K, a, h⟩ := hFb I
    simpa using oneLink_memLp_exp hexp (hFc I) h 2 (by norm_num)
  have hF8 : ∀ I, MemLp (fun φ => F φ I) 8 law := fun I => by
    obtain ⟨K, a, h⟩ := hFb I
    simpa using oneLink_memLp_exp hexp (hFc I) h 8 (by norm_num)
  -- the datum in `L⁸`
  set f : TorusSite (b * N') → ℝ := fun x1 => ∑ z, blockAvg b N' y' z *
    (C3 * Real.exp (-κ * torusDist x1 (scaleSite b y)) * Real.exp (-κ * torusDist z (scaleSite b y)) * Gr) with hf
  have hG0 : ∀ x1 z : TorusSite (b * N'), 0 ≤ C3 * Real.exp (-κ * torusDist x1 (scaleSite b y)) *
      Real.exp (-κ * torusDist z (scaleSite b y)) * Gr := fun x1 z =>
    mul_nonneg (mul_nonneg (mul_nonneg hC3 (Real.exp_nonneg _)) (Real.exp_nonneg _)) hGr0
  have hf0 : ∀ x1, 0 ≤ f x1 := fun x1 => Finset.sum_nonneg fun z _ => mul_nonneg (hblk z) (hG0 _ _)
  have hFbd : ∀ I' : Fin 1 → TorusSite (b * N'), eLpNorm (fun φ => F φ I') 8 law ≤ ENNReal.ofReal (f (I' 0)) := fun I' =>
    oneLink_eLpNorm_sum_le (μ := law) (fun z => blockAvg b N' y' z) hblk
      (fun z φ => sitePartial z (fun χ => Jl φ' χ (I' 0) y) φ)
      (fun z => C3 * Real.exp (-κ * torusDist (I' 0) (scaleSite b y)) * Real.exp (-κ * torusDist z (scaleSite b y)) * Gr)
      (fun z => hS3 z (I' 0)) (fun z => hG0 _ _)
  -- the unknown
  set uu : TorusField (b * N') → (Fin 1 → TorusSite (b * N')) → ℝ :=
    fun φ I => sitePartial y' (fun ψ' => Jl ψ' φ (I 0) y) φ' with huu
  have hU : ∀ I : Fin 1 → TorusSite (b * N'), (fun φ => uu φ I) =
      fun φ => oneLinkDir (oneLinkCol Jl y (I 0)) (oneLinkCoarseDir y') (φ', φ) := fun I =>
    funext fun φ => sitePartial_slice_coarse (F := oneLinkCol Jl y (I 0)) ((hG _ y).differentiable (by simp)) φ y' φ'
  have hu : ∀ I, ContDiff ℝ 2 fun φ => uu φ I := fun I => by
    rw [hU I]
    exact ((oneLinkDir_contDiff (hG _ y) _).comp (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  have hu2 : ∀ I, MemLp (fun φ => uu φ I) 2 law := fun I => by
    obtain ⟨K, a', hKa⟩ := hdJ' (I 0)
    have := oneLink_memLp_exp hexp (hu I).continuous (F := fun φ => uu φ I) (K := K) (a := a') (fun φ => hKa φ) 2
      (by norm_num)
    simpa using this
  have heq : ∀ φ I, hsOperator (conditionalPotential b V φ') uu φ I = F φ I :=
    fun φ I => oneLink_coarse_eq hV hG hJ y y' φ' φ I
  have hmain := oneLink_inv1_real (V := V) (φ' := φ') hC₁ hInv 8 (by norm_num) F uu hu hu2 hF2 hF8 heq f hf0 hFbd u
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real estimate
  set S₂ : ℝ := ∑ z : TorusSite (b * N'), blockAvg b N' y' z * Real.exp (-κ * torusDist z (scaleSite b y)) with hS₂
  have hS₂0 : 0 ≤ S₂ := Finset.sum_nonneg fun z _ => mul_nonneg (hblk z) (Real.exp_nonneg _)
  have hS₂b : S₂ ≤ ((b : ℝ) ^ 3)⁻¹ * Real.exp r * (Real.exp 1 * coerciveExpMass (1 / b)) *
      Real.exp (-r * torusDist y' y) := oneLink_dy_block hr y y'
  have hfe : ∀ x1, f x1 = (C3 * Gr * S₂) * Real.exp (-κ * torusDist x1 (scaleSite b y)) := by
    intro x1
    simp only [hf]
    rw [hS₂, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hsum : ∑ x1 : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x1) * f x1 ≤
      (C3 * Gr * S₂) * (coerciveExpMass (κ / 2) * Real.exp (-(κ / 2) * torusDist u (scaleSite b y))) := by
    have h1 : ∑ x1 : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x1) * f x1 ≤
        ∑ x1 : TorusSite (b * N'), (C3 * Gr * S₂) * (Real.exp (-κ * torusDist x1 u) *
          Real.exp (-κ * torusDist x1 (scaleSite b y))) := by
      refine Finset.sum_le_sum fun x1 _ => ?_
      rw [hfe, coercive_dist_comm x1 u]
      have hd := coercive_dist_nonneg u x1
      have w : Real.exp (-(c₀ / b) * torusDist u x1) ≤ Real.exp (-κ * torusDist u x1) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hc₀') hd])
      have hC : 0 ≤ C3 * Gr * S₂ := mul_nonneg (mul_nonneg hC3 hGr0) hS₂0
      have := mul_le_mul_of_nonneg_right w (mul_nonneg hC (Real.exp_nonneg (-κ * torusDist x1 (scaleSite b y))))
      exact this.trans_eq (by ring)
    refine h1.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (oneLink_star2 hκ u (scaleSite b y)) (mul_nonneg (mul_nonneg hC3 hGr0) hS₂0)
  have hκ' : -((r / 2) / b) = -(κ / 2) := by rw [hκdef]; ring
  rw [hκ']
  have hE : Real.exp (-r * torusDist y' y) ≤ Real.exp (-(r / 2) * torusDist y y') := by
    rw [coercive_dist_comm y' y]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hr.le (coercive_dist_nonneg y y')])
  set BKc : ℝ := ((b : ℝ) ^ 3)⁻¹ * Real.exp r * (Real.exp 1 * coerciveExpMass (1 / b)) with hBKc
  have hBK : 0 ≤ BKc := by positivity
  have hS₂c : S₂ ≤ BKc * Real.exp (-(r / 2) * torusDist y y') := hS₂b.trans (mul_le_mul_of_nonneg_left hE hBK)
  have hX : 0 ≤ C3 * Gr * (Real.exp (-(κ / 2) * torusDist u (scaleSite b y)) *
      Real.exp (-(r / 2) * torusDist y y')) :=
    mul_nonneg (mul_nonneg hC3 hGr0) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hCG : 0 ≤ C3 * Gr := mul_nonneg hC3 hGr0
  calc C₁ * (b : ℝ) ^ 2 * ∑ x1 : TorusSite (b * N'), Real.exp (-(c₀ / b) * torusDist u x1) * f x1
      ≤ C₁ * (b : ℝ) ^ 2 * ((C3 * Gr * S₂) * (coerciveExpMass (κ / 2) *
          Real.exp (-(κ / 2) * torusDist u (scaleSite b y)))) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₁ (sq_nonneg _))
    _ ≤ C₁ * (b : ℝ) ^ 2 * ((C3 * Gr * (BKc * Real.exp (-(r / 2) * torusDist y y'))) * (coerciveExpMass (κ / 2) *
          Real.exp (-(κ / 2) * torusDist u (scaleSite b y)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₂c hCG)
          (mul_nonneg hm.le (Real.exp_nonneg _))) (mul_nonneg hC₁ (sq_nonneg _))
    _ = (C₁ * (b : ℝ) ^ 2 * coerciveExpMass (κ / 2) * BKc) * (C3 * Gr * (Real.exp (-(κ / 2) *
          torusDist u (scaleSite b y)) * Real.exp (-(r / 2) * torusDist y y'))) := by ring
    _ ≤ _ := by nlinarith [hX]

end Phi44.Proofs
