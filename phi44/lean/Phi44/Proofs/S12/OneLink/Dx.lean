module

public import Phi44.Proofs.S12.OneLink.Err
public import Phi44.Proofs.S12.OneLink.KernelDx
import Mathlib.Tactic.Linarith

/-!
# The bound on `∂_x 𝒥` (Lemma 12.1, paper lines 3908–3910)

The derivative `∂_x𝒥(·, y)` solves `ℋ ∂_x𝒥 = -∑_z ∂³H[x, ·, z] 𝒥(z, y)` (`oneLink_phi_eq`). The datum is bounded in `L⁸` by the bound of
`∂³H` by the growing bracket and the pointwise bound of the first link bound; (e.inverse) with `k = 2`, `p = 8` gives the bound of
`∂_x𝒥` by a nested kernel sum, estimated by `oneLink_K2z`.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

/-- The real estimate of the bound of `∂_x 𝒥`: one term. -/
theorem oneLink_dx_term {κ c₀ ρ' B CF K S T : ℝ} (hc₀ : κ ≤ c₀) (hρ : κ ≤ ρ') (hB : 0 ≤ B)
    (hCF : 0 ≤ CF) (hS0 : 0 ≤ S) (hS : S ≤ K * T) (d1 d2 d3 d4 d5 d6 : ℝ) (h1 : 0 ≤ d1)
    (h2 : 0 ≤ d2) (h3 : 0 ≤ d3) (h4 : 0 ≤ d4) (h5 : 0 ≤ d5) (h6 : 0 ≤ d6) :
    Real.exp (-c₀ * (d1 + d2)) * ((B * CF * Real.exp (-c₀ * d3)) * (Real.exp (-ρ' * (d4 + d5 + d6)) * S)) ≤
      (B * CF * K) * (Real.exp (-κ * d1) * Real.exp (-κ * d2) * Real.exp (-κ * d3) * Real.exp (-κ * d4) *
        Real.exp (-κ * d5) * Real.exp (-κ * d6) * T) := by
  have p1 : Real.exp (-c₀ * (d1 + d2)) ≤ Real.exp (-κ * d1) * Real.exp (-κ * d2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hc₀) h1, mul_nonneg (sub_nonneg.2 hc₀) h2])
  have p2 : Real.exp (-c₀ * d3) ≤ Real.exp (-κ * d3) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.2 hc₀) h3])
  have p3 : Real.exp (-ρ' * (d4 + d5 + d6)) ≤ Real.exp (-κ * d4) * Real.exp (-κ * d5) * Real.exp (-κ * d6) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have n4 := mul_nonneg (sub_nonneg.2 hρ) h4
    have n5 := mul_nonneg (sub_nonneg.2 hρ) h5
    have n6 := mul_nonneg (sub_nonneg.2 hρ) h6
    exact Real.exp_le_exp.mpr (by nlinarith)
  have e0 : ∀ t : ℝ, 0 ≤ Real.exp t := fun t => Real.exp_nonneg t
  have q1 : B * CF * Real.exp (-c₀ * d3) ≤ B * CF * Real.exp (-κ * d3) :=
    mul_le_mul_of_nonneg_left p2 (mul_nonneg hB hCF)
  have q2 : Real.exp (-ρ' * (d4 + d5 + d6)) * S ≤
      (Real.exp (-κ * d4) * Real.exp (-κ * d5) * Real.exp (-κ * d6)) * (K * T) :=
    mul_le_mul p3 hS hS0 (mul_nonneg (mul_nonneg (e0 _) (e0 _)) (e0 _))
  have q3 : B * CF * Real.exp (-c₀ * d3) * (Real.exp (-ρ' * (d4 + d5 + d6)) * S) ≤
      B * CF * Real.exp (-κ * d3) * ((Real.exp (-κ * d4) * Real.exp (-κ * d5) * Real.exp (-κ * d6)) * (K * T)) :=
    mul_le_mul q1 q2 (mul_nonneg (e0 _) hS0) (mul_nonneg (mul_nonneg hB hCF) (e0 _))
  have q4 := mul_le_mul p1 q3 (mul_nonneg (mul_nonneg (mul_nonneg hB hCF) (e0 _)) (mul_nonneg (e0 _) hS0))
    (mul_nonneg (e0 _) (e0 _))
  refine q4.trans (le_of_eq ?_)
  ring

/-- **The bound on `∂_x𝒥` in `L⁸`.** -/
public theorem oneLink_dx_bound (b : ℕ) [NeZero b] {s C₁ C₀ : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ ρ' B CF : ℝ}, s ≤ c₀ → s ≤ ρ' → 0 ≤ B → 0 ≤ CF → ContDiff ℝ ∞ V → IsLink b V Jl →
      (∀ u y, ContDiff ℝ ∞ (oneLinkCol Jl y u)) →
      IsProbabilityMeasure (conditionalLaw b V φ') →
      (∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) →
      OneLinkInv V φ' C₁ c₀ →
      (∀ (φ : TorusField (b * N')) (xs : Fin 3 → TorusSite (b * N')),
        |derivEntry 3 V φ xs| ≤ B * envGrowth ρ' (fun _ => 1) xs φ) →
      (∀ w : TorusSite (b * N'), eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) *
          Real.exp (|φ' z| / 4))) →
      ∀ y : TorusSite N',
      (∀ (u : TorusSite (b * N')) (φ : TorusField (b * N')),
        |Jl φ' φ u y| ≤ CF * Real.exp (-(c₀ / b) * torusDist u (scaleSite b y))) →
      (∀ x u : TorusSite (b * N'), ∃ K a : ℝ, ∀ φ : TorusField (b * N'),
        |sitePartial x (fun χ => Jl φ' χ u y) φ| ≤ K * Real.exp (a * ‖φ‖)) →
      ∀ x u : TorusSite (b * N'),
        eLpNorm (fun φ => sitePartial x (fun χ => Jl φ' χ u y) φ) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C * B * CF * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)) := by
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  set κ : ℝ := s / b with hκdef
  have hκ : 0 < κ := by positivity
  have hκs : κ ≤ s := by rw [hκdef]; exact div_le_self hs.le hb1
  obtain ⟨M2, hM2, hK⟩ := oneLink_K2z (κ := κ / 2) (by positivity)
  have hm := coerciveExpMass_pos (show 0 < κ / 2 by positivity)
  refine ⟨C₁ * (b : ℝ) ^ 2 * C₀ * coerciveExpMass (κ / 2) * M2 + 1, by positivity,
    fun {N'} _ V φ' Jl {c₀ ρ' B CF} hc₀ hρ hB hCF hV hJ hG hprob hexp hInv hS2 hGr y hJ1 hdJ x u => ?_⟩
  have hc₀0 : 0 < c₀ := hs.trans_le hc₀
  have hρ0 : 0 ≤ ρ' := (hs.trans_le hρ).le
  have hc₀' : κ ≤ c₀ / b := div_le_div_of_nonneg_right hc₀ hb.le
  have hρ' : κ ≤ ρ' := hκs.trans hρ
  have hκ2 : κ / 2 ≤ κ := by linarith
  set law := conditionalLaw b V φ' with hlaw
  have hfin : IsFiniteMeasure law := inferInstance
  set cd : ℝ := (Fintype.card (TorusSite (b * N')) : ℝ) with hcd
  have hcd0 : 0 ≤ cd := Nat.cast_nonneg _
  -- the weights and the datum
  set a : TorusSite (b * N') → ℝ := fun z => B * CF * Real.exp (-(c₀ / b) * torusDist z (scaleSite b y)) with ha
  have ha0 : ∀ z, 0 ≤ a z := fun z => mul_nonneg (mul_nonneg hB hCF) (Real.exp_nonneg _)
  set F : TorusField (b * N') → (Fin 2 → TorusSite (b * N')) → ℝ :=
    fun φ I => -∑ z, derivEntry 3 V φ ![I 0, I 1, z] * Jl φ' φ z y with hF
  have hJc : ∀ z, Continuous fun φ : TorusField (b * N') => Jl φ' φ z y := fun z =>
    (hG z y).continuous.comp (continuous_const.prodMk continuous_id)
  have hFc : ∀ I, Continuous fun φ => F φ I := fun I =>
    (continuous_finsetSum _ fun z _ => (oneLink_derivEntry_continuous hV 3 _).mul (hJc z)).neg
  have hpt : ∀ φ I, |F φ I| ≤ ∑ z, a z * envGrowth ρ' (fun _ => 1) ![I 0, I 1, z] φ := by
    intro φ I
    calc |F φ I| = |∑ z, derivEntry 3 V φ ![I 0, I 1, z] * Jl φ' φ z y| := abs_neg _
      _ ≤ ∑ z, |derivEntry 3 V φ ![I 0, I 1, z] * Jl φ' φ z y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [abs_mul]
        calc _ ≤ (B * envGrowth ρ' (fun _ => 1) ![I 0, I 1, z] φ) *
              (CF * Real.exp (-(c₀ / b) * torusDist z (scaleSite b y))) :=
              mul_le_mul (hS2 φ _) (hJ1 z φ) (abs_nonneg _) (mul_nonneg hB (Finset.sum_nonneg fun w _ =>
                mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _)) (Finset.sum_nonneg fun u _ => Real.exp_nonneg _)))
          _ = _ := by rw [ha]; ring
  have hFb : ∀ φ I, |F φ I| ≤ (cd * (B * cd ^ 2 * CF)) * Real.exp (1 * ‖φ‖) := by
    intro φ I
    refine (hpt φ I).trans ?_
    calc _ ≤ ∑ z : TorusSite (b * N'), (B * CF) * (cd ^ 2 * Real.exp (1 * ‖φ‖)) := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [one_mul]
          have h1 : a z ≤ B * CF := by
            rw [ha]
            have : Real.exp (-(c₀ / b) * torusDist z (scaleSite b y)) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have := coercive_dist_nonneg z (scaleSite b y)
              have : 0 ≤ c₀ / b := by positivity
              nlinarith
            nlinarith [mul_nonneg hB hCF]
          exact mul_le_mul h1 (oneLink_env_le hρ0 _ φ) (Finset.sum_nonneg fun w _ =>
            mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _)) (Finset.sum_nonneg fun u _ => Real.exp_nonneg _))
            (mul_nonneg hB hCF)
      _ = _ := by simp [hcd]; ring
  have hF2 : ∀ I, MemLp (fun φ => F φ I) 2 law := fun I => by
    simpa using oneLink_memLp_exp hexp (hFc I) (hFb · I) 2 (by norm_num)
  have hF8 : ∀ I, MemLp (fun φ => F φ I) 8 law := fun I => by
    simpa using oneLink_memLp_exp hexp (hFc I) (hFb · I) 8 (by norm_num)
  -- the datum in `L⁸`
  set G : TorusSite (b * N') → ℝ := fun v => C₀ * ∑ z : TorusSite N',
    Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4) with hG'
  have hG0 : ∀ v, 0 ≤ G v := fun v => mul_nonneg hC₀ (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  set E3 : TorusSite (b * N') → TorusSite (b * N') → TorusSite (b * N') → ℝ := fun x1 x2 z =>
    ∑ w, Real.exp (-ρ' * ∑ i, torusDist w (![x1, x2, z] i)) * ∑ v, Real.exp (-ρ' * torusDist w v) * G v with hE3
  have hE30 : ∀ x1 x2 z, 0 ≤ E3 x1 x2 z := fun x1 x2 z => Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (hG0 v))
  set f : TorusSite (b * N') → TorusSite (b * N') → ℝ := fun x1 x2 => ∑ z, a z * E3 x1 x2 z with hf
  have hf0 : ∀ x1 x2, 0 ≤ f x1 x2 := fun x1 x2 => Finset.sum_nonneg fun z _ => mul_nonneg (ha0 z) (hE30 _ _ _)
  have hFbd : ∀ I' : Fin 2 → TorusSite (b * N'), eLpNorm (fun φ => F φ I') 8 law ≤ ENNReal.ofReal (f (I' 0) (I' 1)) := by
    intro I'
    set g : TorusField (b * N') → ℝ := fun φ => ∑ z, a z * envGrowth ρ' (fun _ => 1) ![I' 0, I' 1, z] φ with hgdef
    have hg0 : ∀ φ, 0 ≤ g φ := fun φ => Finset.sum_nonneg fun z _ => mul_nonneg (ha0 z)
      (Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
        (Finset.sum_nonneg fun u _ => Real.exp_nonneg _))
    have hle : ∀ φ, ‖F φ I'‖ ≤ ‖g φ‖ := fun φ => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 φ)]
      exact hpt φ I'
    refine (eLpNorm_mono (hFc I').aestronglyMeasurable hle).trans ?_
    exact oneLink_eLpNorm_sum_le (μ := law) a ha0 (fun z φ => envGrowth ρ' (fun _ => 1) ![I' 0, I' 1, z] φ)
      (fun z => E3 (I' 0) (I' 1) z) (fun z => oneLink_env_L8 hGr hG0 ρ' ![I' 0, I' 1, z]) (hE30 _ _)
  -- the unknown
  set uu : TorusField (b * N') → (Fin 2 → TorusSite (b * N')) → ℝ :=
    fun φ I => sitePartial (I 0) (fun χ => Jl φ' χ (I 1) y) φ with huu
  have hU : ∀ I : Fin 2 → TorusSite (b * N'), (fun φ => uu φ I) =
      fun φ => oneLinkDir (oneLinkCol Jl y (I 1)) (oneLinkFieldDir (I 0)) (φ', φ) := by
    intro I
    funext φ
    exact sitePartial_slice (F := oneLinkCol Jl y (I 1)) ((hG _ y).differentiable (by simp)) φ' (I 0) φ
  have hu : ∀ I, ContDiff ℝ 2 fun φ => uu φ I := fun I => by
    rw [hU I]
    exact ((oneLinkDir_contDiff (hG _ y) _).comp (contDiff_const.prodMk contDiff_id)).of_le (by decide)
  have hu2 : ∀ I, MemLp (fun φ => uu φ I) 2 law := fun I => by
    obtain ⟨K, a', hKa⟩ := hdJ (I 0) (I 1)
    have := oneLink_memLp_exp hexp (hu I).continuous (F := fun φ => uu φ I) (K := K) (a := a') (fun φ => hKa φ) 2
      (by norm_num)
    simpa using this
  have heq : ∀ φ I, hsOperator (conditionalPotential b V φ') uu φ I = F φ I :=
    fun φ I => oneLink_phi_eq hV hG hJ y φ' φ I
  have hmain := oneLink_inv2_real (V := V) (φ' := φ') hC₁ hInv 8 (by norm_num) F uu hu hu2 hF2 hF8 heq f hf0 hFbd x u
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real estimate
  set K₀ : ℝ := C₀ * coerciveExpMass (κ / 2) with hK₀
  have hK00 : 0 ≤ K₀ := by positivity
  set T : TorusSite (b * N') → ℝ := fun w => ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
    Real.exp (-(κ / 2) * torusDist w (scaleSite b z)) with hT
  have hT0 : ∀ w, 0 ≤ T w := fun w => Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hterm : ∀ x' u' : TorusSite (b * N'),
      Real.exp (-(c₀ / b) * (torusDist x x' + torusDist u u')) * f x' u' ≤
      (B * CF * K₀) * ∑ z : TorusSite (b * N'), ∑ w : TorusSite (b * N'),
        (Real.exp (-(κ / 2) * torusDist x' x) * Real.exp (-(κ / 2) * torusDist u' u) *
          Real.exp (-(κ / 2) * torusDist z (scaleSite b y)) * Real.exp (-(κ / 2) * torusDist w x') *
          Real.exp (-(κ / 2) * torusDist w u') * Real.exp (-(κ / 2) * torusDist w z) * T w) := by
    intro x' u'
    have e : Real.exp (-(c₀ / b) * (torusDist x x' + torusDist u u')) * f x' u' =
        ∑ z, ∑ w, Real.exp (-(c₀ / b) * (torusDist x x' + torusDist u u')) * (a z *
          (Real.exp (-ρ' * ∑ i, torusDist w (![x', u', z] i)) * ∑ v, Real.exp (-ρ' * torusDist w v) * G v)) := by
      simp only [hf, hE3]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    have hS := oneLink_err_inner (b := b) (N' := N') (c₀ := c₀) (ρ' := ρ') (C₀ := C₀) hκ hc₀' hρ' hC₀ φ' w
    have hS0 : 0 ≤ ∑ v, Real.exp (-ρ' * torusDist w v) * G v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (hG0 v)
    have key := oneLink_dx_term (κ := κ / 2) (c₀ := c₀ / b) (ρ' := ρ') (B := B) (CF := CF) (K := K₀)
      (S := ∑ v, Real.exp (-ρ' * torusDist w v) * G v) (T := T w) (hκ2.trans hc₀') (hκ2.trans hρ')
      hB hCF hS0 hS (torusDist x' x) (torusDist u' u)
      (torusDist z (scaleSite b y)) (torusDist w x') (torusDist w u') (torusDist w z)
      (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _)
      (coercive_dist_nonneg _ _) (coercive_dist_nonneg _ _)
    have e3 : ∑ i : Fin 3, torusDist w (![x', u', z] i) = torusDist w x' + torusDist w u' + torusDist w z := by
      simp [Fin.sum_univ_succ, add_assoc]
    rw [e3, coercive_dist_comm x x', coercive_dist_comm u u']
    exact key
  have hX0 : ∀ z : TorusSite N', 0 ≤ Real.exp (|φ' z| / 4) := fun z => Real.exp_nonneg _
  have hQ : ∑ x' : TorusSite (b * N'), ∑ u' : TorusSite (b * N'),
      Real.exp (-(c₀ / b) * (torusDist x x' + torusDist u u')) * f x' u' ≤
      (B * CF * K₀) * (M2 * ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
        Real.exp (-((κ / 2) / 12) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y) +
          torusDist (scaleSite b y) (scaleSite b z)))) := by
    calc _ ≤ ∑ x' : TorusSite (b * N'), ∑ u' : TorusSite (b * N'), (B * CF * K₀) * ∑ z : TorusSite (b * N'),
          ∑ w : TorusSite (b * N'),
            (Real.exp (-(κ / 2) * torusDist x' x) * Real.exp (-(κ / 2) * torusDist u' u) *
              Real.exp (-(κ / 2) * torusDist z (scaleSite b y)) * Real.exp (-(κ / 2) * torusDist w x') *
              Real.exp (-(κ / 2) * torusDist w u') * Real.exp (-(κ / 2) * torusDist w z) * T w) :=
          Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun u' _ => hterm x' u'
      _ = (B * CF * K₀) * ∑ x' : TorusSite (b * N'), ∑ u' : TorusSite (b * N'), ∑ z : TorusSite (b * N'),
          ∑ w : TorusSite (b * N'),
            (Real.exp (-(κ / 2) * torusDist x' x) * Real.exp (-(κ / 2) * torusDist u' u) *
              Real.exp (-(κ / 2) * torusDist z (scaleSite b y)) * Real.exp (-(κ / 2) * torusDist w x') *
              Real.exp (-(κ / 2) * torusDist w u') * Real.exp (-(κ / 2) * torusDist w z) * T w) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK x u (scaleSite b y) (fun z => scaleSite b z)
            (fun z => Real.exp (|φ' z| / 4)) hX0) (mul_nonneg (mul_nonneg hB hCF) hK00)
  have hz : ∀ z : TorusSite N', Real.exp (|φ' z| / 4) *
      Real.exp (-((κ / 2) / 12) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y) +
        torusDist (scaleSite b y) (scaleSite b z))) ≤
      Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
        (Real.exp (-(s / 64) * torusDist y z) * Real.exp (|φ' z| / 4)) := by
    intro z
    rw [oneLink_dist_scale]
    have d1 := coercive_dist_nonneg u (scaleSite b y)
    have d2 := coercive_dist_nonneg x (scaleSite b y)
    have d3 := coercive_dist_nonneg y z
    have hr : (s / 64) / b ≤ (κ / 2) / 12 := by
      have e : (κ / 2) / 12 - (s / 64) / b = (s / b) * (5 / 192) := by rw [hκdef]; ring
      have : 0 ≤ (s / b) * (5 / 192) := by positivity
      linarith
    have hr2 : s / 64 ≤ ((κ / 2) / 12) * b := by
      have : ((κ / 2) / 12) * b = s / 24 := by rw [hκdef]; field_simp; ring
      rw [this]; linarith
    have e : Real.exp (-((κ / 2) / 12) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y) +
        b * torusDist y z)) ≤ Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) * Real.exp (-(s / 64) * torusDist y z) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have n1 := mul_nonneg (sub_nonneg.2 hr) d1
      have n2 := mul_nonneg (sub_nonneg.2 hr) d2
      have n3 := mul_nonneg (sub_nonneg.2 hr2) d3
      nlinarith
    calc _ ≤ Real.exp (|φ' z| / 4) * (Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) * Real.exp (-(s / 64) * torusDist y z)) :=
          mul_le_mul_of_nonneg_left e (Real.exp_nonneg _)
      _ = _ := by ring
  have hgrow := oneLink_grow_ge (s / 64) φ' y
  have hgrow0 : 0 ≤ envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) :=
    le_trans (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hgrow
  set X : ℝ := Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
    Real.exp (-((s / 64) / b) * torusDist x (scaleSite b y)) *
    envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) with hXdef
  have hX : 0 ≤ X := mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hgrow0
  have hzs : ∑ z : TorusSite N', Real.exp (|φ' z| / 4) *
      Real.exp (-((κ / 2) / 12) * (torusDist u (scaleSite b y) + torusDist x (scaleSite b y) +
        torusDist (scaleSite b y) (scaleSite b z))) ≤ X := by
    refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
    rw [← Finset.mul_sum, hXdef]
    exact mul_le_mul_of_nonneg_left hgrow (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hP : 0 ≤ C₁ * (b : ℝ) ^ 2 * C₀ * coerciveExpMass (κ / 2) * M2 := by positivity
  have hBX : 0 ≤ B * CF * X := mul_nonneg (mul_nonneg hB hCF) hX
  calc C₁ * (b : ℝ) ^ 2 * ∑ x' : TorusSite (b * N'), ∑ u' : TorusSite (b * N'),
        Real.exp (-(c₀ / b) * (torusDist x x' + torusDist u u')) * f x' u'
      ≤ C₁ * (b : ℝ) ^ 2 * ((B * CF * K₀) * (M2 * X)) :=
        mul_le_mul_of_nonneg_left (hQ.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hzs hM2.le) (mul_nonneg (mul_nonneg hB hCF) hK00)))
          (mul_nonneg hC₁ (sq_nonneg _))
    _ = (C₁ * (b : ℝ) ^ 2 * C₀ * coerciveExpMass (κ / 2) * M2) * (B * CF * X) := by rw [hK₀]; ring
    _ ≤ _ := by nlinarith [hBX]

end Phi44.Proofs
