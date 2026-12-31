module

public import Phi44.Proofs.S12.OneLink.ErrReal
public import Phi44.Proofs.S12.OneLink.Env
public import Phi44.Proofs.S12.OneLink.Inv
public import Phi44.Proofs.S12.OneLink.Lp
public import Phi44.Proofs.S12.OneLink.Hess
public import Phi44.Proofs.S12.OneLink.Column
import Mathlib.Tactic.Linarith

/-!
# The bound on the error `𝒥 - J` (Lemma 12.1, paper lines 3905–3907)

The error `E = 𝒥(·, y) - J(·, y)` solves `ℋ E = -(H'' - C⁻¹) J(·, y)` (`oneLink_error_eq`), because `(C⁻¹ + T*T) J = T*`. The bound
(e.inverse) with `p = 8`, the bound of `H'' - C⁻¹` by the growing bracket (Lemma 8.5), the bound of `J` and the growth factor in
`L⁸` give the bound of `E` in `L⁸`.
-/

open MeasureTheory Finset
open scoped ENNReal Matrix ContDiff

namespace Phi44.Proofs

/-- **The bound on `𝒥 - J` in `L⁸`.** -/
public theorem oneLink_error_bound (b : ℕ) [NeZero b] {s C₁ C₀ CJ : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hC₀ : 0 ≤ C₀)
    (hCJ : 0 ≤ CJ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N' : ℕ} [NeZero N'] (V : TorusField (b * N') → ℝ) (φ' : TorusField N')
      (Jl : TorusField N' → TorusField (b * N') → Matrix (TorusSite (b * N')) (TorusSite N') ℝ)
      {c₀ ρ' cJ A : ℝ}, s ≤ c₀ → s ≤ ρ' → s ≤ cJ → 0 ≤ A → ContDiff ℝ ∞ V → IsLink b V Jl →
      IsProbabilityMeasure (conditionalLaw b V φ') →
      (∀ a : ℝ, Integrable (fun φ : TorusField (b * N') => Real.exp (a * ‖φ‖)) (conditionalLaw b V φ')) →
      OneLinkInv V φ' C₁ c₀ →
      ∀ (Cinv : Matrix (TorusSite (b * N')) (TorusSite (b * N')) ℝ)
        (Jr : Matrix (TorusSite (b * N')) (TorusSite N') ℝ),
      (∀ u y, ∑ z, (Cinv u z + ((blockAvg b N')ᵀ * blockAvg b N') u z) * Jr z y = (blockAvg b N')ᵀ u y) →
      (∀ φ x y, |hessian V φ x y - Cinv x y| ≤ A * envGrowth ρ' (fun _ => 1) ![x, y] φ) →
      ∀ (y : TorusSite N'), (∀ x, |Jr x y| ≤ CJ * Real.exp (-(cJ / b) * torusDist x (scaleSite b y))) →
      (∀ w : TorusSite (b * N'), eLpNorm (fun φ : TorusField (b * N') => Real.exp |φ w|) 8 (conditionalLaw b V φ') ≤
        ENNReal.ofReal (C₀ * ∑ z : TorusSite N', Real.exp (-(c₀ / b) * torusDist w (scaleSite b z)) *
          Real.exp (|φ' z| / 4))) →
      ∀ u : TorusSite (b * N'),
        eLpNorm (fun φ => Jl φ' φ u y - Jr u y) 8 (conditionalLaw b V φ') ≤
          ENNReal.ofReal (C * A * Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)) := by
  obtain ⟨M, hM, hR⟩ := oneLink_err_real b hs
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne b)
  refine ⟨C₁ * (b : ℝ) ^ 2 * M * CJ * C₀ + 1, by positivity, fun {N'} _ V φ' Jl {c₀ ρ' cJ A} hc₀ hρ hcJ hA hV hJ
    hprob hexp hInv Cinv Jr href hHB y hJr hGr u => ?_⟩
  have hc₀0 : 0 < c₀ := hs.trans_le hc₀
  have hρ0 : 0 ≤ ρ' := (hs.trans_le hρ).le
  set law := conditionalLaw b V φ' with hlaw
  have hT := hJ φ'
  have hfin : IsFiniteMeasure law := inferInstance
  -- the data
  set F : TorusField (b * N') → (Fin 1 → TorusSite (b * N')) → ℝ :=
    fun φ I => ∑ x, (Cinv (I 0) x - hessian V φ (I 0) x) * Jr x y with hF
  have hFc : ∀ I, Continuous fun φ => F φ I := fun I =>
    continuous_finsetSum _ fun x _ => ((continuous_const.sub (oneLink_hessian_continuous hV _ x)).mul continuous_const)
  have hFb : ∀ φ I, |F φ I| ≤ (A * (Fintype.card (TorusSite (b * N')) : ℝ) ^ 2 * ∑ x, |Jr x y|) * Real.exp (1 * ‖φ‖) := by
    intro φ I
    calc |F φ I| ≤ ∑ x, |(Cinv (I 0) x - hessian V φ (I 0) x) * Jr x y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (A * (Fintype.card (TorusSite (b * N')) : ℝ) ^ 2 * Real.exp (1 * ‖φ‖)) * |Jr x y| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_sub_comm]
        refine (hHB φ (I 0) x).trans ?_
        rw [one_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (oneLink_env_le hρ0 _ φ) hA
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hF2 : ∀ I, MemLp (fun φ => F φ I) 2 law := fun I => by
    simpa using oneLink_memLp_exp hexp (hFc I) (hFb · I) 2 (by norm_num)
  have hF8 : ∀ I, MemLp (fun φ => F φ I) 8 law := fun I => by
    simpa using oneLink_memLp_exp hexp (hFc I) (hFb · I) 8 (by norm_num)
  have heq : ∀ φ I, hsOperator (conditionalPotential b V φ')
      (fun ψ (J : Fin 1 → TorusSite (b * N')) => Jl φ' ψ (J 0) y - Jr (J 0) y) φ I = F φ I :=
    fun φ I => oneLink_error_eq hV hJ Cinv Jr href y φ' φ I
  -- the bound of the datum in `L⁸`
  set G : TorusSite (b * N') → ℝ := fun v => C₀ * ∑ z : TorusSite N',
    Real.exp (-(c₀ / b) * torusDist v (scaleSite b z)) * Real.exp (|φ' z| / 4) with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v => mul_nonneg hC₀ (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  set E : TorusSite (b * N') → TorusSite (b * N') → ℝ := fun x1 x =>
    ∑ w, Real.exp (-ρ' * ∑ i, torusDist w (![x1, x] i)) * ∑ v, Real.exp (-ρ' * torusDist w v) * G v with hE
  have hE0 : ∀ x1 x, 0 ≤ E x1 x := fun x1 x => Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_nonneg _)
    (Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (hG0 v))
  set f : TorusSite (b * N') → ℝ := fun x1 => ∑ x, (A * |Jr x y|) * E x1 x with hf
  have hf0 : ∀ x1, 0 ≤ f x1 := fun x1 => Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg hA (abs_nonneg _)) (hE0 _ _)
  have hFbd : ∀ I' : Fin 1 → TorusSite (b * N'), eLpNorm (fun φ => F φ I') 8 law ≤ ENNReal.ofReal (f (I' 0)) := by
    intro I'
    set g : TorusField (b * N') → ℝ := fun φ => ∑ x, (A * |Jr x y|) * envGrowth ρ' (fun _ => 1) ![I' 0, x] φ with hgdef
    have hg0 : ∀ φ, 0 ≤ g φ := fun φ => Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg hA (abs_nonneg _))
      (Finset.sum_nonneg fun w _ => mul_nonneg (mul_nonneg zero_le_one (Real.exp_nonneg _))
        (Finset.sum_nonneg fun u _ => Real.exp_nonneg _))
    have hle : ∀ φ, ‖F φ I'‖ ≤ ‖g φ‖ := by
      intro φ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 φ)]
      calc |F φ I'| ≤ ∑ x, |(Cinv (I' 0) x - hessian V φ (I' 0) x) * Jr x y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ g φ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_sub_comm]
          calc |hessian V φ (I' 0) x - Cinv (I' 0) x| * |Jr x y| ≤
              (A * envGrowth ρ' (fun _ => 1) ![I' 0, x] φ) * |Jr x y| :=
                mul_le_mul_of_nonneg_right (hHB φ _ _) (abs_nonneg _)
            _ = _ := by ring
    refine (eLpNorm_mono (hFc I').aestronglyMeasurable hle).trans ?_
    have := oneLink_eLpNorm_sum_le (μ := law) (fun x => A * |Jr x y|) (fun x => mul_nonneg hA (abs_nonneg _))
      (fun x φ => envGrowth ρ' (fun _ => 1) ![I' 0, x] φ) (fun x => E (I' 0) x)
      (fun x => oneLink_env_L8 hGr hG0 ρ' ![I' 0, x]) (hE0 _)
    exact this
  have hu : ∀ I : Fin 1 → TorusSite (b * N'), ContDiff ℝ 2 fun φ => Jl φ' φ (I 0) y - Jr (I 0) y := fun I =>
    ((hT.contDiff _ _).of_le (by decide)).sub contDiff_const
  have hu2 : ∀ I : Fin 1 → TorusSite (b * N'), MemLp (fun φ => Jl φ' φ (I 0) y - Jr (I 0) y) 2 law := fun I =>
    (hT.memLp _ _).sub (memLp_const (μ := law) _)
  have hmain := oneLink_inv1_real (V := V) (φ' := φ') hC₁ hInv 8 (by norm_num) F
    (fun φ I => Jl φ' φ (I 0) y - Jr (I 0) y) hu hu2 hF2 hF8 heq f hf0 hFbd u
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real estimate
  have hEeq : ∀ x1 x, E x1 x = ∑ w : TorusSite (b * N'), Real.exp (-ρ' * (torusDist w x1 + torusDist w x)) *
      ∑ v : TorusSite (b * N'), Real.exp (-ρ' * torusDist w v) * G v := by
    intro x1 x
    simp [hE, Fin.sum_univ_two]
  have hf' : ∀ x1, f x1 = A * ∑ x, |Jr x y| * E x1 x := fun x1 => by
    simp only [hf]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have hsum : ∑ x1, Real.exp (-(c₀ / b) * torusDist u x1) * f x1 =
      A * ∑ x1, Real.exp (-(c₀ / b) * torusDist u x1) * ∑ x, |Jr x y| * E x1 x := by
    simp_rw [hf']
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x1 _ => by ring
  have hRr := hR hc₀ hρ hcJ hC₀ hCJ φ' y (fun x => |Jr x y|) (fun x => abs_nonneg _) hJr u
  have hRr' : ∑ x1, Real.exp (-(c₀ / b) * torusDist u x1) * ∑ x, |Jr x y| * E x1 x ≤
      M * CJ * C₀ * ∑ z : TorusSite N', Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist (scaleSite b y) (scaleSite b z)) * Real.exp (|φ' z| / 4) := by
    refine le_trans (le_of_eq ?_) hRr
    refine Finset.sum_congr rfl fun x1 _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hEeq]
  -- comparison with the growing bracket
  have hd : ∀ z : TorusSite N', Real.exp (-((s / 64) / b) * torusDist (scaleSite b y) (scaleSite b z)) =
      Real.exp (-(s / 64) * torusDist y z) := by
    intro z
    rw [oneLink_dist_scale]; congr 1; field_simp
  have hgrow := oneLink_grow_ge (s / 64) φ' y
  have hgrow0 : 0 ≤ envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) :=
    le_trans (Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hgrow
  have hzs : ∑ z : TorusSite N', Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        Real.exp (-((s / 64) / b) * torusDist (scaleSite b y) (scaleSite b z)) * Real.exp (|φ' z| / 4) ≤
      Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hgrow (Real.exp_nonneg _))
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [hd z]; ring
  rw [hsum]
  have hM0 : 0 ≤ M * CJ * C₀ := by positivity
  calc C₁ * (b : ℝ) ^ 2 * (A * ∑ x1, Real.exp (-(c₀ / b) * torusDist u x1) * ∑ x, |Jr x y| * E x1 x)
      ≤ C₁ * (b : ℝ) ^ 2 * (A * (M * CJ * C₀ * (Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
        envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)))) := by
        gcongr
        exact hRr'.trans (mul_le_mul_of_nonneg_left hzs hM0)
    _ ≤ _ := by
        have h1 : 0 ≤ A * (Real.exp (-((s / 64) / b) * torusDist u (scaleSite b y)) *
            envGrowth (s / 64) (fun _ => 1) ![y] (fun z => φ' z / 4)) :=
          mul_nonneg hA (mul_nonneg (Real.exp_nonneg _) hgrow0)
        nlinarith [h1]

end Phi44.Proofs
