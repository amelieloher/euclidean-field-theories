module

public import YMFlow.M3.Proofs.Annulus.BdR
public import YMFlow.Lib.Ward.Ward07

/-!
# l.annulus, helper: uniform bounds for power series in `t` (B:976-984)

`BdT O e k f` for `f R p ∈ T3 = ℝ[t]/(t³)`: the coefficient of `tⁿ` satisfies `BdR O (e + 2n) k` (`t` counts as
`R²`). Products of such series add the exponents. Atoms: functions which scale (`BdR.of_scale`: `R^e ℓ(p/R)` with `ℓ`
smooth near a compact set) and homogeneous functions (`BdR.homog`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace YMFlow.M3.Proofs.Annulus

open YMFlow.Lib.Ward

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace BdR

variable {O : ℝ → Set E} {e e' : ℤ} {k k' : ℕ} {f g : ℝ → E → ℝ}

lemma of_eq (hf : BdR O e k f) (h : e = e') : BdR O e' k f := h ▸ hf

lemma of_eqk (hf : BdR O e k f) (h : k = k') : BdR O e k' f := h ▸ hf

/-- **Functions which scale**: `p ↦ R^e ℓ(p/R)` on `O R ⊆ R·V`, `ℓ` smooth near a compact set containing `V`. -/
lemma of_scale {O₁ K V : Set E} {ℓ : E → ℝ} (hO₁ : IsOpen O₁) (hℓ : ContDiffOn ℝ 3 ℓ O₁) (hK : IsCompact K)
    (hKO : K ⊆ O₁) (hV : IsOpen V) (hVK : V ⊆ K) (e : ℤ) (hO : ∀ R, 32 ≤ R → IsOpen (O R))
    (hOV : ∀ R, 32 ≤ R → ∀ p ∈ O R, R⁻¹ • p ∈ V)
    (hf : ∀ R, 32 ≤ R → ∀ p ∈ O R, R ^ e * ℓ (R⁻¹ • p) = f R p) : BdR O e 0 f := by
  obtain ⟨C, hC⟩ := Bd.of_compact hO₁ hℓ hK hKO hV hVK
  refine BdR.congr ⟨C, hC.2.1, fun R hR => ?_⟩ hf
  have hR0 : 0 < R := by linarith
  have h1 := (hC.scale hR0 (R ^ e)).mono_set (hO R hR) (fun p hp => hOV R hR p hp)
  refine h1.mono (inv_nonneg' hR) (le_of_eq ?_)
  rw [abs_of_pos (zpow_pos hR0 e), pow_zero, mul_one, mul_comm]

/-- **Homogeneous functions** of degree `m` on sets inside balls of radius `ρR`. -/
lemma homog [ProperSpace E] {h : E → ℝ} (hh : ContDiff ℝ 3 h) (m : ℕ) (hm : ∀ (c : ℝ) p, h (c • p) = c ^ m * h p) {ρ : ℝ}
    (hO : ∀ R, 32 ≤ R → IsOpen (O R)) (hOb : ∀ R, 32 ≤ R → ∀ p ∈ O R, ‖p‖ < ρ * R) :
    BdR O m 0 (fun _ => h) := by
  refine of_scale isOpen_univ hh.contDiffOn (isCompact_closedBall (0 : E) ρ) (subset_univ _)
    Metric.isOpen_ball Metric.ball_subset_closedBall m hO (fun R hR p hp => ?_) (fun R hR p _ => ?_)
  · have hR0 : 0 < R := by linarith
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0),
      inv_mul_lt_iff₀ hR0, mul_comm]
    exact hOb R hR p hp
  · have hR0 : 0 < R := by linarith
    have := hm R (R⁻¹ • p)
    rw [smul_smul, mul_inv_cancel₀ hR0.ne', one_smul] at this
    rw [this, zpow_natCast]

end BdR

/-- **Uniform bounds for power series**: the coefficient of `tⁿ` has `BdR O (e + 2n) k`. -/
def BdT (O : ℝ → Set E) (e : ℤ) (k : ℕ) (f : ℝ → E → T3) : Prop :=
  ∀ n : Fin 3, BdR O (e + 2 * (n : ℕ)) k (fun R p => f R p n)

namespace BdT

variable {O : ℝ → Set E} {e e' : ℤ} {k k' : ℕ} {f g : ℝ → E → T3}

lemma mono (hf : BdT O e k f) (he : e ≤ e') (hk : k ≤ k') : BdT O e' k' f := fun n =>
  (hf n).mono (by linarith) hk

lemma congr (hf : BdT O e k f) (h : ∀ R, 32 ≤ R → ∀ p ∈ O R, f R p = g R p) : BdT O e k g := fun n =>
  (hf n).congr fun R hR p hp => by rw [h R hR p hp]

lemma add (hf : BdT O e k f) (hg : BdT O e k g) : BdT O e k (fun R p => f R p + g R p) := fun n =>
  (hf n).add (hg n)

lemma smul (hf : BdT O e k f) (c : ℝ) : BdT O e k (fun R p => c • f R p) := fun n => (hf n).const_mul c

lemma sum {ι : Type} (s : Finset ι) {F : ι → ℝ → E → T3} (hO : ∀ R, 32 ≤ R → IsOpen (O R))
    (h : ∀ i ∈ s, BdT O e k (F i)) : BdT O e k (fun R p => ∑ i ∈ s, F i R p) := fun n => by
  have := BdR.sum s hO (F := fun i R p => F i R p n) (fun i hi => h i hi n)
  refine this.congr fun R _ p _ => ?_
  exact (T3.finset_sum_apply s (fun i => F i R p) n).symm

lemma mul (hf : BdT O e k f) (hg : BdT O e' k' g) :
    BdT O (e + e') (k + k') (fun R p => f R p * g R p) := by
  intro n
  have t : ∀ a b : Fin 3, (a : ℕ) + b = n → BdR O (e + e' + 2 * (n : ℕ)) (k + k')
      (fun R p => f R p a * g R p b) := fun a b hab => ((hf a).mul (hg b)).of_eq (by rw [← hab]; push_cast; ring)
  fin_cases n
  · exact (t 0 0 rfl).congr fun R _ p _ => by simp
  · exact ((t 0 1 rfl).add (t 1 0 rfl)).congr fun R _ p _ => by simp
  · exact (((t 0 2 rfl).add (t 1 1 rfl)).add (t 2 0 rfl)).congr fun R _ p _ => by simp

/-- A series whose coefficient of `tⁿ` is `cₙ φⁿ`, `φ` with `BdR O 2 0` (the phases `exp(tφ ad_X)`). -/
lemma phase (hO : ∀ R, 32 ≤ R → IsOpen (O R)) {φ : ℝ → E → ℝ} (hφ : BdR O 2 0 φ) (c : Fin 3 → ℝ) :
    BdT O 0 0 (fun R p => T3.mk fun n => c n * φ R p ^ (n : ℕ)) := fun n => by
  have := (BdR.pow hO hφ n).const_mul (c n)
  exact (this.of_eq (by ring)).of_eqk (by simp)

lemma prod3 {F : Fin 3 → ℝ → E → T3} {es : Fin 3 → ℤ} {ks : Fin 3 → ℕ}
    (h : ∀ b, BdT O (es b) (ks b) (F b)) :
    BdT O (es 0 + es 1 + es 2) (ks 0 + ks 1 + ks 2) (fun R p => ∏ b, F b R p) := by
  have := ((h 0).mul (h 1)).mul (h 2)
  exact this.congr fun R _ p _ => by rw [Fin.prod_univ_three]

end BdT

end YMFlow.M3.Proofs.Annulus
