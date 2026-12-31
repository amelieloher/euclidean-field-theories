module

public import Phi44.Statements.S1314.Kernel
import Phi44.Proofs.S7.Ref.Form
import Phi44.Proofs.S7.Ref.TorusDistance
import Phi44.Proofs.P1.DynExist.Series

/-!
# Fourier sums of kernels on growing tori

We extend each torus kernel by zero outside its centered representatives
and use the Poisson tail in line 4691 to dominate the spatial sum.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Phi44.Proofs.InfVol

/-- The spatial Fourier phase of (e.AR). -/
def phase (p : Fin 4 → ℝ) (x : Site) : ℂ :=
  Complex.exp (-(Complex.I * (momentumDot p x : ℂ)))

theorem norm_phase (p : Fin 4 → ℝ) (x : Site) : ‖phase p x‖ = 1 := by
  rw [phase, mul_comm, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_phase (x : Site) : Continuous (fun p => phase p x) := by
  unfold phase momentumDot
  fun_prop

/-- The lattice Fourier sum at a fixed time in (e.AR). -/
def latticeFourier (K : Site → ℝ) (p : Fin 4 → ℝ) : ℂ :=
  ∑' x, phase p x * (K x : ℂ)

/-- The torus Fourier sum at a fixed time in (e.AR). -/
def torusFourier {L : ℕ} [NeZero L] (K : TorusSite L → ℝ) (j : TorusSite L) : ℂ :=
  ∑ x, Complex.exp (-(Complex.I * (wavePhase j x : ℂ))) * (K x : ℂ)

theorem latticeFourier_bound {K : Site → ℝ} (hK : ∀ x, 0 ≤ K x) (hS : Summable K)
    (h₁ : ∑' x, K x ≤ 1) (p : Fin 4 → ℝ) : ‖latticeFourier K p‖ ≤ 1 := by
  have he (x : Site) : ‖phase p x * (K x : ℂ)‖ = K x := by
    rw [norm_mul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK x)]
  exact (norm_tsum_le_tsum_norm (hS.congr fun x => (he x).symm)).trans (by simpa only [he] using h₁)

theorem torusFourier_bound {L : ℕ} [NeZero L] {K : TorusSite L → ℝ} (hK : ∀ x, 0 ≤ K x)
    (h₁ : ∑ x, K x ≤ 1) (j : TorusSite L) : ‖torusFourier K j‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK _)] using h₁

/-- The Poisson tail in the sup norm is summable on the lattice. -/
theorem poissonTail_summable {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun x : Site => poissonTail (8 * t) (siteNormInf x)) := by
  let a (k : ℕ) := Real.exp (-(8 * t)) * (128 * t) ^ k / (k.factorial : ℝ)
  have ha : Summable a := by
    simpa only [a, mul_div_assoc] using (Real.summable_pow_div_factorial (128 * t)).mul_left (Real.exp (-(8 * t)))
  have ha₀ (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hterm (x : Site) (k : ℕ) :
      (if siteNormInf x ≤ k then Real.exp (-(8 * t)) * (8 * t) ^ k / (k.factorial : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ siteDistOne 0 x * a k := by
    split_ifs with hk
    · have hdist : siteDistOne 0 x ≤ 4 * k := by
        unfold siteDistOne
        simp only [Pi.zero_apply, zero_sub, Int.natAbs_neg]
        calc
          _ ≤ ∑ _ : Fin 4, k := Finset.sum_le_sum fun i _ =>
            (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans hk
          _ = _ := by simp
      have hp := pow_le_pow_of_le_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) ≤ 1 by norm_num) hdist
      calc
        _ = (1 / 2 : ℝ) ^ (4 * k) * a k := by
          dsimp only [a]
          rw [pow_mul]
          have he : ((1 / 2 : ℝ) ^ 4 * (128 * t)) = 8 * t := by ring
          rw [← he, mul_pow]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hp (ha₀ k)
    · positivity
  refine Summable.of_nonneg_of_le (fun x => tsum_nonneg fun k => by split_ifs <;> positivity)
    (fun x => ?_) ((DynExist.summable_half_pow_siteDist 0).mul_right (∑' k, a k))
  rw [poissonTail, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (hterm x) ?_ (ha.mul_left _)
  exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (hterm x) (ha.mul_left _)

private def representative {L : ℕ} (x : TorusSite L) : Site := fun k => (x k).valMinAbs

private theorem toTorusSite_representative {L : ℕ} (x : TorusSite L) :
    toTorusSite L (representative x) = x := funext fun k => ZMod.coe_valMinAbs (x k)

private theorem representative_injective {L : ℕ} :
    Function.Injective (representative (L := L)) := fun x y h => by
  rw [← toTorusSite_representative x, ← toTorusSite_representative y, h]

private theorem representative_eq_of_large {L : ℕ} [NeZero L] (x : Site)
    (h : 2 * siteNormInf x < L) :
    representative (toTorusSite L x) = x := by
  funext k
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨rfl, ?_⟩
  have h₁ : 2 * (x k).natAbs < L :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ k))) h
  have h₂ : (2 : ℤ) * ((x k).natAbs : ℤ) < L := by exact_mod_cast h₁
  rw [Int.natCast_natAbs] at h₂
  have hl := le_abs_self (x k)
  have hu := neg_le_abs (x k)
  change -(L : ℤ) < x k * 2 ∧ x k * 2 ≤ L
  omega

private theorem siteNormInf_representative {L : ℕ} [NeZero L] (x : TorusSite L) :
    siteNormInf (representative x) = torusDistInf x 0 := by
  simp only [siteNormInf, representative, torusDistInf, Pi.zero_apply, cdist_eq_valMinAbs, sub_zero]

/-- At reduced lattice sites the two Fourier phases agree. -/
theorem phase_toTorusSite {L : ℕ} [NeZero L] (j : TorusSite L) (x : Site) :
    phase (torusMomentumBZ j) x = Complex.exp (-(Complex.I * (wavePhase j (toTorusSite L x) : ℂ))) := by
  have hpos : Complex.exp (Complex.I * (momentumDot (torusMomentumBZ j) x : ℂ)) =
      formWave j (toTorusSite L x) := by
    let z : ℤ := ∑ k, (j k).valMinAbs * x k
    have hz : momentumDot (torusMomentumBZ j) x = 2 * Real.pi * (z : ℝ) / L := by
      simp only [momentumDot, torusMomentumBZ, z, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hz, formWave_char, ← show (z : ZMod L) = ∑ k, j k * (toTorusSite L x k) by
      simp only [z, Int.cast_sum, Int.cast_mul, ZMod.coe_valMinAbs, toTorusSite], ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  simpa only [phase, Complex.exp_neg, formWave, mul_comm Complex.I] using congrArg Inv.inv hpos

private def supportedFourier {L : ℕ} [NeZero L] (K : TorusSite L → ℝ)
    (j : TorusSite L) (x : Site) : ℂ := by
  classical
  exact if x ∈ Set.range (representative (L := L))
    then phase (torusMomentumBZ j) x * (K (toTorusSite L x) : ℂ) else 0

private theorem supportedFourier_eq {L : ℕ} [NeZero L] (K : TorusSite L → ℝ) (j : TorusSite L) :
    ∑' x, supportedFourier K j x = torusFourier K j := by
  classical
  have hf : Function.support (supportedFourier K j) ⊆ Set.range (representative (L := L)) := by
    intro x hx
    by_contra hn
    exact hx (by simp only [supportedFourier, ite_eq_right hn])
  rw [← representative_injective.tsum_eq hf, tsum_fintype, torusFourier]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [supportedFourier, Set.mem_range_self, ite_eq_left, phase_toTorusSite, toTorusSite_representative]

/-- Fixed-time convergence of the spatial Fourier sums from line 4691. -/
theorem tendsto_torusFourier {L : ℕ → ℕ} [∀ M, NeZero (L M)] (hL : Tendsto L atTop atTop)
    {t B : ℝ} (ht : 0 ≤ t) {Ks : ∀ M, TorusSite (L M) → ℝ} {K : Site → ℝ}
    {js : ∀ M, TorusSite (L M)} {p : Fin 4 → ℝ}
    (hp : Tendsto (fun M => torusMomentumBZ (js M)) atTop (𝓝 p))
    (hlim : ∀ x, Tendsto (fun M => Ks M (toTorusSite (L M) x)) atTop (𝓝 (K x)))
    (hb : ∀ᶠ M in atTop, ∀ x, 0 ≤ Ks M x ∧
      Ks M x ≤ Real.exp (B * t) * poissonTail (8 * t) (torusDistInf x 0)) :
    Tendsto (fun M => torusFourier (Ks M) (js M)) atTop (𝓝 (latticeFourier K p)) := by
  classical
  simp only [← supportedFourier_eq, latticeFourier]
  apply tendsto_tsum_of_dominated_convergence ((poissonTail_summable ht).mul_left (Real.exp (B * t)))
  · intro x
    have hm : ∀ᶠ M in atTop, x ∈ Set.range (representative (L := L M)) :=
      (hL.eventually_gt_atTop (2 * siteNormInf x)).mono fun M hM =>
        ⟨toTorusSite (L M) x, representative_eq_of_large x hM⟩
    refine (((continuous_phase x).continuousAt.tendsto.comp hp).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim x))).congr' ?_
    exact hm.mono fun M hM => by
      change phase (torusMomentumBZ (js M)) x * (Ks M (toTorusSite (L M) x) : ℂ) = supportedFourier (Ks M) (js M) x
      rw [supportedFourier, ite_eq_left hM]
  · filter_upwards [hb] with M hM
    intro x
    by_cases hx : x ∈ Set.range (representative (L := L M))
    · obtain ⟨z, rfl⟩ := hx
      rw [supportedFourier, ite_eq_left (Set.mem_range_self z), norm_mul, norm_phase, one_mul, Complex.norm_real,
        Real.norm_eq_abs, toTorusSite_representative, abs_of_nonneg (hM z).1, siteNormInf_representative]
      exact (hM z).2
    · rw [supportedFourier, ite_eq_right hx, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun k => by split_ifs <;> positivity)

end Phi44.Proofs.InfVol
