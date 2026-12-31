module

public import Phi44Eps.Defs.Core.Kernels
public import Phi44Eps.Defs.S5.Volume
public import Mathlib.Data.PNat.Basic
import Phi44Eps.Proofs.Foundations.Fourier.BrillouinTorus
import Phi44Eps.Proofs.Foundations.Fourier.Lattice
import Phi44Eps.Proofs.Foundations.Fourier.Torus
import Phi44Eps.Proofs.Foundations.Fourier.TorusCharacter
import Phi44Eps.Proofs.Foundations.RiemannSums.Pair
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# Kernels on a large torus

* `tendsto_torusLaplaceKernel`: for a continuous function `F` the kernel of `F(-Δ)` on the torus converges at every site to that on `ℤ³`.
* `exists_tail_le`: if the kernels on the tori are nonnegative, their mass outside a large finite set is small, uniformly in the side of the torus. The paper (Step 2 of the proof of Lemma 15.7, `paper/phi44eps.tex`,
  line 5767) reads this off the periodisation. Here the mass is `F(0)` on every torus and on `ℤ³`, so convergence at finitely many sites suffices.
-/

public section

open MeasureTheory Filter Finset
open scoped Topology

namespace Phi44Eps.Proofs.CorrelationLimit

private theorem cos_torusRep_proj {N : ℕ} [NeZero N] (k : TorusSite N) (z : Site) :
    Real.cos (momentumDot (torusMomentum k) (torusRep (torusProj N z))) = Real.cos (momentumDot (torusMomentum k) z) := by
  have h := (Fourier.exp_momentumDot_torusRep k (torusProj N z)).trans (Fourier.exp_momentumDot_torusMomentum k z).symm
  simpa only [Complex.exp_ofReal_mul_I_re] using congrArg Complex.re h

private theorem cos_add_period (p : Space) (w z : Site) : Real.cos (momentumDot (p + (2 * Real.pi) • siteToSpace w) z) = Real.cos (momentumDot p z) := by
  have h : momentumDot (p + (2 * Real.pi) • siteToSpace w) z = momentumDot p z + ((∑ k, w k * z k : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [momentumDot, siteToSpace, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
    push_cast
    rw [sum_mul]
    exact congrArg _ (sum_congr rfl fun k _ => by ring)
  rw [h, Real.cos_add_int_mul_two_pi]

private theorem tendsto_seq {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) (z : Site) {Ns : ℕ → ℕ+} (hN : Tendsto Ns atTop atTop) :
    Tendsto (fun i => torusLaplaceKernel (Ns i) F (torusProj (Ns i) z)) atTop (𝓝 (laplaceKernel F z)) := by
  have hc := Fourier.continuous_comp_lapSymbol hF
  have hN' : Tendsto (fun i => (Ns i : ℕ)) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [hN.eventually_ge_atTop ⟨b + 1, b.succ_pos⟩] with i hi
    have h1 : b + 1 ≤ (Ns i : ℕ) := (PNat.coe_le_coe _ _).2 hi
    omega
  have h := pairRiemannSum (fun p => F (lapSymbol p.1) * Real.cos (momentumDot p.1 z)) ((hc.comp continuous_fst).mul (by unfold momentumDot; fun_prop))
    (fun p w w' => by simp only [Fourier.lapSymbol_add_period, cos_add_period]) (fun i => (Ns i : ℕ)) hN'
  have hpi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have h1 : (2 * Real.pi)⁻¹ ^ 6 * ∫ p in brillouinZone ×ˢ brillouinZone, F (lapSymbol p.1) * Real.cos (momentumDot p.1 z) = laplaceKernel F z := by
    have h2 := setIntegral_prod_mul (μ := (volume : Measure Space)) (ν := (volume : Measure Space)) (fun p => F (lapSymbol p) * Real.cos (momentumDot p z)) (fun _ => (1 : ℝ))
      brillouinZone brillouinZone
    simp only [mul_one] at h2
    rw [← Measure.volume_eq_prod] at h2
    rw [h2, setIntegral_const, measureReal_def, Fourier.volume_brillouinZone, ENNReal.toReal_ofReal (by positivity), laplaceKernel, smul_eq_mul, mul_one]
    field_simp
  rw [h1] at h
  refine h.congr fun i => ?_
  have hi : ((Ns i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Ns i).ne_zero
  simp only [sum_const, card_univ, Fintype.card_pi, ZMod.card, prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, torusLaplaceKernel, cos_torusRep_proj]
  rw [← mul_sum, ← mul_assoc]
  congr 1
  field_simp

/-- The kernels on the tori converge at every site. -/
theorem tendsto_torusLaplaceKernel {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) (z : Site) :
    Tendsto (fun n : ℕ+ => torusLaplaceKernel n F (torusProj n z)) atTop (𝓝 (laplaceKernel F z)) :=
  tendsto_of_seq_tendsto fun _ h => tendsto_seq hF z h

/-- A finite set of sites is in the cube of every large torus. -/
theorem eventually_cube (S : Finset Site) : ∀ᶠ n : ℕ+ in atTop, ∀ x ∈ S, InTorusCube n x := by
  obtain ⟨m, hm⟩ := FiniteSet.exists_subset_box S
  filter_upwards [eventually_ge_atTop (⟨2 * m + 1, Nat.succ_pos _⟩ : ℕ+)] with n hn x hx
  exact FiniteSet.inTorusCube_of_mem_box ((PNat.coe_le_coe _ _).2 hn) (hm hx)

/-- Sums over the sites of a torus whose representatives are in a finite subset `S` of the cube. -/
theorem sum_rep_mem {n : ℕ} [NeZero n] {S : Finset Site} (hS : ∀ x ∈ S, InTorusCube n x) (f : TorusSite n → ℝ) :
    ∑ x with torusRep x ∈ S, f x = ∑ y ∈ S, f (torusProj n y) := by
  refine sum_nbij' (fun x => torusRep x) (fun y => torusProj n y) (fun x hx => (mem_filter.1 hx).2) (fun y hy => mem_filter.2 ⟨mem_univ _, ?_⟩) (fun x _ => torusProj_torusRep x)
    (fun y hy => hS y hy) fun x _ => by rw [torusProj_torusRep]
  have h : torusRep (torusProj n y) = y := hS y hy
  rwa [h]

/-- **The tails of the kernels are small, uniformly in the torus.** -/
theorem exists_tail_le {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) (h0 : ∀ (n : ℕ+) (x : TorusSite n), 0 ≤ torusLaplaceKernel n F x) {η : ℝ} (hη : 0 < η) :
    ∃ S₀ : Finset Site, ∀ S, S₀ ⊆ S → ∀ᶠ n : ℕ+ in atTop, ∑ x : TorusSite n with torusRep x ∉ S, torusLaplaceKernel n F x ≤ η := by
  have hlim (S : Finset Site) : Tendsto (fun n : ℕ+ => ∑ y ∈ S, torusLaplaceKernel n F (torusProj n y)) atTop (𝓝 (∑ y ∈ S, laplaceKernel F y)) :=
    tendsto_finsetSum _ fun y _ => tendsto_torusLaplaceKernel hF y
  have htail (S : Finset Site) : ∀ᶠ n : ℕ+ in atTop, ∑ x : TorusSite n with torusRep x ∉ S, torusLaplaceKernel n F x = F 0 - ∑ y ∈ S, torusLaplaceKernel n F (torusProj n y) := by
    filter_upwards [eventually_cube S] with n hn
    rw [← (torusFourier n).2.2.2.2.2.2.1 F, ← sum_rep_mem hn, eq_sub_iff_add_eq, add_comm]
    exact sum_filter_add_sum_filter_not _ _ _
  have hpos (y : Site) : 0 ≤ laplaceKernel F y := ge_of_tendsto' (tendsto_torusLaplaceKernel hF y) fun n => h0 n _
  have hle (S : Finset Site) : ∑ y ∈ S, laplaceKernel F y ≤ F 0 := by
    refine le_of_tendsto (hlim S) ?_
    filter_upwards [htail S] with n hn
    have h1 : 0 ≤ ∑ x : TorusSite n with torusRep x ∉ S, torusLaplaceKernel n F x := sum_nonneg fun x _ => h0 n x
    linarith only [hn, h1]
  have hs : Summable (laplaceKernel F) := summable_of_sum_le hpos hle
  have hsum : HasSum (laplaceKernel F) (F 0) := by
    have h1 := latticeFourier.2.2.2.1 F hF hs 0
    have h2 : lapSymbol 0 = 0 := by simp [lapSymbol]
    rw [h2, Phi44Eps.latticeFourier] at h1
    simp only [momentumDot, PiLp.zero_apply, zero_mul, sum_const_zero, Complex.ofReal_zero, neg_zero, Complex.exp_zero, mul_one] at h1
    rw [← Complex.ofReal_tsum] at h1
    rw [← Complex.ofReal_injective h1]
    exact hs.hasSum
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1 (hsum.eventually_const_lt (sub_lt_self (F 0) hη))
  refine ⟨S₀, fun S hS => ?_⟩
  filter_upwards [htail S, (hlim S).eventually_const_lt (hS₀ S hS)] with n h1 h2
  linarith only [h1, h2]

end Phi44Eps.Proofs.CorrelationLimit
