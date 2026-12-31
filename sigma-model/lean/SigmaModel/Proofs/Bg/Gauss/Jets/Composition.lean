module

public import SigmaModel.Proofs.Bg.Gauss.Jets.Basic

/-!
# Composition of factorial jets

The chain rule in scaled coordinates at L1826–L1883, including the small
derivative bound used at L1866–L1868 and L6996–L6998.
-/

public section

namespace SigmaModel.Bg

open Set

section
variable {U V W : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma norm_derivative_le_factorial_mul_jet {r j : ℕ} (hj : j ≤ r) (f : V → W) (x : V) :
    ‖iteratedFDeriv ℝ j f x‖ ≤ j.factorial * jetNorm r f x := by
  have h : ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖ ≤ jetNorm r f x :=
    Finset.single_le_sum (f := fun j => ((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖)
      (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have h0 : (0 : ℝ) < j.factorial := by positivity
  calc _ = j.factorial * (((j.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ j f x‖) := by field_simp
    _ ≤ _ := by gcongr

/-- Local form of Mathlib's chain rule bound. -/
private lemma norm_iteratedFDeriv_comp_le_at {n : ℕ} {g : U → V} {f : V → W} {x : U}
    (hg : ContDiffAt ℝ n g x) (hf : ContDiffAt ℝ n f (g x))
    {C D : ℝ} (hC : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ n.factorial * C * D ^ n := by
  obtain ⟨t, ht, hft⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨s, hs, hgs⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨t', ht't, ht'o, hxt'⟩ := mem_nhds_iff.1 ht
  have hs2 : s ∩ g ⁻¹' t' ∈ nhds x :=
    Filter.inter_mem hs (hg.continuousAt.preimage_mem_nhds (ht'o.mem_nhds hxt'))
  obtain ⟨s', hs's, hs'o, hxs'⟩ := mem_nhds_iff.1 hs2
  rw [← iteratedFDerivWithin_of_isOpen n hs'o hxs']
  refine norm_iteratedFDerivWithin_comp_le (N := n) (t := t') (hft.mono ht't)
    (hgs.mono fun y hy => (hs's hy).1) le_rfl
    ht'o.uniqueDiffOn hs'o.uniqueDiffOn (fun y hy => (hs's hy).2) hxs' ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ht'o hxt']
    exact hC i hi
  · intro i h1 hi
    rw [iteratedFDerivWithin_of_isOpen i hs'o hxs']
    exact hD i h1 hi

end

theorem JetNormComp.proof : JetNormComp.Stmt := by
  intro r
  refine ⟨∑ n ∈ Finset.range (r + 1), (r.factorial : ℝ) * (r.factorial : ℝ) ^ r, by positivity, ?_⟩
  intro U V W _ _ _ _ _ _ g f x hg hf
  set J := jetNorm r (fun u => g u - g x) x
  have hJ : 0 ≤ J := JetNormNonneg.proof _ _ _
  have hF := JetNormNonneg.proof r f (g x)
  have h1f : (1 : ℝ) ≤ r.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
  have hDer : ∀ i, 1 ≤ i → i ≤ r →
      ‖iteratedFDeriv ℝ i g x‖ ≤ ((r.factorial : ℝ) * (1 + J)) ^ i := by
    intro i hi hir
    have h := norm_derivative_le_factorial_mul_jet hir (fun u => g u - g x) x
    have e : iteratedFDeriv ℝ i (fun u => g u - g x) x = iteratedFDeriv ℝ i g x := by
      have hir' : (i : WithTop ℕ∞) ≤ r := by exact_mod_cast hir
      have := iteratedFDeriv_sub_apply (f := g) (g := fun _ => g x)
        (hg.of_le hir') contDiffAt_const
      rw [show (fun u => g u - g x) = g - fun _ => g x from rfl, this,
        iteratedFDeriv_const_of_ne (by omega)]
      simp
    rw [e] at h
    refine h.trans ?_
    calc (i.factorial : ℝ) * J ≤ r.factorial * (1 + J) := by
          gcongr
          linarith
      _ ≤ _ := le_self_pow₀ (by nlinarith) (by omega)
  change ∑ n ∈ Finset.range (r + 1),
    ((n.factorial : ℝ)⁻¹) * ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ _
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  have hnr : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hnr' : (n : WithTop ℕ∞) ≤ r := by exact_mod_cast hnr
  have h := norm_iteratedFDeriv_comp_le_at (n := n) (C := r.factorial * jetNorm r f (g x))
    (D := r.factorial * (1 + J)) (hg.of_le hnr')
    (hf.of_le hnr')
    (fun i hi => (norm_derivative_le_factorial_mul_jet (hi.trans hnr) f _).trans (by
      gcongr
      exact hi.trans hnr))
    fun i h1 hi => hDer i h1 (hi.trans hnr)
  calc
    _ ≤ ((n.factorial : ℝ)⁻¹) * (n.factorial * (r.factorial * jetNorm r f (g x)) *
        (r.factorial * (1 + J)) ^ n) := by gcongr
    _ = r.factorial * jetNorm r f (g x) * (r.factorial * (1 + J)) ^ n := by field_simp
    _ ≤ r.factorial * jetNorm r f (g x) * (r.factorial * (1 + J)) ^ r := by
        gcongr
        nlinarith
    _ = _ := by rw [mul_pow]; ring

theorem JetNormCompSmall.proof : JetNormCompSmall.Stmt := by
  intro r
  refine ⟨(r.factorial : ℝ) ^ 2, by positivity, ?_⟩
  intro U V W _ _ _ _ _ _ g f x a ε ha he he1 hg hf h1 h2 j hj hjr
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  set D : ℝ := max a (ε ^ (1 / (j : ℝ)))
  have hD0 : 0 ≤ D := ha.trans (le_max_left _ _)
  have hDj : D ^ j ≤ a ^ j + ε := by
    rcases max_cases a (ε ^ (1 / (j : ℝ))) with h | h
    · simp only [D, h.1]
      linarith
    · simp only [D, h.1]
      rw [← Real.rpow_natCast, ← Real.rpow_mul he, one_div_mul_cancel hj0, Real.rpow_one]
      have := pow_nonneg ha j
      linarith
  have hjr' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hjr
  have hJ := JetNormNonneg.proof r f (g x)
  have h := norm_iteratedFDeriv_comp_le_at (n := j) (C := r.factorial * jetNorm r f (g x))
    (D := D) (hg.of_le hjr') (hf.of_le hjr')
    (fun i hi => (norm_derivative_le_factorial_mul_jet (hi.trans hjr) f _).trans (by
      gcongr
      exact hi.trans hjr))
    (fun i h1i hij => by
      rcases h1i.eq_or_lt with rfl | h1i
      · rw [pow_one]
        exact h1.trans (le_max_left _ _)
      · refine (h2 i h1i (hij.trans hjr)).trans ?_
        have h3 : ε ≤ (ε ^ (1 / (j : ℝ))) ^ i := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul he]
          rcases he.eq_or_lt with rfl | hpos
          · positivity
          · conv_lhs => rw [← Real.rpow_one ε]
            refine Real.rpow_le_rpow_of_exponent_ge hpos he1 ?_
            rw [one_div, inv_mul_le_one₀ (by positivity)]
            exact_mod_cast hij
        exact h3.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) i))
  refine h.trans ?_
  have h4 : (j.factorial : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_le hjr
  calc _ ≤ (r.factorial : ℝ) * (r.factorial * jetNorm r f (g x)) * (a ^ j + ε) := by gcongr
    _ = _ := by ring

end SigmaModel.Bg
