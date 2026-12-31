module

public import SigmaModel.Proofs.Mob.RadialReduction.PolynomialStability
public import SigmaModel.Proofs.Mob.RadialReduction.Contraction

/-! L5188–L5191. The radial test may be replaced by a polynomial of the bounded reference. -/

public section

namespace SigmaModel.MobRadialReduction

open MeasureTheory Bg
open scoped ENNReal NNReal

/-- High moment bounds on a probability space also hold at lower moments. -/
theorem spinLpLe_moment_le {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p q : ℝ≥0} (hpq : p ≤ q)
    {f : Ω → E} {C : ℝ} (h : SpinLpLe μ q f C) :
    SpinLpLe μ p f C :=
  ⟨h.1,(eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hpq)).trans h.2⟩

/-- The approximation loses the Taylor remainder and a fixed multiple of the
reference substitution error. Its coefficients and required moment multiplier
are selected before the moment or probability space. -/
theorem radial_approximate_reference {n : ℕ} {Ψ : Amb n → Amb n} {ψ : ℝ → ℝ}
    (hΨ : MobRadialTest Ψ ψ) (r : ℕ) :
    ∃ (a : ℕ → ℝ) (C : ℝ) (D : ℕ), 0 ≤ C ∧ 1 ≤ D ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (p : ℝ≥0), 1 ≤ p →
      ∀ (f v : Ω → Amb n), StronglyMeasurable f → StronglyMeasurable v →
      ∀ R δ ε : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        (∀ q, ‖v q‖ ≤ R) →
        SpinLpLe μ (p*D) (fun q => ‖f q‖-1) δ →
        SpinLpLe μ (p*D) (fun q => ‖f q-v q‖) ε →
        SpinLpLe μ p (fun q => Ψ (f q) -
          ∑ j ∈ Finset.range (r+1), a j • radialContract n j (tensorPow (2*j+1) (v q)))
          (C*δ^(r+1)+(∑ j ∈ Finset.range (r+1),
            |a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j))))*ε) := by
  obtain ⟨c,C,d,hC,happrox⟩ := radial_polynomial_lp hΨ r
  obtain ⟨a,heq⟩ := radial_polynomial_tensor (n := n) r c
  let D := max (r+1+d) (2*r+1)
  refine ⟨a,C,D,hC,by dsimp [D]; omega,?_⟩
  intro Ω _ μ _ p hp f v hf hv R δ ε hR hδ hδ₁ hε hε₁ hV hlen href
  have hmoment₁ : p*(r+1:ℕ) ≤ p*D := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show r+1 ≤ D by dsimp [D]; omega)) (by positivity)
  have hmoment₂ : p*(r+1+d:ℕ) ≤ p*D := mul_le_mul_of_nonneg_left
    (by exact_mod_cast (le_max_left (r+1+d) (2*r+1))) (by positivity)
  have hTaylor := happrox μ p hp f hf δ hδ hδ₁
    (by simpa only [Nat.cast_add,Nat.cast_one] using spinLpLe_moment_le hmoment₁ hlen)
    (by simpa only [Nat.cast_add,Nat.cast_one] using spinLpLe_moment_le hmoment₂ hlen)
  let P := fun x : Amb n => ∑ j ∈ Finset.range (r+1), a j • (‖x‖^2)^j • x
  have hP (x : Amb n) : P x =
      ∑ j ∈ Finset.range (r+1), a j • radialContract n j (tensorPow (2*j+1) x) := by
    simp only [P,radialContract_power]
  have hTaylor' : SpinLpLe μ p (fun q => Ψ (f q)-P (f q)) (C*δ^(r+1)) := by
    simpa only [← hP,heq] using hTaylor
  have hsub (j : ℕ) (hj : j ∈ Finset.range (r+1)) :
      SpinLpLe μ p (fun q => ‖f q‖^(2*j) • f q-‖v q‖^(2*j) • v q)
        (2*((2*j+1:ℝ)*(R+1)^(2*j))*ε) := by
    have hdj : 2*j+1 ≤ D := by
      have := Finset.mem_range.mp hj
      dsimp [D]
      omega
    have hm₁ : p ≤ p*D := by
      have hd' : (1:ℝ≥0) ≤ D := by exact_mod_cast (show 1 ≤ D by dsimp [D]; omega)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd' (by positivity)
    have hm₂ : p*(2*j+1:ℝ≥0) ≤ p*D :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdj) (by positivity)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      radial_monomial_lp p hp (2*j) hR hε hε₁ f v hf hv hV
        (spinLpLe_moment_le hm₁ href)
        (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using spinLpLe_moment_le hm₂ href)
  let K := ∑ j ∈ Finset.range (r+1), |a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j)))
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => by positivity
  have hS (j : ℕ) (hj : j ∈ Finset.range (r+1)) :
      SpinLpLe μ p (fun q => a j • (‖f q‖^(2*j) • f q-‖v q‖^(2*j) • v q))
        (|a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j))*ε)) := by
    have hh := hsub j hj
    refine ⟨hh.1.const_smul (a j),?_⟩
    change eLpNorm (a j • (fun q => ‖f q‖^(2*j) • f q-‖v q‖^(2*j) • v q))
      (p:ℝ≥0∞) μ ≤ _
    rw [eLpNorm_const_smul,← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact mul_le_mul_right hh.2 _
  have hpoly := SpinGrouped.lp_finsetSum hp (fun j hj => by positivity) hS
  have he : (∑ j ∈ Finset.range (r+1), |a j| * (2*((2*j+1:ℝ)*(R+1)^(2*j))*ε)) =
      K*ε := by simp only [K,Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
  rw [he] at hpoly
  have hpoly' : SpinLpLe μ p (fun q => P (f q)-P (v q)) (K*ε) := by
    convert hpoly using 1
    funext q
    simp only [P,← pow_mul,smul_sub,Finset.sum_sub_distrib]
  have hh := SpinPredictionBounds.lp_sub_triangle hp (by positivity) (by positivity)
    (show SpinLpLe μ p (Ψ ∘ f - P ∘ f) (C*δ^(r+1)) from hTaylor')
    (show SpinLpLe μ p (P ∘ f - P ∘ v) (K*ε) from hpoly')
  rw [show Ψ ∘ f - P ∘ f + (P ∘ f - P ∘ v) = Ψ ∘ f - P ∘ v by abel] at hh
  change SpinLpLe μ p _ (C*δ^(r+1)+K*ε)
  convert hh using 1
  funext q
  change _ = Ψ (f q)-P (v q)
  rw [hP]

end SigmaModel.MobRadialReduction



