module

public import Phi44.Proofs.S7.Capacity.Symbol
public import Phi44.Statements.Foundations.Fnd.Fourier
import Phi44.Proofs.S7.Capacity.ClearedBound
import Phi44.Proofs.S7.Capacity.SymbolBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Holomorphy of the periodic extension

Paper lines 1058–1064. A translated centered chart contains a neighborhood
of each momentum on the open strip. On that chart the already bounded
denominator and noncentral eigenvalues can be inverted holomorphically.
-/

open Filter Metric Complex Finset
open scoped Topology BigOperators

namespace Phi44.Proofs

private theorem capacity_centered_real (a : ℝ) :
    ∃ n : ℤ, |a + (n : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
  let m := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  have hlo := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le ((a + Real.pi) / (2 * Real.pi)))
  have hhi := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one ((a + Real.pi) / (2 * Real.pi)))
  refine ⟨-m, abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [Int.cast_neg]
    nlinarith only [hlo]
  · rw [Int.cast_neg]
    nlinarith only [hhi]

/-- Every momentum has a translated representative at distance at most
its imaginary part from the real centered cube. -/
public theorem capacity_center_momentum (q : Fin 4 → ℂ) :
    ∃ (n : Site) (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) ∧
      ∀ j, ‖capacityMomentumShift q n j - (x j : ℂ)‖ = |(q j).im| := by
  choose n hn using fun j : Fin 4 => capacity_centered_real (q j).re
  let x (j : Fin 4) := (q j).re + (n j : ℝ) * (2 * Real.pi)
  refine ⟨n, x, hn, fun j => ?_⟩
  have he : capacityMomentumShift q n j - (x j : ℂ) = ((q j).im : ℂ) * I := by
    simp only [capacityMomentumShift, x, ofReal_add, ofReal_mul, ofReal_intCast, ofReal_ofNat,
      add_sub_add_right_eq_sub]
    exact sub_eq_of_eq_add ((Complex.re_add_im (q j)).symm.trans (add_comm _ _))
  rw [he, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

private theorem capacity_weight_differentiable (b : ℕ) (k : Site) (q : Fin 4 → ℂ) :
    DifferentiableAt ℂ (fun q => complexAliasWeight b q k) q := by
  unfold complexAliasWeight
  have hf (j : Fin 4) : DifferentiableAt ℂ
      (fun z => complexAliasFactor b (complexAliasMomentum b z k j)) q := by
    apply (complexAliasFactor_analytic b _).differentiableAt.comp q
    unfold complexAliasMomentum
    fun_prop
  have hh := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
    (fun j _ => (hf j).hasFDerivAt)
  simpa only [Finset.prod_apply] using hh.differentiableAt

private theorem capacity_chart_differentiable {b s N : ℕ} [NeZero b] [NeZero s] [NeZero N]
    (hb : Odd b) (τ ν t : ℝ) (F : Matrix (TorusSite N) (TorusSite N) ℝ)
    (g : (Fin 4 → ℂ) → ℂ) (hg : ∀ p n, g (capacityMomentumShift p n) = g p)
    (hgD : Differentiable ℂ g)
    {q : Fin 4 → ℂ} (hLdiff : ∀ k, DifferentiableAt ℂ (fun p => capacityScaledAlias b s τ ν t F p k) q)
    (hnon : ∀ᶠ p in 𝓝 q, ∀ k ∈ (centredBlock b).erase 0, capacityScaledAlias b s τ ν t F p k ≠ 0)
    (hden : capacityExtensionDenominator ((centredBlock b).erase 0) 0
      (complexAliasWeight b q) (capacityScaledAlias b s τ ν t F q) ≠ 0) :
    DifferentiableAt ℂ (capacityExtensionSymbol b s τ ν t F g) q := by
  let A := (centredBlock b).erase 0
  let L (k : Site) (p : Fin 4 → ℂ) := capacityScaledAlias b s τ ν t F p k
  let f (k : Site) (p : Fin 4 → ℂ) := complexAliasWeight b p k
  let u (k : Site) (p : Fin 4 → ℂ) := g (complexAliasMomentum b p k)
  let n (p : Fin 4 → ℂ) := u 0 p * f 0 p + L 0 p * ∑ k ∈ A, u k p * f k p / L k p
  let D (p : Fin 4 → ℂ) := capacityExtensionDenominator A 0 (fun k => f k p) (fun k => L k p)
  have hu (k : Site) : DifferentiableAt ℂ (u k) q := by
    have hp : Differentiable ℂ (fun p => complexAliasMomentum b p k) := by
      unfold complexAliasMomentum
      fun_prop
    exact hgD.differentiableAt.comp q hp.differentiableAt
  have hf (k : Site) : DifferentiableAt ℂ (f k) q := capacity_weight_differentiable b k q
  have hnum : DifferentiableAt ℂ n q := by
    unfold n
    apply ((hu 0).mul (hf 0)).add ((hLdiff 0).mul _)
    apply DifferentiableAt.fun_sum
    intro k hk
    simp only [div_eq_mul_inv]
    exact ((hu k).fun_mul (hf k)).fun_mul ((hLdiff k).fun_inv (hnon.self_of_nhds k hk))
  have hD : DifferentiableAt ℂ D q := by
    unfold D capacityExtensionDenominator
    apply ((hf 0).pow 2).add ((hLdiff 0).mul _)
    apply (differentiableAt_const (1 : ℂ)).add
    apply DifferentiableAt.fun_sum
    intro k hk
    simp only [div_eq_mul_inv]
    exact ((hf k).fun_pow 2).fun_mul ((hLdiff k).fun_inv (hnon.self_of_nhds k hk))
  apply ((hnum.mul (hD.inv hden)) : DifferentiableAt ℂ _ q).congr_of_eventuallyEq
  filter_upwards [hnon] with p hp
  exact (capacityExtensionSymbol_eq_centered hb τ ν t F g hg p hp).trans (div_eq_mul_inv _ _)

/-- Strip holomorphy and a uniform bound for the tested extension symbol.
The test hypotheses are checked only on the centered charts. -/
public theorem capacity_extension_symbol_analytic :
    ∃ ρ σ B : ℝ, 0 < ρ ∧ 0 < σ ∧ 0 < B ∧
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b s N : ℕ) [NeZero b] [NeZero s] [NeZero N], Odd b → Odd s → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ), 0 ≤ ε →
      (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |F 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      ∀ (g : (Fin 4 → ℂ) → ℂ), (∀ p n, g (capacityMomentumShift p n) = g p) →
      Differentiable ℂ g → ∀ M ≥ (0 : ℝ),
      (∀ (x : Fin 4 → ℝ) (q : Fin 4 → ℂ), (∀ j, |x j| ≤ Real.pi) →
        (∀ j, ‖q j - (x j : ℂ)‖ ≤ 1 / 256) → ∀ k ∈ centredBlock b,
        ‖g (complexAliasMomentum b q k)‖ ≤ M * (1 + capacityOffsetSize k) ^ (3 / 2 : ℝ)) →
      ∀ q ∈ complexStrip (2 * ρ),
        DifferentiableAt ℂ (capacityExtensionSymbol b s τ ν t F g) q ∧
        ‖capacityExtensionSymbol b s τ ν t F g q‖ ≤ B * M := by
  obtain ⟨σ, c, C, hσ, hc, hC, hbound⟩ := capacity_extension_denominator_strip
  obtain ⟨B, hB, htest⟩ := capacity_extension_symbol_bound hc hC
  obtain ⟨r₀, hr₀, hdiff⟩ := periodicRefPrecision_differentiable_bounded
  let ρ := min (σ / 4) (min (r₀ / 4) (1 / 1024))
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hρσ : 2 * ρ < σ := by
    have : ρ ≤ σ / 4 := min_le_left _ _
    linarith only [this, hσ]
  have hρr : 2 * ρ < r₀ := by
    have : ρ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [this, hr₀]
  have hρ' : 2 * ρ ≤ 1 / 256 := by
    have : ρ ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [this]
  refine ⟨ρ, σ, B, hρ, hσ, hB, ?_⟩
  intro r hr
  obtain ⟨K, hK, hstrip⟩ := hbound r hr
  refine ⟨K, hK, ?_⟩
  intro b s N _ _ _ hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF g hg hgD M hM htest' q hq
  let H := capacityExtensionSymbol b s τ ν t F g
  obtain ⟨n, x, hx, hxq⟩ := capacity_center_momentum q
  let z := capacityMomentumShift q n
  have hz (j : Fin 4) : ‖z j - (x j : ℂ)‖ < 2 * ρ := (hxq j).trans_lt (hq j)
  have hdata (p : Fin 4 → ℂ) (hp : ∀ j, ‖p j - (x j : ℂ)‖ ≤ σ) :=
    hstrip b s N hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF x hx p hp
  have hd := hdata z (fun j => (hz j).le.trans hρσ.le)
  have hnot (p : Fin 4 → ℂ) (hp : ∀ j, ‖p j - (x j : ℂ)‖ ≤ σ)
      (k : Site) (hk : k ∈ (centredBlock b).erase 0) : capacityScaledAlias b s τ ν t F p k ≠ 0 := by
    have hk' := cap_centered_alias_noncentral_ge (ne_of_mem_erase hk)
    exact norm_pos_iff.mp (hc.trans_le ((le_mul_of_one_le_right hc.le hk').trans ((hdata p hp).2.1 k hk)))
  have hnear : ∀ᶠ p : Fin 4 → ℂ in 𝓝 z, ∀ j, ‖p j - (x j : ℂ)‖ ≤ σ := by
    rw [eventually_all]
    intro j
    have hcont : Continuous fun p : Fin 4 → ℂ => ‖p j - (x j : ℂ)‖ :=
      ((continuous_apply j).sub continuous_const).norm
    exact (hcont.continuousAt.eventually_lt continuousAt_const ((hz j).trans hρσ)).mono
      fun _ h => h.le
  have hden : capacityExtensionDenominator ((centredBlock b).erase 0) 0
      (complexAliasWeight b z) (capacityScaledAlias b s τ ν t F z) ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 512).trans_le (hd.2.2.trans (re_le_norm _)))
  have hLdiff (k : Site) : DifferentiableAt ℂ (fun p => capacityScaledAlias b s τ ν t F p k) z := by
    let T (p : Fin 4 → ℂ) : ℂ × ℂ × (Fin 4 → ℂ) := (ν, t, complexAliasMomentum b p k)
    have hT : Differentiable ℂ T := by unfold T complexAliasMomentum; fun_prop
    have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne _)
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.le, (le_mul_of_one_le_left ht.le (one_le_pow₀ hb₁)).trans hm⟩
    have hi (j : Fin 4) : |((T z).2.2 j).im| < r₀ := by
      have hh := (abs_im_le_norm (z j - (x j : ℂ))).trans_lt (hz j)
      rw [sub_im, ofReal_im, sub_zero] at hh
      change |((z j + (k j : ℂ) * (2 * Real.pi)) / (b : ℂ)).im| < r₀
      rw [← ofReal_natCast, div_ofReal_im]
      have hreal : ((k j : ℂ) * (2 * Real.pi)).im = 0 := by simp
      rw [add_im, hreal, add_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      exact ((div_le_self (abs_nonneg _) hb₁).trans_lt hh).trans hρr
    have h := (hdiff s hs τ hτ ν hν t ht' (T z)
      (by change ‖(ν : ℂ) - (ν : ℂ)‖ < r₀; simpa only [sub_self, norm_zero] using hr₀)
      (by change ‖(t : ℂ) - (t : ℂ)‖ < r₀; simpa only [sub_self, norm_zero] using hr₀) hi).1
    have hp : Differentiable ℂ (fun p => complexAliasMomentum b p k) := by
      unfold complexAliasMomentum
      fun_prop
    exact ((h.comp z hT.differentiableAt).add
      ((capacityPerturbationSymbol_differentiable F |>.comp hp).differentiableAt)).const_mul _
  have hHz : DifferentiableAt ℂ H z :=
    capacity_chart_differentiable hb τ ν t F g hg hgD hLdiff (hnear.mono hnot) hden
  have hn : Differentiable ℂ (fun p => capacityMomentumShift p n) := by
    unfold capacityMomentumShift
    fun_prop
  refine ⟨?_, ?_⟩
  · exact (hHz.comp q hn.differentiableAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun p => (capacityExtensionSymbol_translate τ ν t F g hg p n).symm))
  · rw [← capacityExtensionSymbol_translate τ ν t F g hg q n]
    exact htest b s N hb τ ν t F g hg x z hx (fun j => (hz j).le.trans hρ') hd.1 hd.2.1 hd.2.2
      M hM (htest' x z hx (fun j => (hz j).le.trans hρ'))

end Phi44.Proofs
