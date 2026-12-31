module

public import Phi44.Proofs.S7.Capacity.FullDenominator
public import Phi44.Proofs.S7.Capacity.Perturbation
public import Phi44.Proofs.S7.Capacity.ScaledPrecision
import Phi44.Proofs.S7.Capacity.ClearedBound
import Phi44.Proofs.S7.Ref.RealSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex strip estimates for the extension denominator

Paper lines 1058–1062. The width is absolute. Making the fine-scale
perturbation small enough on that strip requires a lower bound for
the blocking factor depending on its exponential rate.
-/

open Complex Finset Metric
open scoped BigOperators

namespace Phi44.Proofs

/-- The extension uses the reference precision plus the Fourier polynomial
of its perturbation, evaluated at a fine alias and rescaled by the block side. -/
@[expose] public noncomputable def capacityScaledAlias {N : ℕ} [NeZero N]
    (b s : ℕ) [NeZero s] (τ ν t : ℝ)
    (F : Matrix (TorusSite N) (TorusSite N) ℝ) (q : Fin 4 → ℂ) (k : Site) : ℂ :=
  let p := complexAliasMomentum b q k
  (b : ℂ) ^ 2 * (periodicRefPrecision s τ ν t p + capacityPerturbationSymbol F p)

private theorem capacity_precision_real {s : ℕ} [NeZero s] (hs : Odd s)
    {τ ν t : ℝ} (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (ht : 0 < t) (p : Fin 4 → ℝ) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ periodicRefPrecision s τ ν t (fun j => (p j : ℂ)) = ℓ := by
  refine ⟨(τ + ∑ k : Fin 4 → Fin s, aliasF s p k ^ 2 / aliasA s ν t p k)⁻¹, ?_,
    periodicRefPrecision_ofReal hs τ ν t hν ht p⟩
  apply inv_nonneg.mpr (add_nonneg hτ (sum_nonneg fun k _ => div_nonneg (sq_nonneg _) ?_))
  unfold aliasA
  have hw : 0 ≤ omegaSymbol (aliasMomentum s p k) :=
    sum_nonneg fun j _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have hW : omegaSymbol (aliasMomentum s p k) ≤ 16 := by
    refine (sum_le_sum (g := fun _ : Fin 4 => (4 : ℝ)) fun j _ => ?_).trans_eq (by norm_num)
    linarith only [Real.neg_one_le_cos (aliasMomentum s p k j)]
  exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg hν (sq_nonneg _)) hw)
    (by linarith only [hW])) ht.le

private theorem capacity_alias_weight_real {b : ℕ} [NeZero b] (hb : Odd b)
    (x : Fin 4 → ℝ) (k : Site) :
    complexAliasWeight b (fun j => (x j : ℂ)) k =
      ((∏ j, aliasFactor b ((x j + (k j : ℝ) * (2 * Real.pi)) / b) : ℝ) : ℂ) := by
  unfold complexAliasWeight
  rw [ofReal_prod]
  apply prod_congr rfl
  intro j _
  rw [← complexAliasFactor_ofReal b hb]
  congr 1
  simp only [complexAliasMomentum, ofReal_add, ofReal_mul, ofReal_div, ofReal_natCast,
    ofReal_intCast, ofReal_ofNat]

private theorem capacity_alias_weight_central {b : ℕ} [NeZero b] (hb : Odd b)
    {x : Fin 4 → ℝ} (hx : ∀ j, |x j| ≤ Real.pi) :
    (1 / 256 : ℝ) ≤ ‖complexAliasWeight b (fun j => (x j : ℂ)) 0‖ ^ 2 := by
  rw [capacity_alias_weight_real hb, norm_real, Real.norm_eq_abs, Finset.abs_prod]
  have h : (1 / 2 : ℝ) ^ 4 ≤ ∏ j : Fin 4, |aliasFactor b ((x j + ((0 : Site) j : ℝ) * (2 * Real.pi)) / b)| := by
    rw [show (1 / 2 : ℝ) ^ 4 = ∏ _j : Fin 4, (1 / 2 : ℝ) by simp]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro j _
    simpa only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero] using
      aliasFactor_central_abs_ge (s := b) (hx j)
  exact (by norm_num : (1 / 256 : ℝ) = ((1 / 2 : ℝ) ^ 4) ^ 2) ▸
    pow_le_pow_left₀ (by norm_num) h 2

private theorem capacity_alias_weight_diff {b : ℕ} [NeZero b]
    (k : Site) (q : Fin 4 → ℂ) : DifferentiableAt ℂ (fun q => complexAliasWeight b q k) q := by
  unfold complexAliasWeight
  have hf (j : Fin 4) : DifferentiableAt ℂ
      (fun z => complexAliasFactor b (complexAliasMomentum b z k j)) q := by
    apply (complexAliasFactor_analytic b _).differentiableAt.comp q
    unfold complexAliasMomentum
    fun_prop
  have hh := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 4)))
    (fun j _ => (hf j).hasFDerivAt)
  simpa only [Finset.prod_apply] using hh.differentiableAt

/-- Uniform nonvanishing of the perturbed extension denominator on a
complex neighborhood of the centered momentum cube. -/
public theorem capacity_extension_denominator_strip :
    ∃ σ c C : ℝ, 0 < σ ∧ 0 < c ∧ 0 < C ∧
      ∀ r > (0 : ℝ), ∃ K > (0 : ℝ),
      ∀ (b s N : ℕ) [NeZero b] [NeZero s] [NeZero N], Odd b → Odd s → 8 * (1 / 256 : ℝ) ≤ r * b →
      ∀ τ ∈ Set.Icc (0 : ℝ) 2, ∀ ν ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ t > (0 : ℝ), (b : ℝ) ^ 2 * t ≤ 1 →
      ∀ (F : Matrix (TorusSite N) (TorusSite N) ℝ) (ε : ℝ), 0 ≤ ε →
      (b : ℝ) ^ 2 * (K * ε) ≤ σ →
      (∀ z, |F 0 z| ≤ ε * env r 1 ![(0 : TorusSite N), z]) →
      ∀ (x : Fin 4 → ℝ), (∀ j, |x j| ≤ Real.pi) →
      ∀ (q : Fin 4 → ℂ), (∀ j, ‖q j - (x j : ℂ)‖ ≤ σ) →
      let L := capacityScaledAlias b s τ ν t F q
      ‖L 0‖ ≤ C ∧ (∀ k ∈ (centredBlock b).erase 0, c * (∑ j, (k j : ℝ) ^ 2) ≤ ‖L k‖) ∧
        (1 / 512 : ℝ) ≤ (capacityExtensionDenominator ((centredBlock b).erase 0) 0
          (complexAliasWeight b q) L).re := by
  obtain ⟨r₁, c, C, hr₁, hr₁', hc, hC, hscaled⟩ := capacity_scaled_precision_strip
  obtain ⟨r₂, hr₂, hdiff⟩ := periodicRefPrecision_differentiable_bounded
  let R := min r₁ (r₂ / 2)
  have hR : 0 < R := lt_min hr₁ (half_pos hr₂)
  let A := (4 + Real.exp 1) ^ 8
  let W := A + A * (∑' n, cap_aliasWeightSq n) ^ 4
  have hW : 0 ≤ W := by dsimp [W, A]; positivity
  obtain ⟨σ, hσ, hσ', hD⟩ :=
    capacity_full_denominator_bound (E := Fin 4 → ℂ) (K := Site)
      (by norm_num : (0 : ℝ) < 1 / 256) hc hC.le hW hR
  have hσR : σ ≤ R := hσ'.trans ((half_le_self (le_of_lt (lt_min hR hc))).trans (min_le_left _ _))
  have hσc : σ ≤ c / 2 := hσ'.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  refine ⟨σ, c / 2, C + σ, hσ, half_pos hc, add_pos hC hσ, ?_⟩
  intro r hr
  obtain ⟨K, hK, hP⟩ := capacityPerturbationSymbol_le hr
  refine ⟨K, hK, ?_⟩
  intro b s N _ _ _ hb hs hbr τ hτ ν hν t ht hm F ε hε hεσ hF x hx q hq L
  let p (k : Site) (z : Fin 4 → ℂ) := complexAliasMomentum b z k
  let F₀ (k : Site) (z : Fin 4 → ℂ) := complexAliasWeight b z k
  let L₀ (k : Site) (z : Fin 4 → ℂ) := (b : ℂ) ^ 2 * periodicRefPrecision s τ ν t (p k z)
  let E (k : Site) (z : Fin 4 → ℂ) := (b : ℂ) ^ 2 * capacityPerturbationSymbol F (p k z)
  let P (k : Site) (z : Fin 4 → ℂ) := E k z / (σ : ℂ)
  let v : Fin 4 → ℂ := fun j => (x j : ℂ)
  have hb₀ : (0 : ℝ) < b := Nat.cast_pos.mpr (NeZero.pos _)
  have hb₁ : (1 : ℝ) ≤ b := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne _)
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le,
    (le_mul_of_one_le_left ht.le (one_le_pow₀ hb₁)).trans hm⟩
  have hcoord {z : Fin 4 → ℂ} {a : ℝ} (hz : z ∈ closedBall v a) (j : Fin 4) :
      ‖z j - (x j : ℂ)‖ ≤ a :=
    (norm_le_pi_norm (z - v) j).trans (mem_closedBall_iff_norm.mp hz)
  have him (k : Site) (z : Fin 4 → ℂ) (j : Fin 4) :
      (p k z j).im = (z j).im / b := by
    change ((z j + (k j : ℂ) * (2 * Real.pi)) / (b : ℂ)).im = _
    rw [← ofReal_natCast, div_ofReal_im]
    simp
  have him' {z : Fin 4 → ℂ} {a : ℝ} (hz : z ∈ closedBall v a) (k : Site) (j : Fin 4) :
      |(p k z j).im| ≤ a / b := by
    rw [him, abs_div, abs_of_pos hb₀]
    apply div_le_div_of_nonneg_right _ hb₀.le
    have hh := abs_im_le_norm (z j - (x j : ℂ))
    rw [sub_im, ofReal_im, sub_zero] at hh
    exact hh.trans (hcoord hz j)
  have hEd (k : Site) : Differentiable ℂ (E k) := by
    have hp : Differentiable ℂ (p k) := by unfold p complexAliasMomentum; fun_prop
    exact (capacityPerturbationSymbol_differentiable F |>.comp hp).const_mul _
  have hLd (k : Site) (z : Fin 4 → ℂ) (hz : z ∈ closedBall v R) : DifferentiableAt ℂ (L₀ k) z := by
    let T (u : Fin 4 → ℂ) : ℂ × ℂ × (Fin 4 → ℂ) := (ν, t, p k u)
    have hT : Differentiable ℂ T := by unfold T p complexAliasMomentum; fun_prop
    have hIm j : |((T z).2.2 j).im| < r₂ :=
      ((him' hz k j).trans ((div_le_self hR.le hb₁).trans (min_le_right _ _))).trans_lt (half_lt_self hr₂)
    have h := (hdiff s hs τ hτ ν hν t ht' (T z)
      (by change ‖(ν : ℂ) - (ν : ℂ)‖ < r₂; simpa only [sub_self, norm_zero] using hr₂)
      (by change ‖(t : ℂ) - (t : ℂ)‖ < r₂; simpa only [sub_self, norm_zero] using hr₂) hIm).1
    exact (h.comp z hT.differentiableAt).const_mul _
  have hSb (z : Fin 4 → ℂ) (hz : z ∈ closedBall v R) :
      ‖L₀ 0 z‖ ≤ C ∧ ∀ k ∈ (centredBlock b).erase 0,
        c * (∑ j, (k j : ℝ) ^ 2) ≤ ‖L₀ k z‖ :=
    hscaled b s hs τ hτ ν hν t ht hm x hx z (fun j => (hcoord hz j).trans (min_le_left _ _))
  have hRbr : 8 * R ≤ r * b := (mul_le_mul_of_nonneg_left
    ((min_le_left _ _ : R ≤ r₁).trans hr₁') (by norm_num)).trans hbr
  have hEb (z : Fin 4 → ℂ) (hz : z ∈ closedBall v σ) (k : Site) : ‖E k z‖ ≤ σ := by
    have hi j := (him' hz k j).trans ((div_le_iff₀ hb₀).mpr (by linarith only [hRbr, hσR] :
      σ ≤ (r / 8) * (b : ℝ)))
    change ‖(b : ℂ) ^ 2 * capacityPerturbationSymbol F (p k z)‖ ≤ _
    rw [norm_mul, norm_pow, norm_natCast]
    exact (mul_le_mul_of_nonneg_left (hP N F ε hε hF (p k z) hi) (sq_nonneg _)).trans hεσ
  -- Apply the ball estimate with the perturbation amplitude as a second
  -- variable. Its normalized polynomial must be bounded on the larger ball.
  have hqv : q ∈ closedBall v σ := mem_closedBall_iff_norm.mpr ((pi_norm_le_iff_of_nonneg hσ.le).mpr hq)
  have hL (k : Site) : L k = L₀ k q + E k q := by simp only [L, capacityScaledAlias, p, L₀, E, mul_add]
  have hqb := hSb q (closedBall_subset_closedBall hσR hqv)
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]
    exact (norm_add_le ..).trans (add_le_add hqb.1 (hEb q hqv 0))
  · intro k hk
    have hk₁ := cap_centered_alias_noncentral_ge (Finset.ne_of_mem_erase hk)
    have hh := norm_le_norm_sub_add (L₀ k q) (L k)
    rw [show L₀ k q - L k = -E k q by rw [hL]; ring, norm_neg] at hh
    linarith only [hh, hqb.2 k hk, hEb q hqv k, hσc,
      mul_le_mul_of_nonneg_left hk₁ (half_pos hc).le]
  · have hWind : ∀ z ∈ closedBall v R, ‖F₀ 0 z‖ ^ 2 +
        ∑ k ∈ (centredBlock b).erase 0, ‖F₀ k z‖ ^ 2 ≤ W := by
      intro z hz
      have hz' j := (hcoord hz j).trans ((min_le_left _ _).trans hr₁')
      have hzero : ∀ j : Fin 4, 2 * ((0 : Site) j).natAbs + 1 ≤ b := by
        intro j
        simpa using Nat.succ_le_of_lt (NeZero.pos b)
      have hzero' : ‖F₀ 0 z‖ ^ 2 ≤ A := by
        simpa [F₀, cap_aliasWeightSq, A] using cap_complexAliasWeight_sq_norm_le hb hx hz' hzero
      refine add_le_add hzero' ?_
      calc
        _ ≤ ∑ k ∈ (centredBlock b).erase 0, A * ∏ j, cap_aliasWeightSq (k j) :=
          sum_le_sum fun k hk => by
            rw [← norm_pow]
            exact cap_complexAliasWeight_sq_norm_le hb hx hz'
              (cap_centered_alias_bound (mem_of_mem_erase hk))
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (cap_centered_alias_sq_sum_le b) (by positivity)
    have hfr (k : Site) : ∃ ℓ : ℝ, F₀ k v = ℓ := ⟨_, capacity_alias_weight_real hb x k⟩
    have hLr (k : Site) : ∃ ℓ : ℝ, 0 ≤ ℓ ∧ L₀ k v = ℓ := by
      let y (j : Fin 4) := (x j + (k j : ℝ) * (2 * Real.pi)) / b
      have he : p k v = fun j => (y j : ℂ) := by
        funext j
        simp only [p, v, y, complexAliasMomentum, ofReal_add, ofReal_mul, ofReal_div, ofReal_ofNat,
          ofReal_natCast, ofReal_intCast]
      obtain ⟨ℓ, hℓ, heℓ⟩ := capacity_precision_real hs hτ.1 (by linarith only [hν.1]) ht y
      refine ⟨(b : ℝ) ^ 2 * ℓ, mul_nonneg (sq_nonneg _) hℓ, ?_⟩
      simp only [L₀, he, heℓ, ofReal_mul, ofReal_pow, ofReal_natCast]
    have hPbound (k : Site) (z : Fin 4 → ℂ) (hz : z ∈ closedBall v R) : ‖P k z‖ ≤ 1 := by
      change ‖E k z / (σ : ℂ)‖ ≤ 1
      rw [norm_div, norm_real, Real.norm_of_nonneg hσ.le, div_le_one hσ]
      have hRfine : R / b ≤ r / 8 := (div_le_iff₀ hb₀).mpr (by
        linarith only [hRbr] )
      change ‖(b : ℂ) ^ 2 * capacityPerturbationSymbol F (p k z)‖ ≤ _
      rw [norm_mul, norm_pow, norm_natCast]
      exact (mul_le_mul_of_nonneg_left (hP N F ε hε hF (p k z)
        (fun j => (him' hz k j).trans hRfine)) (sq_nonneg _)).trans hεσ
    have hd := hD ((centredBlock b).erase 0) 0 v F₀ L₀ P
      (fun k z _ => capacity_alias_weight_diff k z) hLd
      (fun k z _ => by
        change DifferentiableAt ℂ (fun u => E k u / (σ : ℂ)) z
        simp only [div_eq_mul_inv]
        exact ((hEd k).differentiableAt (x := z)).mul_const _) hPbound (fun z hz => (hSb z hz).1)
      (fun z hz k hk => (le_mul_of_one_le_right hc.le
        (cap_centered_alias_noncentral_ge (ne_of_mem_erase hk))).trans ((hSb z hz).2 k hk))
      hWind hfr hLr (capacity_alias_weight_central hb hx) q hqv (σ : ℂ)
      (by rw [norm_real, Real.norm_of_nonneg hσ.le])
    have he (k : Site) : L₀ k q + (σ : ℂ) * P k q = L k := by
      rw [hL]
      change L₀ k q + (σ : ℂ) * (E k q / (σ : ℂ)) = L₀ k q + E k q
      congr 1
      field_simp [ofReal_ne_zero.mpr hσ.ne']
    simpa only [he, show (1 / 256 : ℝ) / 2 = 1 / 512 by norm_num] using hd

end Phi44.Proofs
