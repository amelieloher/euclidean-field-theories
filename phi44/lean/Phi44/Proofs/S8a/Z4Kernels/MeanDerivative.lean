module

public import Phi44.Statements.S8a.Reference
public import Phi44.Statements.S7.ReferenceZ4
import Phi44.Proofs.S8a.Z4Kernels.PositiveMass
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Mass derivative of the level-zero conditional mean

The integrable symbol is the sum of the regularized aliases with the
prefactor from paper line 1706. Their derivative bound is uniform in
momentum and mass on the prescribed parameter interval.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Phi44.Proofs.Z4Kernels

private theorem isCompact_momentumBox : IsCompact momentumBox := isCompact_univ_pi fun _ => isCompact_Icc

private theorem ae_box : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
    q ∈ momentumBox ∧ q ≠ 0 := by
  have h : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)), q ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using
      measure_singleton (μ := (volume : Measure (Fin 4 → ℝ))) (0 : Fin 4 → ℝ)
  have hm : MeasurableSet momentumBox :=
    (isCompact_univ_pi (fun _ => isCompact_Icc) : IsCompact momentumBox).measurableSet
  have hm' : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox, q ∈ momentumBox :=
    self_mem_ae_restrict hm
  exact hm'.and (ae_restrict_of_ae h)

private theorem derivative_integral_on {F D : ℝ → (Fin 4 → ℝ) → ℝ} {K t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hF : ∀ u ∈ Icc (0 : ℝ) 1, IntegrableOn (F u) momentumBox)
    (hd : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun v => F v q) (D u q) (Icc 0 1) u ∧ ‖D u q‖ ≤ K) :
    HasDerivWithinAt (fun u => ∫ q in momentumBox, F u q) (∫ q in momentumBox, D t q)
      (Icc 0 1) t := by
  let μ := (volume : Measure (Fin 4 → ℝ)).restrict momentumBox
  have : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ _).trans_lt isCompact_momentumBox.measure_lt_top⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => K)
    (F := fun u q => slope (fun v => F v q) t u) ?_ ?_ (integrable_const _) ?_).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_module]
    exact (((hF u hu.1).sub (hF t ht)).const_mul _).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with u hu
    filter_upwards [hd] with q hq
    have hut : u ≠ t := fun e => hu.2 (mem_singleton_iff.mpr e)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hq v hv).1) (fun v hv => (hq v hv).2) (convex_Icc 0 1) ht hu.1
    rw [slope_def_module, norm_smul, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hut))).mpr h
  · exact hd.mono fun q hq => hasDerivWithinAt_iff_tendsto_slope.mp (hq t ht).1
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_module, smul_eq_mul, integral_const_mul]
    rw [integral_sub (μ := μ) (hF u hu.1) (hF t ht)]

private theorem alias_one (q : Fin 4 → ℝ) (k : Fin 4 → Fin 1) :
    aliasMomentum 1 q k = q := by
  funext j
  simp [aliasMomentum]

private theorem factor_one (x : ℝ) : aliasFactor 1 x = 1 := by
  unfold aliasFactor
  simp only [Nat.cast_one, one_mul]
  split_ifs with h
  · exact div_self ((Real.sin_eq_zero_iff_cos_eq.mp h).elim
      (fun he => he ▸ one_ne_zero) (fun he => he ▸ neg_ne_zero.mpr one_ne_zero))
  · exact div_self h

private theorem cov_level_zero {b : ℕ} [NeZero b] (ν t : ℝ) (q : Fin 4 → ℝ) :
    refSymbol b 0 ν t q = (ν * omegaSymbol q / (1 - omegaSymbol q / 64) + t)⁻¹ := by
  rw [refSymbol, tau, Finset.range_zero, Finset.sum_empty, zero_add]
  let : Unique (Fin 4 → Fin (b ^ 0)) := inferInstanceAs (Unique (Fin 4 → Fin 1))
  rw [Fintype.sum_unique]
  have hk : aliasMomentum (b ^ 0) q (default : Fin 4 → Fin (b ^ 0)) = q :=
    alias_one q _
  simp only [aliasF, aliasA, hk, pow_zero, factor_one, Finset.prod_const_one, one_pow,
    Nat.cast_one, mul_one, one_div]

private theorem omega_le (p : Fin 4 → ℝ) : omegaSymbol p ≤ 16 := by
  calc
    _ ≤ ∑ _ : Fin 4, (4 : ℝ) := Finset.sum_le_sum fun j _ => by
      linarith only [Real.neg_one_le_cos (p j)]
    _ = _ := by norm_num

private theorem omega_pos_on_box {q : Fin 4 → ℝ} (hq : q ∈ momentumBox) (h0 : q ≠ 0) :
    0 < omegaSymbol q := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h0
  have hc : Real.cos (q j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun he => hj ?_
    have h := hq j (Set.mem_univ _)
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [h.1, Real.pi_pos])
      (by linarith [h.2, Real.pi_pos])).mp he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hc)).trans_le
    (Finset.single_le_sum (f := fun i => 2 * (1 - Real.cos (q i)))
      (fun i _ => mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one (q i))))
      (Finset.mem_univ j))

private theorem lift_mass_derivative {f : ℝ → ℝ} {D t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : HasDerivWithinAt f D (Icc 0 1) t) (hpos : 0 < t → DifferentiableAt ℝ f t) :
    HasDerivWithinAt f D (Ici 0) t := by
  by_cases hp : 0 < t
  · have H := hpos hp
    rw [← h.derivWithin (uniqueDiffOn_Icc_zero_one t ht),
      H.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    exact H.hasDerivAt.hasDerivWithinAt
  have ht0 : t = 0 := le_antisymm (le_of_not_gt hp) ht.1
  subst t
  exact h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)))

private theorem central_energy_pos {s : ℕ} [NeZero s] {q : Fin 4 → ℝ} (hq : q ∈ momentumBox)
    (hq₀ : q ≠ 0) {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) : 0 < aliasA s ν t q 0 := by
  let p := aliasMomentum s q 0
  have hp (j : Fin 4) : p j = q j / s := by simp [p, aliasMomentum]
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast_iff_ne_zero.mpr (NeZero.ne s)
  have hbox : p ∈ momentumBox := by
    intro j _
    apply abs_le.mp
    rw [hp, abs_div, abs_of_pos hs]
    exact (div_le_self (abs_nonneg _) hs').trans (abs_le.mpr (hq j (Set.mem_univ _)))
  have hp₀ : p ≠ 0 := by
    intro hz
    apply hq₀
    funext j
    have hh := congrFun hz j
    rw [hp] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right hs.ne'
  have hw := omega_pos_on_box hbox hp₀
  have hB : 0 < 1 - omegaSymbol p / 64 := by linarith only [omega_le p]
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos (mul_pos hν (sq_pos_of_pos hs)) hw) hB) ht

private theorem meanSymbol_eq {b : ℕ} [NeZero b] (m : ℕ) {ν t : ℝ}
    (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m))
    (hA : aliasA (b ^ m) ν t q 0 ≠ 0) :
    condMeanSymbol b 0 m ν t q k = ((b : ℝ) ^ m) ^ 2 * jhatSymbol b m ν t q k := by
  unfold condMeanSymbol
  dsimp only [Nat.sub_zero]
  rw [cov_level_zero, jhatSymbol_eq _ _ _ _ _ _ hA, refSymbolD_eq _ _ _ _ _ hA]
  have hs : ((b : ℝ) ^ m) ^ 2 ≠ 0 :=
    (pow_pos (pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _) _).ne'
  let disp := omegaSymbol (aliasMomentum (b ^ m) q k)
  have he : ν * disp / (1 - disp / 64) + t / ((b : ℝ) ^ m) ^ 2 =
      aliasA (b ^ m) ν t q k / ((b : ℝ) ^ m) ^ 2 := by
    unfold aliasA
    change _ = (ν * ((b ^ m : ℕ) : ℝ) ^ 2 * disp / (1 - disp / 64) + t) / ((b : ℝ) ^ m) ^ 2
    push_cast
    apply (eq_div_iff hs).mpr
    rw [add_mul, div_mul_cancel₀ _ hs]
    ring
  rw [he, inv_div]
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (((b : ℝ) ^ m) ^ 2 * aliasF (b ^ m) q k * (aliasA (b ^ m) ν t q k)⁻¹ *
        (refSymbol b m ν t q)⁻¹) * (aliasA (b ^ m) ν t q 0 * (aliasA (b ^ m) ν t q 0)⁻¹) := by
      rw [mul_inv_cancel₀ hA, mul_one]
      ring
    _ = _ := by ring

/-- The bound on the derivative of the level-zero conditional mean uses the
same absolute constant as the bound on the sum of alias derivatives, times
the volume normalization of the momentum box. -/
public theorem meanDerivativeBound (h1 : ReferenceZ4.limit.Stmt) (h2 : ReferenceSymbols.Stmt) :
    ∃ C > (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
      ∀ m : ℕ, ∀ ν ∈ Icc (1 / 2 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x y : Site,
        ∃ D : ℝ, HasDerivWithinAt (fun u => condMeanZ4 b 0 m ν u x y) D (Ici 0) t ∧
          |D| ≤ C * ((b : ℝ) ^ m)⁻¹ := by
  obtain ⟨_, _, K, hK, hS⟩ := h2
  let B : ℝ := (2 * Real.pi)⁻¹ ^ 4
  let V := (volume : Measure (Fin 4 → ℝ)).real momentumBox
  refine ⟨B * K * V + 1, by positivity, ?_⟩
  intro b _ hb ho m ν hν t ht x y
  let s := (b : ℝ) ^ m
  have hs : 0 < s := pow_pos (Nat.cast_pos.mpr (NeZero.pos b)) _
  have hn : 0 < ν := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hν.1
  let w (q : Fin 4 → ℝ) (k : Fin 4 → Fin (b ^ m)) := Real.cos
    (∑ j, aliasMomentum (b ^ m) q k j * ((x j : ℝ) - ((b ^ m : ℕ) : ℝ) * (y j : ℝ)))
  let F (u : ℝ) (q : Fin 4 → ℝ) :=
    ∑ k : Fin 4 → Fin (b ^ m), jhatSymbol b m ν u q k * w q k
  let D (u : ℝ) (q : Fin 4 → ℝ) :=
    ∑ k : Fin 4 → Fin (b ^ m), deriv (fun v => jhatSymbol b m ν v q k) u * w q k
  let G (u : ℝ) (q : Fin 4 → ℝ) :=
    ∑ k : Fin 4 → Fin (b ^ m), condMeanSymbol b 0 m ν u q k * w q k
  have hG (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : IntegrableOn (G u) momentumBox := by
    apply integrable_finsetSum
    intro k _
    have hw : Measurable (fun q => w q k) := by unfold w aliasMomentum; fun_prop
    have hh := ((h1 b hb ho m ν hν).1 u hu).2.2.2.2 0 (Nat.zero_le m)
    have hh' : IntegrableOn (fun q => condMeanSymbol b 0 m ν u q k) momentumBox := hh k
    exact hh'.mul_bdd hw.aestronglyMeasurable (Eventually.of_forall fun _ => Real.abs_cos_le_one _)
  have hgf (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      G u =ᵐ[(volume : Measure (Fin 4 → ℝ)).restrict momentumBox] fun q => s ^ 2 * F u q := by
    filter_upwards [ae_box] with q ⟨hq, hq₀⟩
    unfold G F
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [meanSymbol_eq m q k (central_energy_pos hq hq₀ hn hu.1).ne', mul_assoc]
  have hF (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : IntegrableOn (F u) momentumBox := by
    have h := ((hG u hu).congr (hgf u hu)).const_mul (s ^ 2)⁻¹
    change Integrable (F u) (volume.restrict momentumBox)
    simpa only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs.ne'), one_mul] using h
  have hd : ∀ᵐ q ∂(volume : Measure (Fin 4 → ℝ)).restrict momentumBox,
      ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun v => F v q) (D u q) (Icc 0 1) u ∧ ‖D u q‖ ≤ K := by
    filter_upwards [ae_box] with q ⟨hq, _⟩ u hu
    have h := (hS b hb ho m ν hν).2.1 u hu q hq
    refine ⟨?_, ?_⟩
    · apply HasDerivAt.hasDerivWithinAt
      apply HasDerivAt.fun_sum
      intro k _
      have hline : DifferentiableAt ℝ (fun v : ℝ => (ν, v)) u := by fun_prop
      have hh := ((h.2.1 k).differentiableAt (by simp)).comp u hline
      exact hh.hasDerivAt.mul_const (w q k)
    · rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans h.2.2.2.2)
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
  have hi := derivative_integral_on ht hF hd
  have H (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      condMeanZ4 b 0 m ν u x y = (B * s⁻¹) * ∫ q in momentumBox, F u q := by
    unfold condMeanZ4
    simp only [Nat.sub_zero]
    change B * (s ^ 3)⁻¹ * (∫ q in momentumBox, G u q) = _
    rw [integral_congr_ae (hgf u hu), integral_const_mul]
    field_simp [hs.ne']
  have hi' := (hi.const_mul (B * s⁻¹)).congr (fun u hu => H u hu) (H t ht)
  refine ⟨(B * s⁻¹) * ∫ q in momentumBox, D t q,
    lift_mass_derivative ht hi' (fun hp => meanDifferentiableAt ho m hn.le hp x y), ?_⟩
  have : IsFiniteMeasure ((volume : Measure (Fin 4 → ℝ)).restrict momentumBox) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt isCompact_momentumBox.measure_lt_top⟩
  have hu := norm_integral_le_of_norm_le_const (hd.mono fun _ hq => (hq t ht).2)
  have he : (volume.restrict momentumBox : Measure (Fin 4 → ℝ)).real univ = V := by
    rw [Measure.real_def, Measure.restrict_apply_univ]
    rfl
  rw [he] at hu
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * s⁻¹), ← Real.norm_eq_abs]
  calc
    _ ≤ (B * s⁻¹) * (K * V) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (B * K * V) * s⁻¹ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inv_nonneg.mpr hs.le)

end Phi44.Proofs.Z4Kernels
