module

public import KPZ.Proofs.Sec11.Window.WeightedTail
import KPZ.Proofs.Sec11.Window.GridTail
import KPZ.Proofs.Sec11.Window.Restriction
import KPZ.Proofs.Sec11.Window.WindowModulus

/-!
# Lemmas 11.4 and 11.5

The window variable is a multiple of the measurable grid supremum. Closing
the window retains its restriction σ-field by continuity. The all-times gain
bound uses an enclosing grid interval for the upper estimate, and the modulus
uses two common cuts after passing grid attainment to the limit.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ

open WindowProof

private theorem enlarge_window_tail (K C c : ℝ) (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : Ω → ℝ),
        (∀ z ≥ (1 : ℝ), P {ω | z < V ω} ≤ ENNReal.ofReal (C * Real.exp (-c*z))) →
        ∀ z ≥ (1 : ℝ), P {ω | z < max 2 (K * V ω)} ≤
          ENNReal.ofReal (D * Real.exp (-(z ^ (1/2 : ℝ)))) := by
  let k := c / K
  have hk : 0 < k := div_pos hc hK
  let B := Real.sqrt (max 2 K) + 1/(4*k)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let D := max C 1 * Real.exp B
  have hD : 0 < D := mul_pos (hC.trans_le (le_max_left ..)) (Real.exp_pos _)
  refine ⟨D, hD, ?_⟩
  intro Ω _ P _ V hV z hz
  have hz0 : 0 ≤ z := by linarith
  rw [← Real.sqrt_eq_rpow]
  by_cases hzK : max 2 K ≤ z
  · have hz2 : 2 ≤ z := (le_max_left ..).trans hzK
    have hzK' : K ≤ z := (le_max_right ..).trans hzK
    have hsub : {ω | z < max 2 (K * V ω)} ⊆ {ω | z/K < V ω} := by
      intro ω hω
      exact (div_lt_iff₀ hK).mpr (by
        rw [mul_comm]
        exact (lt_max_iff.mp hω).resolve_left (not_lt_of_ge hz2))
    refine (measure_mono hsub).trans ((hV (z/K) ((le_div_iff₀ hK).mpr (by simpa using hzK'))).trans ?_)
    apply ENNReal.ofReal_le_ofReal
    have hs : Real.sqrt z ≤ k*z + 1/(4*k) := by
      have h := sq_nonneg (2*k*Real.sqrt z-1)
      have hr := Real.sq_sqrt hz0
      have hh : 4*k*Real.sqrt z ≤ 4*k*(k*z) + 1 := by
        nlinarith only [h, congrArg (fun r : ℝ => 4*k^2*r) hr]
      have hke : 4*k*(1/(4*k)) = 1 := by field_simp
      have hle : Real.sqrt z * (4*k) ≤ (k*z + 1/(4*k)) * (4*k) := by
        nlinarith only [hh,hke]
      exact (mul_le_mul_iff_left₀ (show 0 < 4*k by positivity)).mp hle

    rw [show -c * (z/K) = -(k*z) by dsimp [k]; ring, show D = max C 1 * Real.exp B from rfl,
      mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr ?_) (by positivity) (by linarith [le_max_right C 1])
    have hroot := Real.sqrt_nonneg (max 2 K)
    dsimp only [B]
    linarith only [hs,hroot]
  · refine prob_le_one.trans ?_
    have hs := Real.sqrt_le_sqrt (le_of_not_ge hzK)
    have hBz : 0 ≤ B - Real.sqrt z := by
      dsimp [B]
      linarith only [hs, show 0 ≤ 1/(4*k) by positivity]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [show D = max C 1 * Real.exp B from rfl, mul_assoc, ← Real.exp_add]
    exact one_le_mul_of_one_le_of_one_le (le_max_right ..) (Real.one_le_exp hBz)

/-- Lemma 11.5. -/
public theorem strong_limit_window_bounds_holds_of
    (h1 : strong_limit_rescale_and_moments.Stmt)
    (h2 : strong_limit_exists_and_fixed_time_properties.Stmt)
    (h3 : scaled_kernel_estimates.Stmt) : strong_limit_window_bounds.Stmt := by
  intro η Cw δ cStar G α hw hg hα hα'
  obtain ⟨K, C, c, hK, hC, hc, hgrid⟩ := grid_gain_bound h1 h2 h3 η Cw δ cStar G α hw hg hα hα'
  let β := δ/2
  have hδ := hg.1
  have hcs := hg.2.1
  have hcs' := hg.2.2.1
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hβ1 : β ≤ 1 := by dsimp only [β]; linarith
  have hα1 : α ≤ 1 := by
    have h0 : 0 ≤ cStar := hδ.le.trans hcs
    have h := (le_div_iff₀ (show 0 < 2+2*cStar by linarith)).mp hα'
    nlinarith only [h, hα, h0, hcs, hcs', mul_nonneg hα.le h0]
  have hρ : (2 : ℝ)^(-β) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A := (4 : ℝ)^α * (3 + 4/(1-(2 : ℝ)^(-β))) * K
  have hA : 0 < A := by dsimp only [A]; positivity
  obtain ⟨D, hD, htail⟩ := enlarge_window_tail A C c hA hC hc
  refine ⟨max D 56, 1/2, hD.trans_le (le_max_left ..), by norm_num, ?_⟩
  intro Ω _ P _ Z hZ I hI hlen
  by_cases hne : ∃ s ∈ I, ∃ t ∈ I, s < t
  · obtain ⟨s, hs, t, ht, hst⟩ := hne
    obtain ⟨a, d, hd, hd8, hcl⟩ := window_endpoints I hI hlen hs ht hst
    obtain ⟨V, hVm, hV1, hVtail, hV⟩ := hgrid Ω P Z hZ I a d hd hd8 hcl
    let U := fun ω => max 2 (A * V ω)
    have hU (ω : Ω) : 2 ≤ U ω := le_max_left ..
    refine ⟨U, measurable_const.max (measurable_const.mul hVm), fun ω => by linarith [hU ω], ?_, ?_⟩
    · intro z hz
      exact (htail Ω P V hVtail z hz).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le))
    have hr := ae_countable_composition h2 hw P hZ (fun r : ℚ => (r : ℝ))
    have hcgrid := ae_countable_composition h2 hw P hZ (fun p : ℕ × ℕ => timeGrid a d p.1 p.2)
    filter_upwards [hV, hr, hcgrid] with ω hVω hrω hcω
    let L := (Z ω).1
    have hsup := superadditivity_of_rational hrω
    have hVU : 0 ≤ K * V ω := mul_nonneg hK.le (by linarith [hV1 ω])
    have hgain := gain_bound_of_grid hd hβ hα.le hVU hsup hVω
    have hgain' (s t : ℝ) (hst : s < t) (hs : s ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d))
        (x y : Plane) :
        |landscapeGain L s t hst x y| ≤ U ω * (t-s)^β * (1+‖x‖+‖y‖)^α := by
      refine (hgain s t hst hs ht x y).trans ?_
      dsimp only [A, U]
      rw [← mul_assoc ((4 : ℝ)^α * (3 + 4/(1-(2 : ℝ)^(-β)))) K (V ω)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (Real.rpow_nonneg (sub_nonneg.mpr hst.le) β)) (Real.rpow_nonneg (by positivity) α)
    have hComp (s u t : ℝ) (hsu : s < u) (hut : u < t)
        (hs : s ∈ Icc a (a+d)) (hu : u ∈ Icc a (a+d)) (ht : t ∈ Icc a (a+d)) :
        HasMaxCompositionAt L s u t hsu hut :=
      window_composition hd hd8 hα1 hβ.le hβ1 (by linarith [hU ω]) hgain' hsup
        (fun n i j k hij hjk => hcω (n,i) (n,j) (n,k) hij hjk) hsu hut hs hu ht
    have hmem {s : ℝ} (hs : s ∈ I) : s ∈ Icc a (a+d) := hcl ▸ subset_closure hs
    refine ⟨fun s t hst hs ht x y => hgain' s t hst (hmem hs) (hmem ht) x y, ?_⟩
    intro M s t s' t' hst hst' hM hs ht hs' ht' hm hm' x y x' y' hx hy hx' hy' τ hτ
    have hmod := window_modulus_of_gain hd8 hα.le hα1 hβ hβ1 (hU ω) hgain' hComp
      M s t s' t' hst hst' hM (hmem hs) (hmem ht) (hmem hs') (hmem ht')
      hm hm' x y x' y' hx hy hx' hy' τ rfl hτ
    have hβeq : β/3 = δ/6 := by dsimp only [β]; ring
    rw [hβeq] at hmod
    refine hmod.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by dsimp only [τ]; positivity) _))
    exact Real.rpow_le_rpow_of_exponent_le
      (one_le_mul_of_one_le_of_one_le (by linarith [hU ω]) hM) (le_max_right ..)
  · refine ⟨fun _ => 1, measurable_const, fun _ => le_rfl, ?_, ?_⟩
    · intro z hz
      simp only [not_lt.mpr hz, ofPred_false, measure_empty, zero_le]
    · apply Eventually.of_forall
      intro ω
      refine ⟨fun s t hst hs ht => (hne ⟨s,hs,t,ht,hst⟩).elim, ?_⟩
      intro M s t s' t' hst hst' hM hs ht
      exact (hne ⟨s,hs,t,ht,hst⟩).elim

end KPZ
