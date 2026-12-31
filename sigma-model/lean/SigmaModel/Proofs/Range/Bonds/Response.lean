module

public import SigmaModel.Proofs.Range.Bonds.TailProfile
public import SigmaModel.Proofs.Range.Bonds.HeatPairing
public import SigmaModel.Proofs.Excess.Slope.Grid
public import SigmaModel.Proofs.Range.BondDerivatives.LinearLimit
public import SigmaModel.Proofs.Range.BondMoments.Energy

/-! RelaxBondResponse, the uniform Laplace response, P2:L6445–6456. -/

public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace SigmaModel

namespace RangeBonds

noncomputable def bondProfile (n : ℕ) (t : ℝ) : ℝ :=
  2 * ((n : ℝ) - 1) * (∫ s in Ioi t, relaxBondKLimit s) ^ 2

private theorem response_error {K B e p q A L C' r : ℝ}
    (hK : 0 ≤ K) (_hB : 0 ≤ B) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hq : |q| ≤ K) (hL : |L| ≤ B) (hp : |p - q| ≤ e) (hA : |A - L| ≤ e)
    (hC : |-C' - 4 * p * A| ≤ r) :
    |C' - (-4 * q * L)| ≤ r + 4 * ((K + B + 1) * e) := by
  have hp' : |p| ≤ K + 1 := by
    calc
      _ = |(p - q) + q| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  have hprod : |p * A - q * L| ≤ (K + B + 1) * e := by
    rw [show p * A - q * L = p * (A - L) + (p - q) * L by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hp' hA (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul hp hL (abs_nonneg _) he
    linarith
  have hC' : |C' + 4 * p * A| ≤ r := by
    rw [← abs_neg (C' + 4 * p * A), neg_add, ← sub_eq_add_neg]
    exact hC
  rw [show C' - (-4 * q * L) = (C' + 4 * p * A) - 4 * (p * A - q * L) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (4 : ℝ))]
  linarith

private theorem threshold_rate {D T δ β : ℝ} (_hD : 0 < D) (hT : 0 < T)
    (hδ : 0 < δ) (hβ : 0 < β)
    (h : (4 * D * (1 + T) * (T + 1) / δ) ^ 2 ≤ β) :
    D * (1 + T) / √β ≤ δ / (4 * (T + 1)) := by
  have hr := Real.le_sqrt_of_sq_le h
  have hh := (div_le_iff₀ hδ).1 hr
  apply (div_le_div_iff₀ (Real.sqrt_pos.2 hβ) (by positivity)).2
  nlinarith only [hh]

private theorem small_error {K B e T δ : ℝ}
    (hK : 0 < K) (hB : 0 ≤ B) (hT : 0 < T)
    (he : e ≤ δ / (32 * (T + 1) * (K + B + 1))) :
    4 * ((K + B + 1) * e) ≤ δ / (8 * (T + 1)) := by
  have hsmall := (le_div_iff₀ (by positivity : 0 < 32 * (T + 1) * (K + B + 1))).1 he
  apply (le_div_iff₀ (by positivity)).2
  nlinarith only [hsmall]

private theorem decay_pairing {R n : ℕ} [NeZero R] (μ : Measure (Config (Site R R) n))
    [IsProbabilityMeasure μ] (hcl : Bg.Spectrum.IsClosedGraph (gradGraph μ))
    {β T t M η : ℝ} (hβ : 0 < β) (hT : 0 ≤ T) (ht : T ≤ t)
    (hM : 0 ≤ M) (hG : ‖relaxBondW μ β (relaxBondG R)‖ ≤ M)
    (hTail : ‖heat μ (T / β) (relaxBondW μ β (relaxBondF R))‖ ≤ η) :
    |relaxBondC μ β t| ≤ M * η := by
  have hs := ModelHeatSemigroup.proof μ hcl
  have heq : t / β = (t - T) / β + T / β := by ring
  unfold relaxBondC
  rw [heq, hs.2.2.1 _ _ (div_nonneg (sub_nonneg.mpr ht) hβ.le)
    (div_nonneg hT hβ.le)]
  change |(⟪relaxBondW μ β (relaxBondG R),
    heat μ ((t - T) / β) (heat μ (T / β) (relaxBondW μ β (relaxBondF R)))⟫_ℂ).re| ≤ _
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_inner_le_norm _ _).trans
  have hc' := (heat μ ((t - T) / β)).le_opNorm
    (heat μ (T / β) (relaxBondW μ β (relaxBondF R)))
  have hc'' := hc'.trans (by
    simpa using mul_le_mul_of_nonneg_right
      (hs.2.2.2.1 ((t - T) / β)).2.2 (norm_nonneg _))
  exact mul_le_mul hG (hc''.trans hTail) (norm_nonneg _) hM

private theorem profile_uniform (lattice : RelaxBondLatticeLimit.Stmt)
    (energy : RelaxBondTestEnergy.Stmt) (derivatives : RelaxBondDerivatives.Stmt)
    (linlim : RelaxBondLinearLimit.Stmt) (n : ℕ) (hn : 3 ≤ n) (a : ℝ) (ha : 0 < a)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ b > 0, ∀ β ≥ b, ∀ (R : ℕ) [NeZero R], 3 ≤ R → a * rBeta n β ≤ R →
      ∀ [IsProbabilityMeasure (torusLaw β R R n)],
        (∀ t ≥ 0, |relaxBondC (torusLaw β R R n) β t - bondProfile n t| ≤ δ) := by
  obtain ⟨K, hK, hkp, hc, hi, hlat⟩ := lattice
  have hk (t : ℝ) (ht : 0 < t) := (hkp t ht).1.le
  obtain ⟨M, bE, hM, hbE, hE⟩ := energy n hn a ha
  obtain ⟨D, bD, hD, hbD, hDer⟩ := derivatives n hn a ha
  let d : ℝ := (n : ℝ) - 1
  have hd : 0 < d := by dsimp [d]; exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  let H := fun t => ∫ s in Ioi t, relaxBondKLimit s
  obtain ⟨hHc, hHd, hHl⟩ := tail_continuous_deriv hc hi
  have hPc : ContinuousOn (bondProfile n) (Ici 0) := continuousOn_const.mul (hHc.pow 2)
  have hPd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (bondProfile n) (-4 * d * relaxBondKLimit t * H t) t := by
    change HasDerivAt (fun t => 2 * d * H t ^ 2) (-4 * d * relaxBondKLimit t * H t) t
    have hp : HasDerivAt H (-relaxBondKLimit t) t := hHd t ht
    convert (hp.pow 2).const_mul (2 * d) using 1
    ring
  have hPl : Tendsto (bondProfile n) atTop (𝓝 0) := by
    change Tendsto (fun t => 2 * d * H t ^ 2) atTop (𝓝 0)
    have hlim : Tendsto H atTop (𝓝 0) := hHl
    convert (hlim.pow 2).const_mul (2 * d) using 1
    ring
  let η : ℝ := δ / (8 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨T₀, hT₀, hTail⟩ := linlim n hn a ha η hη
  obtain ⟨T₁, hT₁⟩ := (eventually_atTop.1
    (hPl.eventually (Iio_mem_nhds (show 0 < δ / 8 by positivity))))
  let T := max T₀ T₁
  have hT : 0 < T := hT₀.trans_le (le_max_left _ _)
  obtain ⟨bT, hbT, hTβ⟩ := hTail T (le_max_left _ _)
  have hPT : bondProfile n T ≤ δ / 8 := (hT₁ T (le_max_right _ _)).le
  have hH0 := (tail_nonneg_le hi hk (t := 0) le_rfl).1
  let B := d * H 0
  have hB : 0 ≤ B := mul_nonneg hd.le hH0
  let e := min 1 (δ / (32 * (T + 1) * (K + B + 1)))
  have he : 0 < e := lt_min zero_lt_one (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : e ≤ δ / (32 * (T + 1) * (K + B + 1)) := min_le_right _ _
  obtain ⟨T₂, hT₂, hLin⟩ := linlim n hn a ha e he
  obtain ⟨bA, hbA, hAβ⟩ := hLin (max T T₂) (le_max_right _ _)
  obtain ⟨R₀, _, hR⟩ := hlat T e hT.le he
  have hscale : Tendsto (fun β => a * rBeta n β) atTop atTop :=
    Tendsto.const_mul_atTop ha (tendsto_rBeta hn)
  obtain ⟨bR, hbR⟩ := eventually_atTop.1 (hscale.eventually_ge_atTop (R₀ : ℝ))
  let b := max (max (max bE bD) (max bT bA)) (max bR
    (max 1 ((4 * D * (1 + T) * (T + 1) / δ) ^ 2)))
  refine ⟨b, by dsimp [b]; positivity, ?_⟩
  intro β hβ R _ hR3 hRa _
  have hb : (max (max bE bD) (max bT bA) ≤ β) ∧
      bR ≤ β ∧ 1 ≤ β ∧ (4 * D * (1 + T) * (T + 1) / δ) ^ 2 ≤ β := by
    simpa only [b, max_le_iff] using hβ
  have hb' := max_le_iff.mp hb.1
  have hβpos : 0 < β := zero_lt_one.trans_le hb.2.2.1
  have hR0 : R₀ ≤ R := by exact_mod_cast (hbR β hb.2.1).trans hRa
  let μ := torusLaw β R R n
  obtain ⟨F, G, _, _, _, _, hF, hG, hFn, hGn, _⟩ :=
    hE β (le_max_left _ _ |>.trans hb'.1) R hR3 hRa
  have hGn' : ‖relaxBondW μ β (relaxBondG R)‖ ≤ M := hG ▸ hGn
  have ⟨_, hA⟩ := hAβ β ((le_max_right _ _).trans hb'.2) R hR3 hRa
  have ⟨hTailT, _⟩ := hTβ β ((le_max_left _ _).trans hb'.2) R hR3 hRa
  have ⟨_, hCc, hCD⟩ := hDer β ((le_max_right _ _).trans hb'.1) R hR3 hRa
  have hcl := (ModelClosable.proof.1 n hn β hβpos).1 R R hR3 hR3
  have hCt (t : ℝ) (ht : T ≤ t) : |relaxBondC μ β t| ≤ δ / 8 := by
    apply (decay_pairing μ hcl hβpos hT.le ht hM.le hGn' hTailT).trans
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 8 * (M + 1))).2
    field_simp
    nlinarith only [hδ]
  have hPt (t : ℝ) (ht : T ≤ t) : |bondProfile n t| ≤ δ / 8 := by
    have ht0 := hT.le.trans ht
    have hHi : IntegrableOn relaxBondKLimit (Ioi T) := hi.mono_set (Ioi_subset_Ioi hT.le)
    have hle : H t ≤ H T := setIntegral_mono_set hHi
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => hk s (hT.trans hs)))
      (ae_of_all _ fun s hs => ht.trans_lt hs)
    have h0 := (tail_nonneg_le hi hk ht0).1
    change |2 * d * H t ^ 2| ≤ δ / 8
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2)
      (by positivity : 0 ≤ 2 * d)).trans hPT
  have hrate' := threshold_rate hD hT hδ hβpos hb.2.2.2
  have hderbound (t : ℝ) (ht : t ∈ Ioo 0 T) :
      ∃ v, HasDerivAt (fun t => relaxBondC μ β t - bondProfile n t) v t ∧
        |v| ≤ δ / (2 * (T + 1)) := by
    obtain ⟨_, C', _, hC', _, hCb⟩ := hCD t ht.1
    refine ⟨C' - (-4 * d * relaxBondKLimit t * H t), hC'.sub (hPd t ht.1), ?_⟩
    have hA' := hA t ⟨ht.1.le, ht.2.le.trans (le_max_left _ _)⟩
    have hK' := hR R hR0 t ⟨ht.1.le, ht.2.le⟩
    have hK0 := hk t ht.1
    have hKle : relaxBondKLimit t ≤ K := (hkp t ht.1).2.trans
      (div_le_self hK.le (by nlinarith [ht.1]))
    have hH := tail_nonneg_le hi hk ht.1.le
    have hB' : |d * H t| ≤ B := by
      rw [abs_of_nonneg (mul_nonneg hd.le hH.1)]
      exact mul_le_mul_of_nonneg_left hH.2 hd.le
    have herr := response_error hK.le hB he.le he1
      (by simpa only [abs_of_nonneg hK0] using hKle) hB' hK' hA' hCb
    have htime : D * (1 + t) / √β ≤ D * (1 + T) / √β := by
      gcongr
      exact ht.2.le
    have hsmall' := small_error hK hB hT he2
    rw [show -4 * d * relaxBondKLimit t * H t =
      -4 * relaxBondKLimit t * (d * H t) by ring]
    have hnon : 0 ≤ δ / (8 * (T + 1)) := by positivity
    have hsum : δ / (4 * (T + 1)) + δ / (8 * (T + 1)) ≤
        δ / (2 * (T + 1)) := by
      have hT1 : 0 < T + 1 := by positivity
      field_simp
      nlinarith only [hT1, hδ, mul_nonneg hT1.le hδ.le]
    exact herr.trans ((add_le_add (htime.trans hrate') hsmall').trans hsum)
  intro t ht
  by_cases htT : T ≤ t
  · exact (abs_sub _ _).trans (by linarith [hCt t htT, hPt t htT])
  have htT' : t ≤ T := le_of_not_ge htT
  have hdiff := abs_sub_le_of_hasDerivAt_bound htT'
    ((hCc.sub hPc).mono (fun x hx => ht.trans hx.1))
    (fun x hx => hderbound x ⟨ht.trans_lt hx.1, hx.2⟩)
  change |(relaxBondC μ β T - bondProfile n T) -
    (relaxBondC μ β t - bondProfile n t)| ≤ _ at hdiff
  have hdiff' : δ / (2 * (T + 1)) * (T - t) ≤ δ / 2 := by
    apply (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).2
    field_simp
    nlinarith only [ht, hT, hδ]
  have hTdiff := (abs_sub _ _).trans (add_le_add (hCt T le_rfl) (hPt T le_rfl))
  have hh := abs_sub_le (relaxBondC μ β t - bondProfile n t)
      (relaxBondC μ β T - bondProfile n T) 0
  rw [sub_zero, sub_zero, abs_sub_comm (relaxBondC μ β t - bondProfile n t)] at hh
  exact hh.trans (by linarith only [hdiff, hdiff', hTdiff, hδ])

end RangeBonds

open RangeBonds in
theorem RelaxBondResponse.proof : RelaxBondResponse.Stmt := by
  have lattice := RelaxBondLatticeLimit.proof
  have energy := RelaxBondTestEnergy.proof
  have derivatives := RelaxBondDerivatives.proof
  have linlim := RelaxBondLinearLimit.proof
  intro n hn a ha
  have hlattice := lattice
  obtain ⟨_, _, hk, hc, hi, _⟩ := hlattice
  have hk₀ (t : ℝ) (ht : 0 < t) := (hk t ht).1.le
  have hint (u : ℝ) (hu : 0 ≤ u) := weighted_tail_integrable hc hi hk₀ hu
  let d : ℝ := (n : ℝ) - 1
  have hd : 0 < d := by dsimp [d]; exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  let c := 4 * d * ∫ t in Ioi (0 : ℝ), Real.exp (-1 * t) *
      relaxBondKLimit t * (∫ s in Ioi t, relaxBondKLimit s)
  have hcpos : 0 < c := mul_pos (by positivity)
    (weighted_tail_positive hc hi (fun t ht => (hk t ht).1))
  refine ⟨fun u hu _ => hint u hu, c, hcpos, ?_, ?_⟩
  · intro u hu hu1
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4 * d)
    apply setIntegral_mono_on (hint 1 zero_le_one) (hint u hu) measurableSet_Ioi
    intro t ht
    have hE : Real.exp (-1 * t) ≤ Real.exp (-u * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_le_mul_of_nonneg_right hu1 ht.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hE (hk₀ t ht))
      (tail_nonneg_le hi hk₀ ht.le).1
  intro ε hε
  obtain ⟨b, hb, happrox⟩ := profile_uniform lattice energy derivatives linlim n hn a ha
    (ε / 2) (by positivity)
  refine ⟨max b 1, by positivity, ?_⟩
  intro β hβ R _ hR hRa
  dsimp only
  intro _ u hu _
  let μ := torusLaw β R R n
  have hβpos : 0 < β := zero_lt_one.trans_le ((le_max_right _ _).trans hβ)
  have hcl := (ModelClosable.proof.1 n hn β hβpos).1 R R hR hR
  have hclose := happrox β ((le_max_left _ _).trans hβ) R hR hRa
  have hJc : ContinuousOn (bondProfile n) (Ici 0) :=
    continuousOn_const.mul ((tail_continuous_deriv hc hi).1.pow 2)
  have hJb (t : ℝ) (ht : 0 ≤ t) :
      |bondProfile n t| ≤ 2 * d * (∫ s in Ioi (0 : ℝ), relaxBondKLimit s) ^ 2 := by
    obtain ⟨h0, hle⟩ := tail_nonneg_le hi hk₀ ht
    change |2 * d * (∫ s in Ioi t, relaxBondKLimit s) ^ 2| ≤ _
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 2) (by positivity)
  have hCc : ContinuousOn (relaxBondC μ β) (Ici 0) := by
    unfold relaxBondC
    have hs := (ModelHeatSemigroup.proof μ hcl).1 (relaxBondW μ β (relaxBondF R))
    exact (Complex.continuous_re.comp (continuous_const.inner
      (hs.comp (continuous_id.div_const β)))).continuousOn
  have hCb (t : ℝ) (ht : 0 ≤ t) : |relaxBondC μ β t| ≤
      ε / 2 + 2 * d * (∫ s in Ioi (0 : ℝ), relaxBondKLimit s) ^ 2 := by
    have hh := abs_sub_le (relaxBondC μ β t) (bondProfile n t) 0
    rw [sub_zero, sub_zero] at hh
    exact hh.trans (add_le_add (hclose t ht) (hJb t ht))
  have hpair := scalar_pairing_scaled μ hcl (relaxBondW μ β (relaxBondF R))
    (relaxBondW μ β (relaxBondG R)) (bondW_centred μ β _) hβpos hu
  change (relaxScalarPairing (β * u) (relaxBondW μ β (relaxBondG R))
    (relaxBondW μ β (relaxBondF R))).re = relaxBondC μ β 0 -
      (if 0 < u then u * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * relaxBondC μ β t
        else 0) at hpair
  have hJ := tail_profile_laplace hc hi hk₀ d hd.le u hu
  change bondProfile n 0 - (if 0 < u then u * ∫ t in Ioi (0 : ℝ),
      Real.exp (-u * t) * bondProfile n t else 0) =
    4 * d * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * relaxBondKLimit t *
      (∫ s in Ioi t, relaxBondKLimit s) at hJ
  change |(relaxScalarPairing (β * u) (relaxBondW μ β (relaxBondG R))
    (relaxBondW μ β (relaxBondF R))).re -
    4 * d * ∫ t in Ioi (0 : ℝ), Real.exp (-u * t) * relaxBondKLimit t *
      (∫ s in Ioi t, relaxBondKLimit s)| ≤ ε
  rw [hpair, ← hJ]
  have h := weighted_transform_stable hCc hJc hCb hJb (by positivity : 0 ≤ ε / 2) hclose hu
  linarith only [h]

end SigmaModel

