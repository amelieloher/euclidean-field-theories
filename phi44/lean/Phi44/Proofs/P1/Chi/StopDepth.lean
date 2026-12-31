module

public import Phi44.Proofs.P1.Chi.StopMaps
public import Phi44.Proofs.P1.Chi.Closing
import Phi44.Proofs.P1.Chi.StopBounds
import Phi44.Proofs.P1.Chi.Compact
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common depth subsequence

The moving-stop tangent gives a uniform Lipschitz bound at every fixed
large level. This gives a common depth subsequence for the limiting maps
and the tuned coordinate values as required at paper line 3022.
-/

open Filter
open scoped Topology BoundedContinuousFunction

namespace Phi44.Proofs

variable {D : TunedSetup} {g c C E : ℝ} (R : ChiRegularStops D g c C E)

/-- The geometric scale ratio between adjacent stop levels. -/
@[expose] public noncomputable def chi_scale_ratio (D : TunedSetup) : ℝ :=
  ((D.b : ℝ) ^ 2)⁻¹

/-- The squared inverse length at a given level. -/
public theorem chi_scale_ratio_pow (D : TunedSetup) (n : ℕ) :
    chi_scale_ratio D ^ n = ((D.ell n) ^ 2)⁻¹ := by
  unfold chi_scale_ratio TunedSetup.ell
  rw [inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]

public theorem chi_scale_ratio_pos (D : TunedSetup) : 0 < chi_scale_ratio D :=
  inv_pos.mpr (pow_pos (Nat.cast_pos.mpr D.b_pos) _)

public theorem ChiRegularStops.q_lt_one (R : ChiRegularStops D g c C E) : chi_scale_ratio D < 1 := by
  unfold chi_scale_ratio
  have hb : (1 : ℝ) < D.b := by exact_mod_cast (show 1 < D.b from lt_of_lt_of_le (by decide) R.three_le_b)
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hb (by decide))

public theorem ChiRegularStops.last_mem (R : ChiRegularStops D g c C E) :
    D.θ ∈ chi_last_masses D :=
  ⟨div_le_self R.theta_pos.le
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D.b from (by decide : 1 ≤ 3).trans R.three_le_b))), le_rfl⟩

/-- A stop specified by its level and its terminal mass. -/
@[expose] public def ChiRegularStops.atStop (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M)
    (t : ℝ) (ht : t ∈ chi_last_masses D) : Stop D.b D.θ M :=
  ⟨n, t, R.three_le_b, R.odd_b, R.theta_pos, hn, hnM, ht.1, ht.2⟩

/-- The tuned stop of a given torus. -/
@[expose] public def ChiRegularStops.atLast (M : ℕ) (hM : 1 ≤ M) : Stop D.b D.θ M :=
  R.atStop M M hM le_rfl D.θ R.last_mem

public theorem ChiRegularStops.mass_eq (M : ℕ) (s : Stop D.b D.θ M) :
    R.mass M s.n s.θ' = (R.coords M s).mass :=
  chi_stop_map_eq R.coords R.three_le_b R.odd_b R.theta_pos s

/-- Positivity and boundedness of the normalized derivatives hold at every
level of every sufficiently deep stop. -/
public theorem chi_z_bounds_eventually (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    (hgC : C * g ≤ 1 / 4) (hgE : E * C * g ≤ 1 / 2) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ M (s : Stop D.b D.θ M), K ≤ s.n → ∀ i ≤ s.n,
      (1 / 6 : ℝ) / (C * g) ^ (1 / 3 : ℝ) ≤ (R.coords M s).normalizedDerivative i ∧
        (R.coords M s).normalizedDerivative i ≤ (9 / 2 : ℝ) / (c * g) ^ (1 / 3 : ℝ) := by
  have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one ((chi_scale_ratio_pos D).le) R.q_lt_one).const_mul (C * D.θ)
  rw [mul_zero] at hpow
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hpow.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).and
    (eventually_ge_atTop (1 : ℕ)))
  refine ⟨K, (hK K le_rfl).2, fun M s hs => ?_⟩
  apply chi_stop_z_bounds (R.coords M s) hg hc hC hE.le hgE _ (R.ratio M s)
  have he := (hK s.n hs).1
  rw [chi_scale_ratio_pow] at he
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right s.upper (sq_nonneg (D.ell s.n))) hC.le
  simp only [div_eq_mul_inv, ← mul_assoc] at hh
  simp only [mul_add, div_eq_mul_inv, ← mul_assoc]
  linarith only [hgC, he, hh]

private theorem chi_stop_map_lipschitz (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    {n : ℕ} (hn : 1 ≤ n) (a : ℝ) (ha : 0 < a)
    (hz : ∀ M (s : Stop D.b D.θ M), s.n = n → a ≤ (R.coords M s).normalizedDerivative n) :
    ∃ L : NNReal, ∀ M, n ≤ M → LipschitzOnWith L (R.mass M n) (chi_last_masses D) := by
  let d := (D.ell n) ^ 2 * a * (c / (g⁻¹ + n)) ^ (1 / 3 : ℝ)
  have hb₀ : (0 : ℝ) < D.b := Nat.cast_pos.mpr D.b_pos
  have hd : 0 < d := by dsimp [d, TunedSetup.ell]; positivity
  let L : NNReal := ⟨(1 + E * C * g) / d, by positivity⟩
  refine ⟨L, fun M hnM => ?_⟩
  have hc' : Convex ℝ (chi_last_masses D) := convex_Icc _ _
  apply hc'.lipschitzOnWith_of_nnnorm_derivWithin_le
    ((R.regular M n hn hnM).differentiableOn one_ne_zero)
  intro x hx
  let s := R.atStop M n hn hnM x hx
  let T := R.coords M s
  let Z := zCoord D.b n (T.stiffness n) (T.remainder n) T.mass
  let gm := T.coupling n T.mass
  have hp := T.coupling_pos hg hc (show n ≤ s.n by exact le_rfl)
  have hm := Real.rpow_pos_of_pos hp (1 / 3 : ℝ)
  have hZ : Z = T.normalizedDerivative n * gm ^ (1 / 3 : ℝ) := by
    unfold ChiStopCoordinates.normalizedDerivative
    rw [div_mul_cancel₀ _ hm.ne']
  have hl : d ≤ (D.ell n) ^ 2 * Z := by
    rw [hZ, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hz M s rfl) (sq_nonneg _))
      (Real.rpow_le_rpow (by positivity) (T.bounds n le_rfl).1 (by norm_num))
      (by positivity) (mul_nonneg (sq_nonneg _) (ha.trans_le (hz M s rfl)).le)
  have hgp : gm ≤ C * g := (T.bounds n le_rfl).2.1.trans (by
    rw [← div_inv_eq_mul]
    exact div_le_div_of_nonneg_left hC.le (inv_pos.mpr hg) (le_add_of_nonneg_right (Nat.cast_nonneg n)))
  have hTan := R.tangent M s
  change |derivWithin (R.mass M n) (chi_last_masses D) x * ((D.ell n) ^ 2 * Z) - 1| ≤ E * gm at hTan
  have hAbs (y : ℝ) : |y| ≤ |y - 1| + 1 := by
    simpa only [sub_add_cancel, abs_one] using abs_add_le (y - 1) (1 : ℝ)
  have hh := (hAbs _).trans (add_le_add (hTan.trans (mul_le_mul_of_nonneg_left hgp hE.le)) le_rfl)
  rw [abs_mul, abs_of_pos (hd.trans_le hl)] at hh
  change ‖derivWithin (R.mass M n) (chi_last_masses D) x‖ ≤ (1 + E * C * g) / d
  rw [Real.norm_eq_abs, le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans (hh.trans_eq ?_)
  ring

private theorem chi_stop_map_bound (hE : 0 < E) (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M)
    (x : ℝ) (hx : x ∈ chi_last_masses D) :
    |R.mass M n x| ≤ |3 * g * latticeGreen 0| + E * (g ^ 2 + 1) := by
  let s := R.atStop M n hn hnM x hx
  have hF : R.mass M n x = (R.coords M s).mass := R.mass_eq M s
  rw [hF]
  have hb : (1 : ℝ) ≤ D.b := by exact_mod_cast (Nat.one_le_of_lt D.b_pos)
  have hℓ : (1 : ℝ) ≤ (D.ell n) ^ 2 := one_le_pow₀ (one_le_pow₀ hb)
  have hi := inv_le_one_of_one_le₀ hℓ
  have h := (R.mass_bound M s).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) hE.le)
  calc
    _ ≤ |(R.coords M s).mass - -(3 * g * latticeGreen 0)| + |-(3 * g * latticeGreen 0)| := by
      simpa only [sub_add_cancel] using abs_add_le ((R.coords M s).mass - -(3 * g * latticeGreen 0)) (-(3 * g * latticeGreen 0))
    _ ≤ _ := by rw [abs_neg, add_comm]; exact add_le_add le_rfl h

/-- The common subsequence of depths for the stop maps and the tuned
normalized derivatives, with the initial coupling extracted on it as well. -/
public theorem chi_extract_depth (hg : 0 < g) (hc : 0 < c) (hC : 0 < C) (hE : 0 < E)
    {K : ℕ} (hK : 1 ≤ K) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hz : ∀ M (s : Stop D.b D.θ M), K ≤ s.n → ∀ i ≤ s.n,
      a ≤ (R.coords M s).normalizedDerivative i ∧ (R.coords M s).normalizedDerivative i ≤ B) :
    ∃ (σ : ℕ → ℕ) (Z : ℕ → ℝ) (g₀ : ℝ) (Λ : ℕ → ℝ → ℝ), StrictMono σ ∧
      (∀ n ≥ K, ContinuousOn (Λ n) (chi_last_masses D) ∧
        ∀ x ∈ chi_last_masses D, Tendsto (fun j => R.mass (σ j + 1) n x) atTop (𝓝 (Λ n x))) ∧
      (∀ i, Tendsto (fun j => (R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _))).normalizedDerivative i)
        atTop (𝓝 (Z i))) ∧
      Tendsto (fun j => let T := R.coords (σ j + 1) (R.atLast (σ j + 1) (Nat.succ_pos _)); T.coupling 0 T.mass)
        atTop (𝓝 g₀) := by
  -- Use positive depths `M + 1` in the sequence supplied to compactness.
  classical
  let I := chi_last_masses D
  have hI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let F (n M : ℕ) : I →ᵇ ℝ := if h : K ≤ n ∧ n ≤ M + 1 then
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => R.mass (M + 1) n x, (R.regular _ _ (hK.trans h.1) h.2).continuousOn.domRestrict⟩
    else 0
  let W := |3 * g * latticeGreen 0| + E * (g ^ 2 + 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hF (n M : ℕ) (x : I) : F n M x ∈ Set.Icc (-W) W := by
    by_cases h : K ≤ n ∧ n ≤ M + 1
    · have hh := chi_stop_map_bound R hE _ _ (hK.trans h.1) h.2 x x.2
      dsimp only [F]
      rw [dite_eq_left h]
      exact abs_le.mp hh
    · dsimp only [F]
      rw [dite_eq_right h]
      exact ⟨neg_nonpos.mpr hW, hW⟩
  have hClo (n : ℕ) : IsCompact (closure (Set.range (F n))) := by
    by_cases hn : K ≤ n
    · obtain ⟨L, hL⟩ := chi_stop_map_lipschitz R hg hc hC hE (hK.trans hn) a ha
        (fun M s hs => (hz M s (hs.symm ▸ hn) n hs.ge).1)
      refine chi_isCompact_closure_range (F n) (-W) W L (hF n) fun M => ?_
      by_cases h : K ≤ n ∧ n ≤ M + 1
      · dsimp only [F]
        rw [dite_eq_left h]
        exact fun x y => hL _ h.2 x.2 y.2
      · dsimp only [F]
        rw [dite_eq_right h]
        exact LipschitzWith.const' 0
    · have he : F n = fun _ => 0 := by
        funext M
        dsimp only [F]
        rw [dite_eq_right (fun h => hn h.1)]
      rw [he, Set.range_const, isClosed_singleton.closure_eq]
      exact isCompact_singleton
  let z (i M : ℕ) : ℝ :=
    if K ≤ M + 1 ∧ i ≤ M + 1 then (R.coords (M + 1) (R.atLast (M + 1) (by omega))).normalizedDerivative i else 0
  let gInit (M : ℕ) : ℝ :=
    let T := R.coords (M + 1) (R.atLast (M + 1) (by omega))
    T.coupling 0 T.mass
  have hzRange (i M : ℕ) : z i M ∈ Set.Icc 0 B := by
    by_cases h : K ≤ M + 1 ∧ i ≤ M + 1
    · dsimp only [z]
      rw [ite_eq_left h]
      obtain ⟨hl, hh⟩ := hz (M + 1) (R.atLast (M + 1) (by omega)) h.1 i h.2
      exact ⟨ha.le.trans hl, hh⟩
    · dsimp only [z]
      rw [ite_eq_right h]
      exact ⟨le_rfl, hB⟩
  have hgRange (M : ℕ) : gInit M ∈ Set.Icc 0 (C * g) := by
    let T := R.coords (M + 1) (R.atLast (M + 1) (by omega))
    exact ⟨(T.coupling_pos hg hc (Nat.zero_le _)).le, (T.bounds 0 (Nat.zero_le _)).2.1.trans_eq
      (by simp only [Nat.cast_zero, add_zero, div_inv_eq_mul])⟩
  let U (i M : ℕ) := (z i M, gInit M, F i M)
  let S (i : ℕ) := Set.Icc 0 B ×ˢ Set.Icc 0 (C * g) ×ˢ closure (Set.range (F i))
  have hs (i : ℕ) : IsCompact (S i) := isCompact_Icc.prod (isCompact_Icc.prod (hClo i))
  have hU (i M : ℕ) : U i M ∈ S i := ⟨hzRange i M, hgRange M, subset_closure (Set.mem_range_self M)⟩
  obtain ⟨L, σ, hσ, hL⟩ := chi_tendsto_subseq_pi U S hs hU
  let Λ (n : ℕ) (x : ℝ) := if h : x ∈ I then (L n).2.2 ⟨x, h⟩ else 0
  -- The sequence indexed by `σ` is read at the corresponding positive depths.
  refine ⟨σ, fun i => (L i).1, (L 0).2.1, Λ, hσ, ?_, ?_, ?_⟩
  · intro n hn
    have hcΛ : ContinuousOn (Λ n) I := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (L n).2.2.continuous.congr fun x => by
        change (L n).2.2 x = Λ n x
        dsimp only [Λ]
        rw [dite_eq_left x.2]
    refine ⟨hcΛ, fun x hx => ?_⟩
    have hF' := ((BoundedContinuousFunction.lipschitz_eval_const (⟨x, hx⟩ : I)).continuous).tendsto _ |>.comp
      (continuous_snd.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp (hL n).2))
    rw [show Λ n x = (L n).2.2 ⟨x, hx⟩ from dite_eq_left hx]
    refine hF'.congr' ?_
    filter_upwards [tendsto_atTop.1 hσ.tendsto_atTop n] with j hj
    change F n (σ j) ⟨x, hx⟩ = _
    dsimp only [F]
    rw [dite_eq_left ⟨hn, hj.trans (Nat.le_succ _)⟩]
    rfl
  · intro i
    refine (continuous_fst.tendsto _ |>.comp (hL i).2).congr' ?_
    filter_upwards [tendsto_atTop.1 hσ.tendsto_atTop (max i K)] with j hj
    change z i (σ j) = _
    dsimp only [z]
    rw [ite_eq_left ⟨(le_max_right i K).trans (hj.trans (Nat.le_succ _)),
      (le_max_left i K).trans (hj.trans (Nat.le_succ _))⟩]
  · exact continuous_fst.tendsto _ |>.comp (continuous_snd.tendsto _ |>.comp (hL 0).2)

end Phi44.Proofs
