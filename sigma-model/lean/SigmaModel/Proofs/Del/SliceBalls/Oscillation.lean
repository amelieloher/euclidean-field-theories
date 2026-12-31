module

public import SigmaModel.Statements.Del.Balls
public import SigmaModel.Proofs.Compact.LocalCentres.Radial
public import SigmaModel.Proofs.Compact.Laws.WeightSupport
import SigmaModel.Proofs.Ends.Weights.Compare

/-! Energy oscillation on a fixed-exterior ball for `DelSliceBalls`, P2:L3927. -/

public section

namespace SigmaModel.DelSliceBalls

open Compact Del Set CompactLocalCentres

variable {R n : ℕ} [NeZero R]

private theorem normalized_near_unit {a : Sph n} {v : Amb n} (hv : v ≠ 0) :
    ‖(unitSpin v hv : Amb n) - a‖ ≤ 2 * ‖v - a‖ := by
  have hnorm : ‖(unitSpin v hv : Amb n) - v‖ = |1 - ‖v‖| := by
    change ‖‖v‖⁻¹ • v - v‖ = _
    have he : ‖v‖⁻¹ • v - v = (‖v‖⁻¹ - (1 : ℝ)) • v := by simp [sub_smul]
    rw [he, norm_smul, Real.norm_eq_abs]
    nth_rw 2 [← abs_of_nonneg (norm_nonneg v)]
    rw [← abs_mul, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]
  have ha : ‖(a : Amb n)‖ = 1 := by simp
  calc
    _ ≤ ‖(unitSpin v hv : Amb n) - v‖ + ‖v - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * ‖v - a‖ := by
      have h := abs_norm_sub_norm_le (a : Amb n) v
      rw [ha, norm_sub_rev] at h
      rw [hnorm]
      linarith

private theorem regular_first_derivative {τ C rate : ℝ}
    {U : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C rate U)
    {q : Config (Site R R) n} (hq : q ∈ chart τ) (x : Site R R) (w : Amb n) :
    ‖fderiv ℝ (normalizedExtension U) (Bg.ambientConfig q) (Pi.single x w)‖ ≤ C * ‖w‖ := by
  have hunit (v : Amb n) (hv : ‖v‖ ≤ 1) :
      ‖fderiv ℝ (normalizedExtension U) (Bg.ambientConfig q) (Pi.single x v)‖ ≤ C := by
    have h := hU.2.2.1 q hq 1 le_rfl (by decide) ![x] ![v]
      (fun j => by rw [Fin.fin_one_eq_zero j]; simpa using hv)
    have hd : diameter ![x] = 0 := by
      have h0 : ∀ j k : Fin 1, siteDist (![x] j) (![x] k) = 0 := fun j k => by
        rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero k]
        simp [siteDist]
      simp only [diameter, h0, ciSup_const]
    change ‖fderiv ℝ (normalizedExtension U) (fun y => (q y : Amb n)) (Pi.single x v)‖ ≤ C
    simpa [hd, jet, iteratedFDeriv_one_apply, Real.norm_eq_abs] using h
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn := norm_ne_zero_iff.mpr hw
  have hs : ‖‖w‖⁻¹ • w‖ ≤ 1 := by simp [norm_smul, hn]
  have h := mul_le_mul_of_nonneg_left (hunit _ hs) (norm_nonneg w)
  rw [Pi.single_smul, map_smul, norm_smul, norm_inv, norm_norm, ← mul_assoc,
    mul_inv_cancel₀ hn, one_mul, mul_comm ‖w‖ C] at h
  exact h


private theorem norm_deriv_supported {τ C rate : ℝ}
    {U : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C rate U) (hC : 0 ≤ C)
    {v w : Site R R → Amb n} (hv : v ∈ ambientChart (chart τ))
    (hhalf : ∀ x, (1 / 2 : ℝ) ≤ ‖v x‖) {P : Finset (Site R R)} {r : ℝ}
    (hw : ∀ x ∉ P, w x = 0) (hr : ∀ x, ‖w x‖ ≤ r) :
    ‖fderiv ℝ (normalizedExtension U) v w‖ ≤ 2 * C * P.card * r := by
  obtain ⟨q, hq, he⟩ :=
    fderiv_normalizedExtension_at U _ (CompactLaws.isOpen_chart τ) hU.1 v hv
  have hsum : scaleSites (fun x => ‖v x‖⁻¹) w =
      ∑ x ∈ P, Pi.single x (‖v x‖⁻¹ • w x) := by
    ext x : 1
    rw [scaleSites_apply, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with hx
    · rfl
    · simp [hw x hx]
  rw [he, ContinuousLinearMap.comp_apply, hsum, map_sum]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ => C * (2 * r)) (fun x _ => ?_)).trans_eq ?_)
  · refine (regular_first_derivative hU hq x _).trans ?_
    rw [norm_smul, norm_inv, norm_norm]
    have hi : ‖v x‖⁻¹ ≤ 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hhalf x)
      norm_num at this
      exact this
    exact mul_le_mul_of_nonneg_left (mul_le_mul hi (hr x) (norm_nonneg _) (by norm_num)) hC
  · rw [Finset.sum_const, nsmul_eq_mul]
    ring

/-- Variation of the regular energy inside a ball contained in the chart on a fibre. -/
theorem regular_oscillation {τ C rate r : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C rate U) (hC : 0 ≤ C)
    {q a : Config (Site R R) n} {P : Finset (Site R R)}
    (hoff : agreesOff P q a) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hclose : dist a q ≤ r)
    (hchart : ∀ v, agreesOff P q v → dist v q ≤ 2 * r → v ∈ chart τ) :
    |U a - U q| ≤ 2 * C * P.card * r := by
  let w : Site R R → Amb n := fun x => (a x : Amb n) - q x
  let v : ℝ → Site R R → Amb n := fun t => Bg.ambientConfig q + t • w
  have hw (x : Site R R) : ‖w x‖ ≤ r :=
    (dist_le_pi_dist a q x).trans hclose
  have hnear (t : ℝ) (ht : t ∈ Icc 0 1) (x : Site R R) : ‖v t x - q x‖ ≤ r := by
    have he : v t x - (q x : Amb n) = t • w x := by
      change (q x : Amb n) + t • w x - q x = _
      abel
    rw [he, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hw x)
  have hhalf (t : ℝ) (ht : t ∈ Icc 0 1) (x : Site R R) : 1 / 2 ≤ ‖v t x‖ := by
    have h := norm_sub_norm_le (q x : Amb n) (v t x)
    rw [show ‖(q x : Amb n)‖ = 1 by simp, norm_sub_rev] at h
    linarith [hnear t ht x]
  have hn (t : ℝ) (ht : t ∈ Icc 0 1) (x : Site R R) : v t x ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith [hhalf t ht x])
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) : v t ∈ ambientChart (chart τ) := by
    refine ⟨hn t ht, hchart _ (fun x hx => ?_) ((dist_pi_le_iff (by positivity)).2 ?_)⟩
    · have he : v t x = (q x : Amb n) := by
        change (q x : Amb n) + t • w x = _
        simp [w, hoff x hx]
      exact (unitSpin_coe (q x) (spin_ne_zero _)).symm.trans
        (Subtype.ext (by change hat (q x : Amb n) = hat (v t x); rw [he]))
    · intro x
      exact (normalized_near_unit (hn t ht x)).trans
        (mul_le_mul_of_nonneg_left (hnear t ht x) (by norm_num))
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun s => normalizedExtension U (v s))
        (fderiv ℝ (normalizedExtension U) (v t) w) t := by
    have ho := isOpen_ambientChart _ (CompactLaws.isOpen_chart (R := R) (n := n) τ)
    have hdiff := (hU.1.contDiffAt (ho.mem_nhds (hd t ht))).differentiableAt (by simp)
    have hp : HasDerivAt v w t := by
      simpa [v] using ((hasDerivAt_id t).smul_const w).const_add (Bg.ambientConfig q)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hp
  have hbound (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖fderiv ℝ (normalizedExtension U) (v t) w‖ ≤ 2 * C * P.card * r :=
    norm_deriv_supported hU hC (hd t ht) (hhalf t ht)
      (fun x hx => by simp [w, hoff x hx]) hw
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht))
  have hv0 : v 0 = fun x => (q x : Amb n) := by
    change Bg.ambientConfig q + 0 • w = _
    simp
    rfl
  have hv1 : v 1 = fun x => (a x : Amb n) := by
    funext x
    change (q x : Amb n) + (1 : ℝ) • ((a x : Amb n) - q x) = _
    simp
  simpa only [hv0, hv1, normalizedExtension_coe, Real.norm_eq_abs] using h


private theorem penalty_oscillation (t : Tests) (hζ : 0 ≤ t.ζ) {η ε r : ℝ}
    (hη : ∀ a ∈ Icc (0 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 2, |a - b| ≤ η →
      |t.B t.δ a - t.B t.δ b| ≤ ε)
    {P : Finset (Site R R)} {q a : Config (Site R R) n}
    (ha : agreesOff P q a) (hr : dist a q ≤ r) (hrη : 2 * r ≤ η) (he : 0 ≤ ε) :
    |t.V a - t.V q| ≤ t.ζ * (4 * P.card * ε) := by
  open CompactReplacementWeights Replace in
  have hsum : |(∑ e : Bond R, (t.B t.δ (chord a e) - t.B t.δ (chord q e)))| ≤
      4 * P.card * ε := by
    have hs : (∑ e : Bond R, (t.B t.δ (chord a e) - t.B t.δ (chord q e))) =
        ∑ e ∈ touchingBonds P, (t.B t.δ (chord a e) - t.B t.δ (chord q e)) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      have he' : e.1 ∉ P ∧ e.tip ∉ P := by simpa [touchingBonds] using he
      simp [chord, ← ha _ he'.1, ← ha _ he'.2]
    rw [hs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ touchingBonds P, ε := by
        apply Finset.sum_le_sum
        intro e _
        exact hη _ (chord_mem _ _) _ (chord_mem _ _)
          ((abs_chord_sub_le (fun x => (dist_le_pi_dist a q x).trans hr) e).trans hrη)
      _ ≤ 4 * P.card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_touching_le P) he
  simp only [Tests.V, ← mul_sub, abs_mul, abs_of_nonneg hζ, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left hsum hζ

/-- A uniform radius for exponential density comparisons around marked path points. -/
theorem exists_energy_radius (t : Tests) (ht : t.Valid) {C eps δ : ℝ}
    (hC : 0 < C) (heps : 0 < eps) (hδ : 0 < δ) (N : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 10 ∧ 10 * r < δ ∧
      ∀ (R : ℕ) [NeZero R] (U : Spins R 3 → ℝ) (rate : ℝ),
      IsRegularEnergy t.τ C rate U →
      ∀ (P : Finset (Site R R)) (q a : Spins R 3), P.card ≤ N →
      marginAt t P δ q → agreesOff P q a → dist a q ≤ 3 * r →
      |spinEnergy t U a - spinEnergy t U q| ≤ eps := by
  have hz : 0 ≤ t.ζ := ht.2.2.1.le
  have hz1 : t.ζ ≤ 1 := ht.2.2.2.1
  let ε := eps / (8 * ((N : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨η, hη, hm⟩ := CompactReplacementWeights.exists_modulus
    (CompactLaws.continuous_penalty t.penProfile t.δ) hε
  let r := min (min (1 / 20) (δ / 20)) (min (η / 6) (ε / (2 * C)))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have hrη : r ≤ η / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hrε : r ≤ ε / (2 * C) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, by linarith, by linarith, fun R _ U rate hU P q a hP hq ha hqa => ?_⟩
  have hchart v (_ : agreesOff P q v) (hv : dist v q ≤ 2 * (3 * r)) : v ∈ chart t.τ := by
    apply (hq v _).1
    rw [dist_comm]
    linarith
  have hU' := regular_oscillation hU hC.le ha (by positivity) (by linarith) hqa hchart
  have hV := penalty_oscillation t hz hm ha hqa (by linarith) hε.le
  have hc : (P.card : ℝ) ≤ N := by exact_mod_cast hP
  have hrU : 2 * C * r ≤ ε := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hrε
    linarith
  simp only [spinEnergy]
  calc
    _ = |(U a - U q) + (t.V a - t.V q)| := by ring_nf
    _ ≤ |U a - U q| + |t.V a - t.V q| := abs_add_le _ _
    _ ≤ 3 * (P.card : ℝ) * ε + (4 * P.card * ε) := by
      refine add_le_add (hU'.trans ?_) (hV.trans ?_)
      · calc
          _ = (3 * P.card) * (2 * C * r) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hrU (by positivity)
      · exact mul_le_of_le_one_left (by positivity) hz1
    _ ≤ eps := by
      have hcard := mul_le_mul_of_nonneg_right hc hε.le
      have heq : ε * ((N : ℝ) + 1) = eps / 8 := by dsimp [ε]; field_simp
      have hεN : 0 ≤ ε := hε.le
      nlinarith

end SigmaModel.DelSliceBalls
