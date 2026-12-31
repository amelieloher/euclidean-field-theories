module

public import SigmaModel.Defs.Ends.Construction
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# `CompactReplacementWeights`: a regular energy is Lipschitz (P2:L1726–1747)

A general lemma for a regular energy (`IsRegularEnergy`): two fields which differ on the sites of
`N` only, and there by at most `b`, have energies which differ by at most `2 C |N| b`, if the chords
of the first field which meet `N` leave room for `4 b`. Only these chords have to stay away from the
edge of the chart, the others may be close to it.
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel.CompactReplacementWeights

variable {R n : ℕ}

theorem chord_le_add (q v : Config (Site R R) n) (e : Bond R) {a b : ℝ}
    (h1 : ‖(v e.1 : Amb n) - q e.1‖ ≤ a) (h2 : ‖(v e.tip : Amb n) - q e.tip‖ ≤ b) :
    chord v e ≤ chord q e + a + b := by
  have h : (v e.1 : Amb n) - v e.tip = ((q e.1 : Amb n) - q e.tip) +
      ((v e.1 : Amb n) - q e.1) - ((v e.tip : Amb n) - q e.tip) := by abel
  unfold chord
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl h1)) h2)

variable [NeZero R]

omit [NeZero R] in
private theorem extension_smul {U : Config (Site R R) n → ℝ} {c : Site R R → ℝ}
    (hc : ∀ x, 0 < c x) {u : Site R R → Amb n} (hu : ∀ x, u x ≠ 0) :
    normalizedExtension U (fun x => c x • u x) = normalizedExtension U u := by
  have h : ∀ x, c x • u x ≠ 0 := fun x => smul_ne_zero (hc x).ne' (hu x)
  rw [normalizedExtension, normalizedExtension, dite_eq_left h, dite_eq_left hu]
  congr 1
  funext x
  apply Subtype.ext
  change ‖c x • u x‖⁻¹ • (c x • u x) = ‖u x‖⁻¹ • u x
  rw [norm_smul, Real.norm_of_nonneg (hc x).le, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (hc x).ne', mul_one]

private theorem abs_fderiv_unit {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {s : Config (Site R R) n} (hs : s ∈ chart τ) (x : Site R R)
    (w : Amb n) :
    |fderiv ℝ (normalizedExtension U) (fun y => (s y : Amb n)) (Pi.single x w)| ≤ C * ‖w‖ := by
  have hunit : ∀ e : Amb n, ‖e‖ ≤ 1 →
      |fderiv ℝ (normalizedExtension U) (fun y => (s y : Amb n)) (Pi.single x e)| ≤ C := by
    intro e he
    have h := hU.2.2.1 s hs 1 le_rfl (by norm_num) ![x] ![e]
      (fun j => by rw [Fin.fin_one_eq_zero j]; simpa using he)
    have hd : diameter ![x] = 0 := by
      have h0 : ∀ j k : Fin 1, siteDist (![x] j) (![x] k) = 0 := fun j k => by
        rw [Fin.fin_one_eq_zero j, Fin.fin_one_eq_zero k]
        simp [siteDist]
      simp only [diameter, h0, ciSup_const]
    rw [hd, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one] at h
    unfold jet at h
    rw [iteratedFDeriv_one_apply] at h
    simpa using h
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have he : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hunit _ he
  rw [Pi.single_smul, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn,
    inv_mul_le_iff₀ hn] at h
  rwa [mul_comm]

private theorem abs_fderiv_single {τ C c : ℝ} {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {v : Site R R → Amb n} (hv : ∀ x, v x ≠ 0)
    {s : Config (Site R R) n} (hsv : ∀ y, (s y : Amb n) = ‖v y‖⁻¹ • v y) (hs : s ∈ chart τ)
    (x : Site R R) (w : Amb n) :
    |fderiv ℝ (normalizedExtension U) v (Pi.single x w)| ≤ C * (‖v x‖⁻¹ * ‖w‖) := by
  let L : (Site R R → Amb n) →L[ℝ] (Site R R → Amb n) :=
    ContinuousLinearMap.pi fun y => ‖v y‖⁻¹ • ContinuousLinearMap.proj y
  have hL : ∀ u y, L u y = ‖v y‖⁻¹ • u y := fun u y => rfl
  have hLv : L v = fun y => (s y : Amb n) := funext fun y => (hL v y).trans (hsv y).symm
  have hopen : IsOpen (ambientChart (chart (n := n) (R := R) τ)) :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart τ)
  have hmem : (fun y => (s y : Amb n)) ∈ ambientChart (chart τ) :=
    CompactLocalCentres.ambientChart_coe _ s hs
  have hd : DifferentiableAt ℝ (normalizedExtension U) (L v) := by
    rw [hLv]
    exact (hU.1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have he : normalizedExtension U =ᶠ[nhds v] normalizedExtension U ∘ L := by
    have h : ∀ᶠ u : Site R R → Amb n in nhds v, ∀ y, u y ≠ 0 :=
      Filter.eventually_all.mpr fun y =>
        ((continuous_apply y).tendsto v).eventually (isOpen_ne.mem_nhds (hv y))
    refine h.mono fun u hu => ?_
    exact (extension_smul (fun y => inv_pos.mpr (norm_pos_iff.mpr (hv y))) hu).symm
  have hw : L (Pi.single x w) = Pi.single x (‖v x‖⁻¹ • w) := by
    funext y
    rw [hL]
    by_cases h : y = x
    · subst h
      simp
    · simp [h]
  rw [he.fderiv_eq, fderiv_comp v hd L.differentiableAt, L.fderiv,
    ContinuousLinearMap.comp_apply, hw, hLv]
  refine (abs_fderiv_unit hU hs x _).trans_eq ?_
  rw [norm_smul, norm_inv, norm_norm]

/-- Two fields which differ by at most `b` on the sites of `N` only have close energies, if the
chords of the first field which meet `N` leave room for `4b`. -/
theorem abs_energy_sub_le {τ C c b : ℝ} (hC : 0 ≤ C) {U : Config (Site R R) n → ℝ}
    (hU : IsRegularEnergy τ C c U) {q₀ q₁ : Config (Site R R) n} {N : Finset (Site R R)}
    (hoff : ∀ x ∉ N, q₁ x = q₀ x) (hb : b ≤ 1 / 2)
    (hclose : ∀ x, ‖(q₁ x : Amb n) - q₀ x‖ ≤ b) (hq₀ : q₀ ∈ chart τ)
    (htouch : ∀ e ∈ touchingBonds N, chord q₀ e + 4 * b < τ) :
    |U q₁ - U q₀| ≤ 2 * C * N.card * b := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hclose (0, 0))
  let w : Site R R → Amb n := fun x => (q₁ x : Amb n) - q₀ x
  let v : ℝ → Site R R → Amb n := fun t => (fun x => (q₀ x : Amb n)) + t • w
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖v t x - q₀ x‖ ≤ b := by
    intro t ht x
    have h : v t x - q₀ x = t • w x := by simp [v]
    rw [h, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hclose x)
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, |1 - ‖v t x‖| ≤ b := by
    intro t ht x
    have h := abs_norm_sub_norm_le (q₀ x : Amb n) (v t x)
    rw [norm_eq_of_mem_sphere, norm_sub_rev] at h
    exact h.trans (hv t ht x)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 1 / 2 ≤ ‖v t x‖ := by
    intro t ht x
    have := (abs_le.mp (hnorm t ht x)).2
    linarith
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, v t x ≠ 0 := fun t ht x =>
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hpos t ht x))
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s : Config (Site R R) n,
      (∀ y, (s y : Amb n) = ‖v t y‖⁻¹ • v t y) ∧ s ∈ chart τ := by
    intro t ht
    have hu : ∀ y, ‖v t y‖⁻¹ • v t y ∈ Metric.sphere (0 : Amb n) 1 := fun y => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne t ht y))]
    refine ⟨fun y => ⟨_, hu y⟩, fun y => rfl, fun e => ?_⟩
    by_cases he : e ∈ touchingBonds N
    · have hclose' : ∀ y, ‖‖v t y‖⁻¹ • v t y - q₀ y‖ ≤ 2 * b := by
        intro y
        have h1 : ‖‖v t y‖⁻¹ • v t y - v t y‖ = |1 - ‖v t y‖| := by
          have h0 : ‖v t y‖ ≠ 0 := norm_ne_zero_iff.mpr (hne t ht y)
          have h2 : ‖v t y‖⁻¹ • v t y - v t y = (‖v t y‖⁻¹ - 1) • v t y := by
            rw [sub_smul, one_smul]
          rw [h2, norm_smul, Real.norm_eq_abs,
            show |‖v t y‖⁻¹ - 1| * ‖v t y‖ = |(‖v t y‖⁻¹ - 1) * ‖v t y‖| by
              rw [abs_mul, abs_norm],
            sub_mul, inv_mul_cancel₀ h0, one_mul]
        refine (norm_sub_le_norm_sub_add_norm_sub _ (v t y) _).trans ?_
        rw [h1]
        linarith [hnorm t ht y, hv t ht y]
      have h := chord_le_add q₀ (fun y => ⟨_, hu y⟩) e (hclose' e.1) (hclose' e.tip)
      exact h.trans_lt (by linarith [htouch e he])
    · have he' : e.1 ∉ N ∧ e.tip ∉ N := by simpa [touchingBonds] using he
      have h : ∀ y ∉ N, (⟨_, hu y⟩ : Sph n) = q₀ y := by
        intro y hy
        apply Subtype.ext
        have h0 : v t y = q₀ y := by simp [v, w, hoff y hy]
        change ‖v t y‖⁻¹ • v t y = q₀ y
        rw [h0, norm_eq_of_mem_sphere, inv_one, one_smul]
      have : chord (fun y => (⟨_, hu y⟩ : Sph n)) e = chord q₀ e := by
        have h1 : ‖v t e.1‖⁻¹ • v t e.1 = (q₀ e.1 : Amb n) := congrArg Subtype.val (h _ he'.1)
        have h2 : ‖v t e.tip‖⁻¹ • v t e.tip = (q₀ e.tip : Amb n) :=
          congrArg Subtype.val (h _ he'.2)
        unfold chord
        change ‖‖v t e.1‖⁻¹ • v t e.1 - ‖v t e.tip‖⁻¹ • v t e.tip‖ = _
        rw [h1, h2]
      rw [this]
      exact hq₀ e
  have hopen : IsOpen (ambientChart (chart (n := n) (R := R) τ)) :=
    CompactLocalCentres.isOpen_ambientChart _ (CompactLocalCentres.isOpen_chart τ)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => normalizedExtension U (v t))
      (fderiv ℝ (normalizedExtension U) (v t) w) t := by
    intro t ht
    obtain ⟨s, hsv, hsc⟩ := hs t ht
    have hmem : v t ∈ ambientChart (chart τ) := by
      refine ⟨hne t ht, ?_⟩
      have : (fun x => unitSpin (v t x) (hne t ht x)) = s :=
        funext fun x => Subtype.ext (hsv x).symm
      rw [this]
      exact hsc
    have hd := (hU.1.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
    have hp : HasDerivAt v w t := by
      refine hasDerivAt_pi.mpr fun x => ?_
      have h := ((hasDerivAt_id t).smul_const (w x)).const_add (q₀ x : Amb n)
      rw [one_smul] at h
      exact h
    exact hd.hasFDerivAt.comp_hasDerivAt t hp
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (normalizedExtension U) (v t) w‖ ≤ 2 * C * N.card * b := by
    intro t ht
    obtain ⟨s, hsv, hsc⟩ := hs t ht
    have hw : w = ∑ x ∈ N, Pi.single x (w x) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split_ifs with h
      · rfl
      · simp [w, hoff y h]
    have h1 : ∀ x ∈ N, |fderiv ℝ (normalizedExtension U) (v t) (Pi.single x (w x))| ≤
        C * (2 * b) := by
      intro x _
      refine (abs_fderiv_single hU (hne t ht) hsv hsc x (w x)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hC
      refine mul_le_mul ?_ (hclose x) (norm_nonneg _) (by norm_num)
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (hpos t ht x)
      simpa using this
    rw [Real.norm_eq_abs]
    conv_lhs => rw [hw, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    (fun t ht => hbound t (Ico_subset_Icc_self ht))
  have h0 : v 0 = fun x => (q₀ x : Amb n) := by simp [v]
  have h1 : v 1 = fun x => (q₁ x : Amb n) := by
    funext x
    simp [v, w]
  rw [h0, h1, CompactLocalCentres.normalizedExtension_coe,
    CompactLocalCentres.normalizedExtension_coe, Real.norm_eq_abs] at h
  exact h

end SigmaModel.CompactReplacementWeights
