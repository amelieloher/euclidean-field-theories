module

public import KPZ.Statements.Strong.Lemmas.Families
public import KPZ.Statements.Sec11.Invariant
import KPZ.Proofs.Strong.Lemmas.Families
import KPZ.Proofs.Common.LimitMeasurability

/-! # Paper 2, Corollary 10.5: the probability bound at every slope

Proof of the rate in `paper-strong/sections/10-uniqueness.tex:341–343` ("The rate"): the initial
height `z ↦ g(z + Te) - g(Te)` of the sheared strong limit satisfies (e.uniqueness.slow) with
`S' = S (2 + 2|e|)^{-25/2}`, and Lemma 10.3 applies on the event `Ω_{S'}`.
The private lemmas `shear_value`, `slope_value`, `attained_translate`, `slope_attractsOn` and the
definition `movingProfile` are copied from `Proofs/Sec11/Slopes.lean`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace KPZ.Strong

private theorem shear_value (e : Plane) (L : Landscape) {s t : ℝ} (hst : s < t)
    (x y : Plane) :
    landscapeValue (shearLandscape e L) s t hst (x + s • e) (y + t • e) =
      landscapeValue L s t hst x y - ⟪e, y - x⟫_ℝ - (‖e‖ ^ 2 / 2) * (t - s) := by
  simp only [landscapeValue, shearLandscape, ContinuousMap.add_apply,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, add_sub_cancel_right]
  rw [show y + t • e - (x + s • e) = (y - x) + (t - s) • e by
    rw [sub_smul]; abel]
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  ring

private theorem slope_value (e : Plane) (h : LimitHeight) (t : ℝ) (x : Plane) :
    slopeHeight e h (t, x) = h (t, x + t • e) + ⟪e, x⟫_ℝ + (‖e‖ ^ 2 / 2) * t := by
  simp only [slopeHeight, ContinuousMap.add_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk]
  ring

private theorem attained_translate {F G : Plane → ℝ} {a c : ℝ} (b : Plane)
    (h : IsAttainedMax F a) (heq : ∀ x, G x = F (x + b) + c) :
    IsAttainedMax G (a + c) := by
  obtain ⟨le, y, hy⟩ := h
  refine ⟨fun x => ?_, y - b, ?_⟩
  · rw [heq]
    exact add_le_add_left (le _) _
  · rw [heq, sub_add_cancel, hy]

private def movingProfile (g : Height) (e : Plane) (T : ℝ) : Height :=
  g.comp ⟨fun z => z + T • e, by fun_prop⟩ -
    ContinuousMap.const Plane (g (T • e))


private theorem slope_attractsOn (e : Plane) (L : Landscape) (h : LimitHeight)
    (f : Height) (T : ℝ) (E : Set (ℝ × Plane)) (k : ℕ)
    (hE : ∀ z ∈ E, (z.1, z.2 + z.1 • e) ∈ observationBox k)
    (ha : AttractsOn (shearLandscape e L) h (observationBox k) T
      (movingProfile (f - linearHeight e) e T)) :
    AttractsOn L (slopeHeight e h) E T f := by
  obtain ⟨h0, a, ha0, ha⟩ := ha
  let g := f - linearHeight e
  let c := g (T • e) + (‖e‖ ^ 2 / 2) * T
  have heq (t : ℝ) (ht : -T < t) (x y : Plane) :
      f y + landscapeValue L (-T) t ht y x =
      movingProfile g e T (y + (-T) • e) +
        landscapeValue (shearLandscape e L) (-T) t ht (y + (-T) • e) (x + t • e) +
        (c + ⟪e, x⟫_ℝ + (‖e‖ ^ 2 / 2) * t) := by
    rw [shear_value]
    simp only [movingProfile, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.const_apply, neg_smul, neg_add_cancel_right, sub_neg_eq_add, inner_sub_right, c, g, linearHeight]
    ring
  refine ⟨h0, a + c, ?_, ?_⟩
  · apply attained_translate ((-T) • e) ha0
    intro y
    simpa only [zero_smul, add_zero, inner_zero_right, mul_zero] using heq 0 h0 0 y
  · intro z hz
    obtain ⟨ht, htmax⟩ := ha _ (hE z hz)
    refine ⟨ht, ?_⟩
    rw [show slopeHeight e h z + (a + c) =
        (h (z.1, z.2 + z.1 • e) + a) + (c + ⟪e, z.2⟫_ℝ + (‖e‖ ^ 2 / 2) * z.1) by
      change slopeHeight e h (z.1, z.2) + (a + c) = _
      rw [slope_value]
      ring]
    exact attained_translate ((-T) • e) htmax (heq z.1 ht z.2)

private theorem movingProfile_apply (g : Height) (e : Plane) (T : ℝ) (y : Plane) :
    movingProfile g e T y = g (y + T • e) - g (T • e) := rfl

/-- The growth of the moved initial height (`10-uniqueness.tex:342`):
`|g(z + Te) - g(Te)| ≤ 2(1 + |e|) T^{-2/25} (T + |z|)` for `T ≥ 1`. -/
private theorem moving_growth (g : Height) (e : Plane) {T : ℝ} (hT : 1 ≤ T)
    (hg : HasAttractionGrowth T g) (y : Plane) :
    |g (y + T • e) - g (T • e)| ≤ 2 * (1 + ‖e‖) * T ^ (-2 / 25 : ℝ) * (T + ‖y‖) := by
  have hT0 : 0 < T := by linarith
  have hne := norm_nonneg e
  have hny := norm_nonneg y
  set M := (1 + ‖e‖) * (T + ‖y‖) with hMdef
  have hMpos : 0 < M := by positivity
  have hTM : T ≤ M := by nlinarith only [hMdef, hne, hny, hT0]
  have hTe : ‖T • e‖ = T * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
  have h1 : 1 + ‖y + T • e‖ ≤ M := by
    have := norm_add_le y (T • e)
    rw [hTe] at this
    nlinarith only [this, hMdef, hne, hny, hT]
  have h2 : 1 + ‖T • e‖ ≤ M := by
    rw [hTe]
    nlinarith only [hMdef, hne, hny, hT]
  have hpow (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ M) : u ^ (9 / 10 : ℝ) ≤ M * T ^ (-1 / 10 : ℝ) := by
    calc
      _ ≤ M ^ (9 / 10 : ℝ) := Real.rpow_le_rpow hu0 hu (by norm_num)
      _ = M ^ (1 + -1 / 10 : ℝ) := by norm_num
      _ = M * M ^ (-1 / 10 : ℝ) := by rw [Real.rpow_add hMpos, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hT0 hTM (by norm_num)) hMpos.le
  have hA := (hg (y + T • e)).trans (mul_le_mul_of_nonneg_left
    (hpow _ (by positivity) h1) (by positivity))
  have hB := (hg (T • e)).trans (mul_le_mul_of_nonneg_left
    (hpow _ (by positivity) h2) (by positivity))
  have hexp : T ^ (1 / 50 : ℝ) * T ^ (-1 / 10 : ℝ) = T ^ (-2 / 25 : ℝ) := by
    rw [← Real.rpow_add hT0]
    norm_num
  calc
    _ ≤ |g (y + T • e) - g 0| + |g (T • e) - g 0| := by
      rw [abs_sub_comm (g (T • e)) (g 0)]
      exact abs_sub_le _ _ _
    _ ≤ T ^ (1 / 50 : ℝ) * (M * T ^ (-1 / 10 : ℝ)) +
        T ^ (1 / 50 : ℝ) * (M * T ^ (-1 / 10 : ℝ)) := add_le_add hA hB
    _ = 2 * M * (T ^ (1 / 50 : ℝ) * T ^ (-1 / 10 : ℝ)) := by ring
    _ = _ := by rw [hexp, hMdef]; ring

/-- The rate of Corollary 10.5 on one compact set `E`, for any strong limit whose sheared field,
together with a random height `h`, is a strong limit. -/
public theorem slope_rate {η : Mollifier} {Cw : ℝ} (hCw : 1 ≤ Cw) (e : Plane)
    {E : Set (ℝ × Plane)} (hE : IsCompact E) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (L : Ω → Landscape) (h : Ω → LimitHeight),
        IsStrongLimit η Cw P (fun ω => (shearLandscape e (L ω), h ω)) →
        ∀ S ≥ (1 : ℝ), ∃ A : Set Ω, NullMeasurableSet A P ∧
          P Aᶜ ≤ ENNReal.ofReal (C * S ^ (-c)) ∧
          ∀ ω ∈ A, ∀ T ≥ S, ∀ f : Height, HasAttractionGrowth T (f - linearHeight e) →
            AttractsOn (L ω) (slopeHeight e (h ω)) E T f := by
  let shift := fun z : ℝ × Plane => (z.1, z.2 + z.1 • e)
  have hcont : Continuous shift := by fun_prop
  obtain ⟨k, hk, hsub⟩ := KPZ.compact_subset_observationBox (hE.image hcont)
  obtain ⟨C₀, c₀, hC₀, hc₀, hfam⟩ := attractionOnLargeEventWindow η Cw hCw k hk
  let b : ℝ := 2 + 2 * ‖e‖
  have hb : 1 ≤ b := by have := norm_nonneg e; dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  let lam : ℝ := b ^ (-25 / 2 : ℝ)
  have hlam0 : 0 < lam := Real.rpow_pos_of_pos hb0 _
  have hlam1 : lam ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num)
  have hlam_pow (a : ℝ) : lam ^ a = b ^ (-25 / 2 * a) := by
    rw [← Real.rpow_mul hb0.le]
  refine ⟨C₀ * b ^ (25 / 2 * c₀), c₀, by positivity, hc₀, ?_⟩
  intro Ω _ P _ L h hz S hS
  have hS0 : 0 < S := by linarith
  obtain ⟨good, _, hgood⟩ := hfam Ω P _ hz
  let S' : Set.Ioi (0 : ℝ) := ⟨S * lam, mul_pos hS0 hlam0⟩
  obtain ⟨hm, hp, hω⟩ := hgood S'
  refine ⟨good S', hm, hp.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)), ?_⟩
  · change C₀ * (S * lam) ^ (-c₀) = _
    rw [Real.mul_rpow hS0.le hlam0.le, hlam_pow, show -25 / 2 * -c₀ = 25 / 2 * c₀ by ring]
    ring
  · intro ω hωA T hT f hf
    have hT1 : 1 ≤ T := hS.trans hT
    have hST' : S * lam ≤ T := (mul_le_of_le_one_right hS0.le hlam1).trans hT
    refine slope_attractsOn e (L ω) (h ω) f T E k
      (fun z hz => hsub (mem_image_of_mem shift hz)) (hω ω hωA T hST' _ fun y => ?_)
    rw [movingProfile_apply, movingProfile_apply, zero_add, sub_self, sub_zero]
    have hS'pow : (S * lam) ^ (-2 / 25 : ℝ) = S ^ (-2 / 25 : ℝ) * b := by
      rw [Real.mul_rpow hS0.le hlam0.le, hlam_pow, show -25 / 2 * (-2 / 25 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    have hTS : T ^ (-2 / 25 : ℝ) ≤ S ^ (-2 / 25 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hS0 hT (by norm_num)
    refine (moving_growth _ e hT1 hf y).trans ?_
    change _ ≤ (S * lam) ^ (-2 / 25 : ℝ) * (T + ‖y‖)
    rw [hS'pow]
    have hy : 0 ≤ T + ‖y‖ := by positivity
    have hbe : 2 * (1 + ‖e‖) = b := by ring
    rw [hbe]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hTS, hb0]) hy

end KPZ.Strong
