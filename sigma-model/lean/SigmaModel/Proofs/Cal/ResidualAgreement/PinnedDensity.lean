module

public import SigmaModel.Proofs.Cal.ResidualAgreement.Centres
public import SigmaModel.Proofs.Cal.ResidualAgreement.NormalizedVariation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Centre-pinned density comparison for CalResidualAgreement

P2:L4693–4697. Agreement of the free centres gives a common wall weight on the
same free-spin coordinates. Only the wall-free exponent enters the oscillation estimate.
-/

public section

open MeasureTheory
open scoped ENNReal
open SigmaModel.Cal SigmaModel.Compact

namespace SigmaModel.CalResidualAgreement

variable {g : Grid} {n : ℕ}

private theorem measurable_centreFill (B : Finset g.Y) (S : Config g.X n) :
    Measurable (centreFill B S) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : g.index x ∈ B
  · simpa only [fill_of_mem hx] using
      (measurable_pi_apply (⟨x, mem_free.mpr hx⟩ : freeSites g B) :
        Measurable (fun u : Config (freeSites g B) n => u ⟨x, mem_free.mpr hx⟩))
  · simp only [fill_of_notMem hx]
    exact measurable_const

private noncomputable def freeWall (B : Finset g.Y) (t : Tests) (S : Config g.X n)
    (u : Config (freeSites g B) n) : ℝ :=
  ∏ x ∈ freeSites g B, t.ξ (residualChord (centreFill B S u) S x)

private theorem wall_nonneg (B : Finset g.Y) (t : Tests) (S : Config g.X n)
    (u : Config (freeSites g B) n) : 0 ≤ freeWall B t S u := by
  refine Finset.prod_nonneg fun x _ => ?_
  unfold Tests.ξ
  split
  · positivity
  · exact le_rfl

private theorem wall_congr (B : Finset g.Y) (t : Tests) {S S' : Config g.X n}
    (hS : ∀ x, g.index x ∈ B → S x = S' x) (u : Config (freeSites g B) n) :
    freeWall B t S u = freeWall B t S' u := by
  refine Finset.prod_congr rfl fun x hx => ?_
  have hb := mem_free.mp hx
  rw [residualChord, residualChord, fill_of_mem hb, fill_of_mem hb, hS x hb]

private theorem chord_le_of_wall_ne_zero {B : Finset g.Y} {t : Tests} {S : Config g.X n}
    {u : Config (freeSites g B) n} (hσ : 0 < t.σ) (h : freeWall B t S u ≠ 0) :
    ∀ x, residualChord (centreFill B S u) S x ≤ 2 * t.σ := by
  intro x
  by_cases hx : g.index x ∈ B
  · have hwall : t.ξ (residualChord (centreFill B S u) S x) ≠ 0 := fun he =>
      h (Finset.prod_eq_zero (mem_free.mpr hx) he)
    have hlt : residualChord (centreFill B S u) S x ^ 2 / 2 < 2 * t.σ ^ 2 := by
      by_contra ha
      exact hwall (by simp [Tests.ξ, ha])
    have h0 : 0 ≤ residualChord (centreFill B S u) S x := norm_nonneg _
    nlinarith
  · rw [residualChord, fill_of_notMem hx, sub_self, norm_zero]
    positivity

private theorem wall_centre_pos (B : Finset g.Y) {t : Tests} (hσ : 0 < t.σ) (S : Config g.X n) :
    0 < freeWall B t S (fun x => S x.val) := by
  refine Finset.prod_pos fun x hx => ?_
  rw [residualChord, fill_of_mem (mem_free.mp hx), sub_self, norm_zero]
  unfold Tests.ξ
  rw [ite_eq_left (by nlinarith [sq_pos_of_pos hσ] : (0 : ℝ) ^ 2 / 2 < 2 * t.σ ^ 2)]
  positivity

@[expose] noncomputable def pinnedExponent (B : Finset g.Y) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.X n) (Z : Config g.X n × Config g.Y n → ℝ)
    (V : Config g.Y n) (u : Config (freeSites g B) n) : ℝ :=
  let q := centreFill B S u
  (-b) * (U q + g.Wzero φ q V + t.Dres q S) + Real.log (Z (q, V))

private theorem weight_eq (B : Finset g.Y) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n)
    (hchart : ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) → q ∈ chart t.τ)
    (hZ : ∀ q ∈ chart t.τ, 0 < Z (q, V)) (hσ : 0 < t.σ)
    (u : Config (freeSites g B) n) :
    pinnedWeight B φ t b U S Z V (fun x => S V x.val) u =
      freeWall B t (S V) u * Real.exp (pinnedExponent B φ t b U (S V) Z V u) := by
  by_cases hw : freeWall B t (S V) u = 0
  · rw [hw, zero_mul]
    unfold pinnedWeight
    dsimp only
    split
    · change _ * freeWall B t (S V) u = 0
      rw [hw, mul_zero]
    · rfl
  · have hq := hchart _ (chord_le_of_wall_ne_zero hσ hw)
    unfold pinnedWeight
    dsimp only
    change pinnedFill B u (fun x => S V x.val) ∈ chart t.τ at hq
    rw [ite_eq_left hq]
    change _ * freeWall B t (S V) u = _
    rw [pinnedExponent, Real.exp_add, Real.exp_log (hZ (centreFill B (S V) u) hq)]
    exact mul_comm _ _

/-- Chart, history and mass facts for a centre-pinned fibre. -/
structure FibreData (B : Finset g.Y) (φ : ℝ → ℝ) (t : Tests) (b : ℝ)
    (U : Config g.X n → ℝ) (S : Config g.Y n → Config g.X n)
    (Z : Config g.X n × Config g.Y n → ℝ) (V : Config g.Y n) : Prop where
  chart_of_disk : ∀ q, (∀ x, residualChord q (S V) x ≤ 2 * t.σ) → q ∈ chart t.τ
  history_pos : ∀ q ∈ chart t.τ, 0 < Z (q,V)
  integrable : Integrable (pinnedWeight B φ t b U S Z V (fun x => S V x.val))
    (productUnif (freeSites g B) n)
  mass_pos : 0 < ∫ u, pinnedWeight B φ t b U S Z V (fun x => S V x.val) u
    ∂productUnif (freeSites g B) n

theorem pinned_density_tv {A B : Finset g.Y} (hAB : A ⊆ B) {φ : ℝ → ℝ}
    {t : Tests} {b : ℝ} {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n}
    {Z : Config g.X n × Config g.Y n → ℝ} {V V' : Config g.Y n}
    (hσ : 0 < t.σ) (hV : FibreData B φ t b U S Z V) (hV' : FibreData B φ t b U S Z V')
    (hS : ∀ x, g.index x ∈ B → S V x = S V' x)
    {e : ℝ} (he : 0 ≤ e)
    (hosc : ∀ u v : Config (freeSites g B) n,
      centreFill B (S V) u ∈ chart t.τ → centreFill B (S V) v ∈ chart t.τ →
      centreFill B (S V') u ∈ chart t.τ → centreFill B (S V') v ∈ chart t.τ →
      |(pinnedExponent B φ t b U (S V) Z V u - pinnedExponent B φ t b U (S V') Z V' u) -
        (pinnedExponent B φ t b U (S V) Z V v - pinnedExponent B φ t b U (S V') Z V' v)| ≤ e) :
    let read := fun q : Config g.X n => fun x : freeSites g A => q x.val
    Bg.tv ((pinnedLaw B φ t b U S Z V (fun x => S V x.val)).map read)
      ((pinnedLaw B φ t b U S Z V' (fun x => S V' x.val)).map read) ≤ ENNReal.ofReal (2 * e) := by
  intro read
  let base := productUnif (freeSites g B) n
  let w := fun u => ENNReal.ofReal (freeWall B t (S V) u)
  let F := pinnedExponent B φ t b U (S V) Z V
  let G := pinnedExponent B φ t b U (S V') Z V'
  let μ := normalize (base.withDensity fun u => w u * ENNReal.ofReal (Real.exp (F u)))
  let ν := normalize (base.withDensity fun u => w u * ENNReal.ofReal (Real.exp (G u)))
  have hW := weight_eq B φ t b U S Z V hV.chart_of_disk hV.history_pos hσ
  have hW' := weight_eq B φ t b U S Z V' hV'.chart_of_disk hV'.history_pos hσ
  have hD (W : Config g.Y n) (h : FibreData B φ t b U S Z W) :
      IsProbabilityMeasure (normalize (base.withDensity fun u =>
        ENNReal.ofReal (pinnedWeight B φ t b U S Z W (fun x => S W x.val) u))) :=
    isProbabilityMeasure_normalize_ofReal base h.integrable (ae_of_all _ fun u => by
      rw [weight_eq B φ t b U S Z W h.chart_of_disk h.history_pos hσ]
      exact mul_nonneg (wall_nonneg B t (S W) u) (Real.exp_nonneg _)) h.mass_pos
  have hμ : μ = normalize (base.withDensity fun u =>
        ENNReal.ofReal (pinnedWeight B φ t b U S Z V (fun x => S V x.val) u)) := by
    simp only [hW, ENNReal.ofReal_mul (wall_nonneg _ _ _ _), μ, w, F]
  have hν : ν = normalize (base.withDensity fun u =>
        ENNReal.ofReal (pinnedWeight B φ t b U S Z V' (fun x => S V' x.val) u)) := by
    simp only [hW', ← wall_congr B t hS, ENNReal.ofReal_mul (wall_nonneg _ _ _ _), ν, w, G]
  have : IsProbabilityMeasure μ := hμ ▸ hD V hV
  have : IsProbabilityMeasure ν := hν ▸ hD V' hV'
  have hboth (u : Config (freeSites g B) n) (hu : freeWall B t (S V) u ≠ 0) :
      centreFill B (S V) u ∈ chart t.τ ∧ centreFill B (S V') u ∈ chart t.τ :=
    ⟨hV.chart_of_disk _ (chord_le_of_wall_ne_zero hσ hu),
      hV'.chart_of_disk _ (chord_le_of_wall_ne_zero hσ (wall_congr B t hS u ▸ hu))⟩
  let v : Config (freeSites g B) n := fun x => S V x.val
  have hv := hboth v (wall_centre_pos B hσ (S V)).ne'
  have hdist : Bg.tv μ ν ≤ ENNReal.ofReal (2 * e) := by
    refine tv_normalize_weighted_exp base w F G (k := G v - F v) he (ae_of_all _ ?_)
    intro u hu
    have hu' := hboth u (fun hz => hu (by simp [w, hz]))
    have h := hosc u v hu'.1 hv.1 hu'.2 hv.2
    convert h using 2
    dsimp only [F, G]
    ring
  let restrict : Config (freeSites g B) n → Config (freeSites g A) n := fun u x =>
    u ⟨x.val, mem_free.mpr (hAB (mem_free.mp x.property))⟩
  have hm : Measurable restrict := Measurable.of_eval fun _ => measurable_pi_apply _
  have hmread : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hread (W : Config g.Y n) : read ∘ centreFill B (S W) = restrict := by
    funext u x
    exact fill_of_mem (hAB (mem_free.mp x.property)) (S W) u
  change Bg.tv (((_ : Measure (Config (freeSites g B) n)).map (centreFill B (S V))).map read)
      (((_ : Measure (Config (freeSites g B) n)).map (centreFill B (S V'))).map read) ≤ _
  rw [← hμ, ← hν, Measure.map_map hmread (measurable_centreFill B _),
    Measure.map_map hmread (measurable_centreFill B _), hread V, hread V']
  exact (Bg.TotalVariation.map μ ν hm).trans hdist

end SigmaModel.CalResidualAgreement
