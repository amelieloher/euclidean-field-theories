module

public import KPZ.Proofs.Sec05.Contacts.Growth
public import KPZ.Proofs.Sec05.Contacts.Coordinates
import KPZ.Proofs.Sec05.Contacts.Profile
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Oscillation contraction on the unit cylinder

Choose one sign of the oscillation using the two weighted initial masses.
The chosen nonnegative solution propagates by heat comparison and the
two-contact barrier. Its lower bound reduces the range of the quotient.
-/

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace KPZ.Contacts

/-- The normalized cylinder with time measured from the initial slice at `-3/4`. -/
@[expose] public def contactUnitCylinder (k : ℕ) (r : ℝ) : Set (ℝ × (ContactIndex k → Plane)) :=
  Ioc (3 / 4 - r ^ 2) (3 / 4) ×ˢ contactPiOpen r

private theorem weighted_super {k : ℕ} (i : ℕ) {h : Plane → ℝ} (hs : ContDiff ℝ 2 h)
    (hp : ∀ z : Plane, ‖z‖ < 1 → 0 < h z) {w : Plane → ℝ} (hw : ∀ z, 0 ≤ w z)
    (he : ∀ z, ‖z‖ < 1 → Δ h z + w z * h z = 0)
    {W : ℝ × (ContactIndex k → Plane) → ℝ}
    (hW : ContinuousOn W (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)))
    (hn : ∀ q ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), 0 ≤ W q)
    (hSol : ContactPiSolution (contactRates i) (contactField h)
      (Ioo 0 (3 / 4)) (contactPiOpen (3 / 4)) W) :
    ContactHeatSuper (contactRates i) (fun q => contactPiWeight h q.2 * W q) := by
  let H := contactPiWeight (k := k) h
  have hH : ContDiff ℝ 2 H := by unfold H contactPiWeight; fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact (hH.continuous.comp continuous_snd).continuousOn.mul hW
  · intro t ht
    exact hH.contDiffOn.mul (hSol.1 t ht)
  · intro t ht x hx
    have Hpos (j : ContactIndex k) := hp (x j)
      ((contactPiOpen_mem.mp hx j).trans (by norm_num : (3 / 4 : ℝ) < 1))
    have hcd := (hSol.1 t ht).contDiffAt ((contactPiOpen_isOpen _).mem_nhds hx)
    have hconj := contactPi_conjugation i hs hcd (Hpos none).ne' (Hpos (some none)).ne' w
      (he (x none) ((contactPiOpen_mem.mp hx none).trans (by norm_num)))
      (he (x (some none)) ((contactPiOpen_mem.mp hx (some none)).trans (by norm_num)))
    refine ⟨_, (hSol.2 t ht x hx).const_mul (H x), ?_⟩
    rw [← hconj]
    exact le_add_of_nonneg_right (mul_nonneg (add_nonneg (hw _) (hw _))
      (mul_nonneg (mul_nonneg (Hpos none).le (Hpos (some none)).le)
        (hn (t, x) ⟨⟨ht.1.le, ht.2.le⟩, contactPiOpen_subset_closed hx⟩)))

private theorem annulus_ratio {k : ℕ} {h : Plane → ℝ} (hs : ContDiff ℝ 1 h)
    (hrad : ∀ x y : Plane, ‖x‖ = ‖y‖ → h x = h y)
    (hp : ∀ z : Plane, ‖z‖ < 1 → 0 < h z)
    (hgrad : ∀ z : Plane, ‖z‖ < 1 → ‖z‖ * ‖gradient h z‖ ≤ h z / 4)
    {a : ℝ} (ha : 0 < a) {x y : ContactIndex k → Plane}
    (hx : x ∈ contactPiClosed (1 / 2)) (h₁ : a ≤ ‖x none‖) (h₂ : a ≤ ‖x (some none)‖)
    (hy : ∀ j, ‖y j‖ ∈ Icc a (1 / 2)) :
    contactPiWeight h x ≤ (Real.exp (Real.log (1 / (2 * a)) / 4)) ^ 2 * contactPiWeight h y := by
  have hr₁ := contact_profile_ratio hs hrad hp hgrad ha ⟨h₁, contactPiClosed_mem.mp hx none⟩ (hy none)
  have hr₂ := contact_profile_ratio hs hrad hp hgrad ha ⟨h₂, contactPiClosed_mem.mp hx (some none)⟩
    (hy (some none))
  have hpos (j : ContactIndex k) : 0 < h (x j) := hp _ ((contactPiClosed_mem.mp hx j).trans_lt (by norm_num))
  have hh := mul_le_mul hr₁ hr₂ (hpos (some none)).le
    (mul_nonneg (Real.exp_pos _).le (hp _ ((hy none).2.trans_lt (by norm_num))).le)
  exact hh.trans_eq (by unfold contactPiWeight; ring)

private theorem choose_scales (k : ℕ) :
    ∃ τ a θ : ℝ, τ ∈ Ioc 0 (1 / 4) ∧ 0 < a ∧ a ≤ 1 / 4 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      4 * (2 * (k : ℝ) + 10) * τ ≤ 1 / 8 ∧
      4 * a / Real.sqrt (τ / 2) ≤ 1 / 4 ∧ θ ^ 2 ≤ τ / 2 ∧
      4 * Fintype.card (ContactIndex k) * θ ^ 2 ≤ 1 / 8 := by
  let A : ℝ := 2 * k + 10
  have hA : 10 ≤ A := by dsimp [A]; linarith only [Nat.cast_nonneg (α := ℝ) k]
  have hAp : 0 < A := (by norm_num : (0 : ℝ) < 10).trans_le hA
  let τ : ℝ := 1 / (32 * A)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ₁ : τ ≤ 1 / 4 := by
    dsimp [τ]
    rw [div_le_iff₀ (by positivity : 0 < 32 * A)]
    linarith only [hA]
  let a := Real.sqrt (τ / 2) / 16
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 (half_pos hτ)) (by norm_num)
  let N : ℝ := Fintype.card (ContactIndex k)
  have hN : 0 < N := by
    dsimp [N]
    have hn : 0 < Fintype.card (ContactIndex k) := Fintype.card_pos
    exact_mod_cast hn
  let θ := min (Real.sqrt (τ / 2)) (Real.sqrt (1 / (32 * N)))
  have htθ : 0 < θ := lt_min (Real.sqrt_pos.2 (half_pos hτ))
    (Real.sqrt_pos.2 (by positivity))
  have hroot : Real.sqrt (τ / 2) ≤ 1 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [hτ₁]⟩
  refine ⟨τ, a, θ, ⟨hτ, hτ₁⟩, ha, ?_, htθ, (min_le_left _ _).trans hroot, ?_, ?_, ?_, ?_⟩
  · dsimp [a]
    linarith only [hroot]
  · change 4 * A * (1 / (32 * A)) ≤ 1 / 8
    field_simp [hAp.ne']
    linarith only [hAp]
  · dsimp [a]
    have hs := (Real.sqrt_pos.2 (half_pos hτ)).ne'
    field_simp [hs]
    linarith only [Real.sqrt_nonneg (τ / 2)]
  · exact (pow_le_pow_left₀ htθ.le (min_le_left _ _) 2).trans_eq
      (Real.sq_sqrt (half_pos hτ).le)
  · change 4 * N * θ ^ 2 ≤ 1 / 8
    have h := (pow_le_pow_left₀ htθ.le (min_le_right _ _) 2).trans_eq
      (Real.sq_sqrt (by positivity : 0 ≤ 1 / (32 * N)))
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4 * N)).trans_eq ?_
    field_simp [hN.ne']
    norm_num

/-- The radius and the strict contraction are uniform over all normalized solutions. -/
public theorem contact_normalized_contraction (k : ℕ) :
    ∃ θ γ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < γ ∧ γ < 1 ∧
    ∀ i : ℕ, ∀ h : Plane → ℝ, ContDiff ℝ 2 h →
      (∀ x y : Plane, ‖x‖ = ‖y‖ → h x = h y) →
      (∀ z : Plane, ‖z‖ < 1 → 0 < h z ∧ ‖z‖ * ‖gradient h z‖ ≤ h z / 4) →
      ∀ w : Plane → ℝ, (∀ z, 0 ≤ w z) →
      (∀ z, ‖z‖ < 1 → Δ h z + w z * h z = 0) →
      ∀ U : ℝ × (ContactIndex k → Plane) → ℝ,
      ContinuousOn U (Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4)) →
      ContactPiSolution (contactRates i) (contactField h)
        (Ioo 0 (3 / 4)) (contactPiOpen (3 / 4)) U →
      ∀ lo hi : ℝ, lo ≤ hi →
      (∀ p ∈ Icc 0 (3 / 4) ×ˢ contactPiClosed (3 / 4), lo ≤ U p ∧ U p ≤ hi) →
      Metric.diam (U '' contactUnitCylinder k θ) ≤ γ * (hi - lo) := by
  obtain ⟨τ, a, θ, hτ, ha, ha₁, hθ, hθ₁, hAτ, haτ, hθτ, hsize⟩ := choose_scales k
  obtain ⟨c, hc, hgrow⟩ := contact_growth (J := ContactIndex k)
  obtain ⟨ψ, hψ, hψb, hψs, hψm⟩ := contact_source_weight (J := ContactIndex k)
  let R := (Real.exp (Real.log (1 / (2 * a)) / 4)) ^ 2
  have hR : 0 < R := by unfold R; positivity
  let μ : ℝ := ∫ y in contactPiClosed (9 / 16), ψ y
  let κ := min (1 / 2 : ℝ) ((c / R) * (μ / 2))
  have hκ : 0 < κ := lt_min (by norm_num) (mul_pos (div_pos hc hR) (half_pos hψm))
  have hκ₁ : κ ≤ 1 / 2 := min_le_left _ _
  refine ⟨θ, 1 - κ, hθ, hθ₁.trans_lt (by norm_num), by linarith only [hκ₁],
    by linarith only [hκ], ?_⟩
  intro i h hs hrad hχ w hw he U hU hSol lo hi hle hval
  let H := contactPiWeight (k := k) h
  let Q := Icc (0 : ℝ) (3 / 4) ×ˢ contactPiClosed (J := ContactIndex k) (3 / 4)
  have hpos (z : Plane) (hz : ‖z‖ < 1) := (hχ z hz).1
  have hH (y : ContactIndex k → Plane) (hy : y ∈ contactPiClosed (3 / 4)) : 0 < H y :=
    mul_pos (hpos _ ((contactPiClosed_mem.mp hy none).trans_lt (by norm_num)))
      (hpos _ ((contactPiClosed_mem.mp hy (some none)).trans_lt (by norm_num)))
  have hratio (x : ContactIndex k → Plane) (hx : x ∈ contactPiClosed (1 / 2))
      (h₁ : a ≤ ‖x none‖) (h₂ : a ≤ ‖x (some none)‖) (y : ContactIndex k → Plane) (hy : ψ y ≠ 0) :
      H x ≤ R * H y :=
    annulus_ratio (hs.of_le (by norm_num)) hrad hpos (fun z hz => (hχ z hz).2) ha hx h₁ h₂
      (fun j => ⟨ha₁.trans (hψs y hy j).1, (hψs y hy j).2⟩)
  have hwork (A B : ℝ) (hn : ∀ p ∈ Q, 0 ≤ A + B * U p) :
      ∀ p ∈ contactUnitCylinder k θ,
        c / R * (∫ y in contactPiClosed (9 / 16), ψ y * (A + B * U (0, y))) ≤ A + B * U p := by
    let W := fun q => A + B * U q
    have hW : ContinuousOn W Q := continuousOn_const.add (continuousOn_const.mul hU)
    have hSW := contactPiSolution_affine (contactPiOpen_isOpen _) hSol A B
    have hHW := weighted_super i hs hpos hw he hW hn hSW
    intro p hp
    have hp' : p ∈ Icc (3 / 4 - θ ^ 2) (3 / 4) ×ˢ contactPiClosed θ :=
      ⟨⟨hp.1.1.le, hp.1.2⟩, contactPiOpen_subset_closed hp.2⟩
    exact hgrow (contactRates i) (contactRates_mem i) (contactField h) none (some none) rfl rfl
      (2 * k + 10) a τ θ (by positivity) ha hτ hAτ haτ hθτ hθ₁ hsize
      (fun x hx => contactField_bounds i hχ hx) H hH W hW hn hSW hHW ψ hψ hψb
      (fun y hy j => (hψs y hy j).2) R hR hratio p hp'
  let K := contactPiClosed (J := ContactIndex k) (9 / 16)
  let I₁ : ℝ := ∫ y in K, ψ y * (U (0, y) - lo)
  let I₂ : ℝ := ∫ y in K, ψ y * (hi - U (0, y))
  have hplane : ContinuousOn (fun y => U (0, y)) K := by
    exact hU.comp (continuous_const.prodMk continuous_id).continuousOn fun y hy =>
      ⟨⟨le_rfl, by norm_num⟩, contactPiClosed_mem.mpr fun j =>
        (contactPiClosed_mem.mp hy j).trans (by norm_num)⟩
  have hi₁ : IntegrableOn (fun y => ψ y * (U (0, y) - lo)) K :=
    (hψ.continuousOn.mul (hplane.sub continuousOn_const)).integrableOn_compact (contactPiClosed_compact _)
  have hi₂ : IntegrableOn (fun y => ψ y * (hi - U (0, y))) K :=
    (hψ.continuousOn.mul (continuousOn_const.sub hplane)).integrableOn_compact (contactPiClosed_compact _)
  have hsI : I₁ + I₂ = (hi - lo) * μ := by
    unfold I₁ I₂ μ
    rw [← integral_add hi₁ hi₂, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    change ψ y * (U (0, y) - lo) + ψ y * (hi - U (0, y)) = _
    ring
  have hpQ : contactUnitCylinder k θ ⊆ Q := by
    intro p hp
    refine ⟨⟨?_, hp.1.2⟩, contactPiClosed_mem.mpr fun j =>
      (contactPiOpen_mem.mp hp.2 j).le.trans (hθ₁.trans (by norm_num))⟩
    linarith only [hp.1.1, hθτ, hτ.2]
  have hκ₂ : κ * (hi - lo) ≤ c / R * ((hi - lo) * μ / 2) := by
    calc
      _ ≤ ((c / R) * (μ / 2)) * (hi - lo) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hle)
      _ = _ := by ring
  have hcase : (∀ p ∈ contactUnitCylinder k θ, lo + κ * (hi - lo) ≤ U p) ∨
      (∀ p ∈ contactUnitCylinder k θ, U p ≤ hi - κ * (hi - lo)) := by
    by_cases hI : (hi - lo) * μ / 2 ≤ I₁
    · left
      have hh := hwork (-lo) 1 (fun _ hp => by linarith only [(hval _ hp).1])
      intro p hp
      have h := hh p hp
      have heq : (fun y => ψ y * (-lo + 1 * U (0, y))) =
          fun y => ψ y * (U (0, y) - lo) := by funext y; ring
      rw [heq, one_mul] at h
      have hg := mul_le_mul_of_nonneg_left hI (div_nonneg hc.le hR.le)
      linarith only [hκ₂.trans (hg.trans h)]
    · right
      have hI₂ : (hi - lo) * μ / 2 ≤ I₂ := by linarith only [hsI, lt_of_not_ge hI]
      have hh := hwork hi (-1) (fun _ hp => by linarith only [(hval _ hp).2])
      intro p hp
      have h := hh p hp
      have heq : (fun y => ψ y * (hi + (-1) * U (0, y))) =
          fun y => ψ y * (hi - U (0, y)) := by funext y; ring
      rw [heq, neg_one_mul, ← sub_eq_add_neg] at h
      exact le_sub_comm.mp (hκ₂.trans ((mul_le_mul_of_nonneg_left hI₂ (div_nonneg hc.le hR.le)).trans h))
  apply diam_le_of_forall_dist_le (mul_nonneg (by linarith only [hκ₁]) (sub_nonneg.mpr hle))
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [Real.dist_eq, abs_le]
  have hvp := hval p (hpQ hp)
  have hvq := hval q (hpQ hq)
  rcases hcase with hcase | hcase
  · constructor <;> linarith only [hvp.2, hvq.2, hcase p hp, hcase q hq]
  · constructor <;> linarith only [hvp.1, hvq.1, hcase p hp, hcase q hq]

end KPZ.Contacts
