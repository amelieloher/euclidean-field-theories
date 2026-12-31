module

import KPZ.Proofs.Common.Coupling
public import KPZ.Statements.Sec05.Comparison
public import KPZ.Statements.Sec05.Kernel
public import KPZ.Statements.Sec05.Contacts
public import KPZ.Statements.Sec05.Background
import KPZ.Proofs.Sec05.ContactSquare.Annealed
import KPZ.Proofs.Sec05.ContactSquare.Average
import KPZ.Proofs.Sec05.ContactSquare.Deterministic
import KPZ.Proofs.Sec05.ContactSquare.Integrability
import KPZ.Proofs.Sec05.ContactSquare.Scales

/-!
# The square of the contact term

Steps 1 and 2 of the proof of Proposition 5.13. The two signed profiles are
integrated at fixed incoming positions, and the incoming pair product is
then averaged against the random product measure.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace KPZ

open ContactSquare

public theorem contactSquare_of (h1 : KernelCloseFactors.Stmt) (h2 : TwoContacts.Stmt)
    (h3 : Foundations.FeynmanKacRegularity.Stmt) : ContactSquare.Stmt := by
  intro η n B G₀
  let k := n + 2
  let N := k + k
  let K := 2 + (n + n)
  have hk : 2 ≤ k := by dsimp only [k]; omega
  have hN : 2 ≤ N := by dsimp only [N]; omega
  have hK : K ≤ N := by dsimp only [K, N, k]; omega
  obtain ⟨uD, ω, CD, huD, hω, hCD, hdet⟩ := deterministic_contact_square h1 h2 h3 η n
  obtain ⟨uI, huI, htest⟩ := attractedTransfer_measurable_bounded h1 h3 η N hN
  obtain ⟨a, κ, D₀, CS, ha, hκ, hD₀, hCS, hscale⟩ :=
    exists_contact_scales k K (otherPairs (tensorContactLabels n)).card hk hK (G₀ := G₀) hω
  obtain ⟨J, hJ, hmoment⟩ := annealed_endpoint_product η N B
  refine ⟨a, κ, D₀, min (2 * Real.pi) (min uD uI), CD * CS * J.toReal,
    ha, by simpa only [k, Nat.cast_add, Nat.cast_ofNat] using hκ, hD₀, lt_min (by positivity) (lt_min huD huI), ?_⟩
  intro d v hw l hl hlt D s hdD hDcut hs hs₂ g hg hpG hg₀ hg' hgs
    Ω _ P _ A hA hprob hRh
  have hwD : WeakCoupling η uD d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_left _ _)) }
  have hwI : WeakCoupling η uI d v :=
    { hw with coupling_le := hw.coupling_le.trans ((min_le_right _ _).trans (min_le_right _ _)) }
  have hwM : WeakCoupling η (2 * Real.pi) d v :=
    { hw with coupling_le := hw.coupling_le.trans (min_le_left _ _) }
  have hD : 0 < D := by linarith [hw.d_pos]
  let T := D ^ a
  let r := Real.sqrt D
  let R := 3 * D ^ (-a)
  let ρ := 2 * D
  let L := max G₀ 0 * D ^ (-(2 * a))
  have hsc := hscale D hD hDcut
  change 0 < T ∧ T ≤ 1 ∧ r ^ 2 ≤ T / 2 ∧ 0 < ρ ∧ ρ ≤ r ∧ r ≤ 1 / 16 ∧
    1 ≤ R ∧ r * R ≤ 1 ∧ D ≤ 1 / 8 ∧ 2 * (9 / 8 * D) < 1 ∧
    2 * D ^ (-a) + ρ / 2 ≤ R ∧ T⁻¹ ^ N * R ^ (2 * K) *
      (r + (1 + |Real.log r|) ^ (otherPairs (tensorContactLabels n)).card *
        ((ρ / r) ^ ω + (2 * max G₀ 0 * D ^ (-(2 * a)) + 1 + R) * ρ)) ≤ CS * D ^ κ at hsc
  obtain ⟨hT, hT₁, hrT, hρ, hρr, hr₁, hR, hrR, hD₁, hDsmall, hRs, hsc⟩ := hsc
  have hdr : d ≤ r := (show d ≤ ρ by dsimp only [ρ]; linarith [hw.d_pos]).trans hρr
  have hdT : d ^ 2 ≤ T / 2 := (pow_le_pow_left₀ hw.d_pos.le hdr 2).trans hrT
  have hρD : 9 / 8 * D < ρ := by dsimp only [ρ]; linarith
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hgL (X) : ‖fderiv ℝ g X‖ ≤ L :=
    (hg' X).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  let φ := tensorSquare (multiplierChange η d v l D g)
  let F : (Fin N → Plane) → ℝ := attractedTransfer η d v l s (s + T) φ
  have ⟨hφ, hφb⟩ := tensor_multiplier_measurable_bounded η (v := v) (zero_lt_one.trans_le hl) hlt
    hw.d_pos hdD g hg.continuous hg₀
  obtain ⟨M, _, _, hF, hF'⟩ := htest hwI hl hlt (by linarith : d ^ 2 ≤ T) hT₁
    (by linarith : 1 ≤ s + T - T) φ hφ hφb
  rw [add_sub_cancel_right] at hF hF'
  let Q (ω : Ω) := ∫ Z, F Z ∂Measure.pi (fun _ : Fin N => A ω)
  change Integrable Q P ∧ |∫ ω, Q ω ∂P| ≤ _
  refine ⟨integrable_random_product_test P A hA hprob F hF hF', ?_⟩
  let W := endpointFactors η d v l (n := N)
  let c := CD * CS * referenceCoupling η d v ^ 2 * D ^ κ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hFn (Z) : |F Z| ≤ c * W Z := by
    have hdetZ := hdet d v hwD hl hlt hs hs₂ hT₁ hrT hdT hdr hρ hρr hr₁ hR hrR hdD hD₁
      hρD hDsmall g hL hg hpG hg₀ hgL (fun X hX i => by linarith [hgs X hX i]) Z
    refine hdetZ.trans ?_
    have hsc' : T⁻¹ ^ N * R ^ (2 * K) *
        (r + (1 + |Real.log r|) ^ (otherPairs (tensorContactLabels n)).card *
          ((ρ / r) ^ ω + (2 * L + 1 + R) * ρ)) ≤ CS * D ^ κ := by
      convert hsc using 4
      unfold L
      ring
    calc
      _ = (CD * referenceCoupling η d v ^ 2 * W Z) *
          (T⁻¹ ^ N * R ^ (2 * K) * (r + (1 + |Real.log r|) ^ (otherPairs (tensorContactLabels n)).card *
            ((ρ / r) ^ ω + (2 * L + 1 + R) * ρ))) := by dsimp only [W, N, K, k]; ring
      _ ≤ (CD * referenceCoupling η d v ^ 2 * W Z) * (CS * D ^ κ) :=
        mul_le_mul_of_nonneg_left hsc'
          (mul_nonneg (mul_nonneg hCD (sq_nonneg _)) (endpointFactors_nonneg hwM l Z))
      _ = _ := by unfold c; ring
  obtain ⟨A', hA', hprob', hAA'⟩ := exists_probability_version P A hA hprob
  let : ∀ ω, IsProbabilityMeasure (A' ω) := hprob'
  have hRh' (h : ℝ) (hdh : d ≤ h) (hh : h ≤ 1) :
      (∫⁻ ω, ENNReal.ofReal (pairDensity η l h (A' ω)) ∂P) ≤
        ENNReal.ofReal (B * gammaFactor η d v h) := by
    rw [lintegral_congr_ae (hAA'.mono fun ω hω => by rw [hω])]
    exact hRh h hdh hh
  have hW : (∫⁻ Z, ENNReal.ofReal (W Z)
      ∂(P.bind fun ω => Measure.pi fun _ : Fin N => A' ω)) ≤ J := by
    unfold W endpointFactors
    simp_rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ =>
      zero_le_one.trans (KPZ.one_le_gammaFactor hwM (min_le_right _ _)))]
    exact hmoment hwM hl hlt P A' hA' hRh'
  have hQe : (∫ ω, Q ω ∂P) = ∫ ω, ∫ Z, F Z ∂Measure.pi (fun _ : Fin N => A' ω) ∂P :=
    integral_congr_ae (hAA'.mono fun ω hω => by
      change (∫ Z, F Z ∂Measure.pi (fun _ : Fin N => A ω)) =
        ∫ Z, F Z ∂Measure.pi (fun _ : Fin N => A' ω)
      rw [hω])
  rw [hQe]
  calc
    _ ≤ c * J.toReal := abs_integral_random_product_le P A' hA' F hF hF' W
      hc hFn hJ hW
    _ = _ := by unfold c; ring

end KPZ
