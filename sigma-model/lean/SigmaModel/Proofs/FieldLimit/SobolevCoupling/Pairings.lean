module

public import SigmaModel.Statements.FieldLimit.PathRates
public import SigmaModel.Proofs.Field.Paths.CutoffPairing
public import SigmaModel.Proofs.Bg.Laws.Wasserstein.HNegSeparable
public import SigmaModel.Proofs.FieldLimit.SobolevCoupling.ClosedFamily

/-! Pairing identities for the finite reconstruction in L8297–L8304. -/

public section

open MeasureTheory Set
open scoped SchwartzMap ENNReal

namespace SigmaModel.SobolevCoupling

private theorem cutoff_product_zero {χ : E2 → ℝ} {g : 𝓢(E2, ℂ)}
    (hg : tsupport g ⊆ (tsupport χ)ᶜ) (x : E2) :
    (χ x : ℂ) * g x = 0 := by
  by_cases hx : χ x = 0
  · simp [hx]
  · have hχ : x ∈ tsupport χ := subset_tsupport χ hx
    have hg' : g x = 0 := by
      by_contra hn
      exact (hg (subset_tsupport (⇑g) hn)) hχ
    simp [hg']

theorem spin_support {n : ℕ} {ε T : ℝ} {χ : E2 → ℝ} {U : ℝ → E2 → Amb n}
    {X : PathSpace n ε T} (hX : IsCutoffPath χ U X) :
    ∀ t, Distribution.IsVanishingOn (fun a : 𝓢(E2, ℂ) => (X t).toDistr a)
      (tsupport χ)ᶜ := by
  intro t g hg
  change (X t).toDistr g = 0
  rw [hX t g]
  have hz : (fun x => (g x * (χ x : ℂ)) • toC (U t x)) = 0 := by
    funext x
    rw [mul_comm, cutoff_product_zero hg, zero_smul]
    rfl
  rw [hz]
  exact integral_zero E2 _

theorem spin_pairing_agree {n : ℕ} {α ε T : ℝ} {χ : E2 → ℝ} {U : ℝ → E2 → Amb n}
    {X : PathSpace n ε T} {X' : PathSpace n α T}
    (hX : IsCutoffPath χ U X) (hX' : IsCutoffPath χ U X') :
    ∀ t g, (X t).toDistr g = (X' t).toDistr g := by
  intro t g
  rw [hX t g, hX' t g]

theorem spin_profile_pairing {n k : ℕ} {ε T : ℝ} {χ : E2 → ℝ} {U : ℝ → E2 → Amb n}
    {X : PathSpace n ε T} {V : ProfilePath n k T}
    {f : Fin k → E2 → ℝ} {g : Fin k → 𝓢(E2, ℂ)}
    (hX : IsCutoffPath χ U X)
    (hV : ∀ t i c, V t (i, c) = (∫ x, f i x • U t x) c)
    (hg : ∀ i x, (χ x : ℂ) * g i x = (f i x : ℂ)) :
    ∀ t i, (X t).toDistr (g i) = toC (WithLp.toLp 2 fun c => V t (i, c)) := by
  intro t i
  let J : Amb n →ₗᵢ[ℝ] FieldPaths.ComplexValues n :=
    { (FieldPaths.complexify n).toLinearMap with
      norm_map' := fun u => by
        change ‖FieldPaths.complexify n u‖ = ‖u‖
        rw [FieldPaths.complexify_apply, FieldPaths.norm_toC] }
  have hJ (u : Amb n) : J u = toC u := FieldPaths.complexify_apply u
  have hv : (WithLp.toLp 2 fun c => V t (i, c)) = ∫ x, f i x • U t x := by
    apply PiLp.ext
    exact fun c => hV t i c
  rw [hX t (g i), hv, ← hJ, ← J.integral_comp_comm]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mul_comm, hg, map_smul, hJ]
  rfl

private theorem continuous_pairing {n : ℕ} {ε T : ℝ}
    (t : Icc (0 : ℝ) T) (g : 𝓢(E2, ℂ)) :
    Continuous (fun X : PathSpace n ε T => (X t).toDistr g) :=
  (FieldPaths.continuous_bessel_pairing g).comp (continuous_eval_const t)

theorem limit_support {n : ℕ} {ε T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n}
    {W : (ℝ × E2 → ℝ) → Ω → Amb n} {h χ : E2 → ℝ} {Y : Ω → PathSpace n ε T}
    (hd : IsLimitData P E W) (hY : IsLimitPath P E W h χ Y) :
    ∀ᵐ o ∂P, ∀ t, Distribution.IsVanishingOn (fun a : 𝓢(E2, ℂ) => (Y o t).toDistr a)
      (tsupport χ)ᶜ := by
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let I := Icc (0 : ℝ) T × {g : 𝓢(E2, ℂ) // tsupport g ⊆ (tsupport χ)ᶜ}
  let F (i : I) : Set (PathSpace n ε T) := {y | (y i.1).toDistr i.2.1 = 0}
  have hc (i : I) : IsClosed (F i) :=
    isClosed_eq (continuous_pairing i.1 i.2.1) continuous_const
  have hv (i : I) : ∀ᵐ o ∂P, Y o ∈ F i := by
    have hz (x : E2) := cutoff_product_zero i.2.2 x
    have hre : (fun x => (i.2.1 x).re * χ x) = 0 := by
      funext x
      have hh := congrArg Complex.re (hz x)
      simpa [Complex.mul_re, mul_comm] using hh
    have him : (fun x => (i.2.1 x).im * χ x) = 0 := by
      funext x
      have hh := congrArg Complex.im (hz x)
      simpa [Complex.mul_im, mul_comm] using hh
    filter_upwards [hY i.1 i.2.1,
      FieldPaths.limitField_zero (h := h) (t := i.1) hd] with o ho ho'
    change (Y o i.1).toDistr i.2.1 = 0
    rw [ho, hre, him, show limitField E W h i.1 0 o = 0 from ho']
    simp [← FieldPaths.complexify_apply]
  filter_upwards [ae_forall_mem_closed hc hv] with o ho
  exact fun t g hg => ho (t, ⟨g, hg⟩)

theorem limit_pairing_agree {n : ℕ} {α ε T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Ω → Amb n} {W : (ℝ × E2 → ℝ) → Ω → Amb n}
    {h χ : E2 → ℝ} {Y : Ω → PathSpace n ε T} {Y' : Ω → PathSpace n α T}
    (hY : IsLimitPath P E W h χ Y) (hY' : IsLimitPath P E W h χ Y') :
    ∀ᵐ o ∂P, ∀ t g, (Y o t).toDistr g = (Y' o t).toDistr g := by
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let : SecondCountableTopology (HNeg n α) := Bg.HNegSeparable.proof n α
  let I := Icc (0 : ℝ) T × 𝓢(E2, ℂ)
  let F (i : I) : Set (PathSpace n ε T × PathSpace n α T) :=
    {y | (y.1 i.1).toDistr i.2 = (y.2 i.1).toDistr i.2}
  have hc (i : I) : IsClosed (F i) :=
    isClosed_eq ((continuous_pairing i.1 i.2).comp continuous_fst)
      ((continuous_pairing i.1 i.2).comp continuous_snd)
  have hv (i : I) : ∀ᵐ o ∂P, (Y o, Y' o) ∈ F i := by
    filter_upwards [hY i.1 i.2, hY' i.1 i.2] with o ho ho'
    exact ho.trans ho'.symm
  filter_upwards [ae_forall_mem_closed hc hv] with o ho
  exact fun t g => ho (t, g)

theorem limit_profile_pairing {n k : ℕ} {ε T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : Ω → Amb n}
    {W : (ℝ × E2 → ℝ) → Ω → Amb n} {h χ : E2 → ℝ} {Y : Ω → PathSpace n ε T}
    {V : Ω → ProfilePath n k T}
    {f : Fin k → E2 → ℝ} {g : Fin k → 𝓢(E2, ℂ)}
    (hd : IsLimitData P E W) (hY : IsLimitPath P E W h χ Y)
    (hV : ∀ t i, ∀ᵐ o ∂P, ∀ c, V o t (i, c) = limitField E W h t (f i) o c)
    (hg : ∀ i x, (χ x : ℂ) * g i x = (f i x : ℂ)) :
    ∀ᵐ o ∂P, ∀ t i, (Y o t).toDistr (g i) = toC (WithLp.toLp 2 fun c => V o t (i, c)) := by
  let : SecondCountableTopology (HNeg n ε) := Bg.HNegSeparable.proof n ε
  let I := Icc (0 : ℝ) T × Fin k
  let F (i : I) : Set (PathSpace n ε T × ProfilePath n k T) :=
    {y | (y.1 i.1).toDistr (g i.2) = toC (WithLp.toLp 2 fun c => y.2 i.1 (i.2, c))}
  have hc (i : I) : IsClosed (F i) := by
    apply isClosed_eq ((continuous_pairing i.1 (g i.2)).comp continuous_fst)
    rw [show (fun y : PathSpace n ε T × ProfilePath n k T =>
      toC (WithLp.toLp 2 fun c => y.2 i.1 (i.2, c))) =
      fun y => FieldPaths.complexify n (WithLp.toLp 2 fun c => y.2 i.1 (i.2, c)) from
      funext fun _ => (FieldPaths.complexify_apply _).symm]
    apply (FieldPaths.complexify n).continuous.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro c
    exact (PiLp.continuous_apply 2 _ (i.2, c)).comp
      ((continuous_eval_const i.1).comp continuous_snd)
  have hv (i : I) : ∀ᵐ o ∂P, (Y o, V o) ∈ F i := by
    have hre : (fun x => (g i.2 x).re * χ x) = f i.2 := by
      funext x
      have hh := congrArg Complex.re (hg i.2 x)
      simpa [Complex.mul_re, mul_comm] using hh
    have him : (fun x => (g i.2 x).im * χ x) = 0 := by
      funext x
      have hh := congrArg Complex.im (hg i.2 x)
      simpa [Complex.mul_im, mul_comm] using hh
    filter_upwards [hY i.1 (g i.2), hV i.1 i.2,
      FieldPaths.limitField_zero (h := h) (t := i.1) hd] with o ho hv ho'
    change (Y o i.1).toDistr (g i.2) = toC (WithLp.toLp 2 fun c => V o i.1 (i.2, c))
    have hvec : (WithLp.toLp 2 fun c => V o i.1 (i.2, c)) =
        limitField E W h i.1 (f i.2) o := PiLp.ext hv
    rw [ho, hre, him, hvec, show limitField E W h i.1 0 o = 0 from ho']
    simp [← FieldPaths.complexify_apply]
  filter_upwards [ae_forall_mem_closed hc hv] with o ho
  exact fun t i => ho (t, i)

end SigmaModel.SobolevCoupling
