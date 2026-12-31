module

public import SigmaModel.Proofs.FieldLimit.Coupling.Range
public import SigmaModel.Statements.FieldLimit.Values
public import SigmaModel.Proofs.Mob.Normalizer.Mollifier

/-! # Common range and cutoff for the five quantitative field inputs,
L7883–L7906, L7932–L7975 and L8181–L8223. -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingProof

/-- The conclusions of the field-value, drift and direction estimates at one
selected prefix. All five constants have been enlarged to one common constant. -/
structure FieldRangeBounds (n L R : ℕ) [NeZero R] [NeZero L]
    (β r B c : ℝ) (ρ : ℝ → ℝ) (ζ h : E2 → ℝ) (S : ℕ → ℝ) (T C : ℝ) : Prop where
  value : let k := fieldLevel L r B
    let m := fieldSide L r B
    ∀ f : E2 → ℝ, ContDiff ℝ 1 f → fieldJet 1 f < ⊤ →
      eLpNorm (fun q => fieldSpinValue β r B (fieldLocalize ζ h m f) q -
        fieldSmooth (L := L) ρ c S k m ζ h f q) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal (C / m) * fieldJet 1 f
  anchorNorm : ∀ q : Config (Site R R) n,
    ‖fieldMeanAnchor (L := L) ρ c S (fieldLevel L r B) (fieldSide L r B) ζ h q‖ ≤ 1
  anchor : let k := fieldLevel L r B
    let m := fieldSide L r B
    ∀ f : E2 → ℝ, Integrable f → (∫ x, f x) = 0 →
      eLpNorm (fieldSmooth (L := L) ρ c S k m ζ h f) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal (C * Real.sqrt (Real.log (2 * m))) * eLpNorm f 1 volume
  gamma : let k := fieldLevel L r B
    let m := fieldSide L r B
    let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    ∀ f g : E2 → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 g →
      fieldJet 1 f < ⊤ → fieldJet 1 g < ⊤ →
      eLpNorm (fun q => fieldGamma (pointTime β r) (Y f) (Y g) q -
        (∫ x, f x * g x) • mobProjection (e q)) 2 (torusLaw β R R n) ≤
          ENNReal.ofReal (C / m ^ 2) * fieldJet 1 f * fieldJet 1 g
  drift : let k := fieldLevel L r B
    let m := fieldSide L r B
    let θ := pointTime β r
    let μ := torusLaw β R R n
    let Y := fieldSmooth (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    ∀ (P : (ℝ≥0 → ℂ) → FunL2 μ →L[ℂ] FunL2 μ),
      Bg.Spectrum.IsFormCalculus (gradGraph μ) P →
      ∀ f : E2 → ℝ, ContDiff ℝ 4 f → fieldJet 4 f < ⊤ →
      ∃ y a d : Fin n → FunL2 μ,
        (∀ i, (y i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y f q i : ℂ)) ∧
        (∀ i, Bg.Spectrum.IsGenerator (gradGraph μ) (y i) (a i)) ∧
        (∀ i, (d i : Config (Site R R) n → ℂ) =ᵐ[μ] fun q => (Y (fieldLap f) q i : ℂ)) ∧
        ENNReal.ofReal (Real.sqrt (∑ i, ‖P (fieldDualSymbol θ) (θ • a i - d i)‖ ^ 2)) ≤
          ENNReal.ofReal (C / m) * fieldJet 4 f
  direction : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
    ∀ s : ℝ, 1 ≤ s → s ≤ (fieldSide L r B) ^ (1 / 32 : ℝ) →
    let E := fun o => anchorDir β r B h (fun u => q u o)
    let E₀ := fun o => anchorDir β r B h (fun u => q (u + (s * pointTime β r).toNNReal) o)
    let e := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S
      (fieldLevel L r B) (fieldSide L r B) ζ h
    P.map E = (sphUnif n).map Subtype.val ∧
      eLpNorm (E₀ - E) 2 P ≤ ENNReal.ofReal (C / fieldSide L r B) ∧
      ∀ u ∈ Icc 0 (s + T),
        eLpNorm (fun o => e (q ((u * pointTime β r).toNNReal) o) - E o) 2 P ≤
          ENNReal.ofReal (C / fieldSide L r B)

/-- Simultaneous choice of the uniform constants of the physical estimates.
Each hypothesis is a named FieldLimit input. -/
theorem choose_field_range_bounds (hscale : FieldScale.Stmt)
    (hval : FieldValueApprox.Stmt) (hanc : FieldValueAnchor.Stmt)
    (hgam : FieldValueGamma.Stmt) (hdr : FieldDrift.Stmt) (hdir : FieldCouplingDirection.Stmt) :
    ∀ n : ℕ, 3 ≤ n → ∃ L : ℕ, 4 ≤ L ∧ IsDyadic L ∧
      ∀ [NeZero L], ∀ a : ℝ, 0 < a → ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (h : E2 → ℝ), IsAnchorWeight h → ∀ T A : ℝ, 0 < T → 0 < A →
      ∃ (C M c : ℝ) (ρ : ℝ → ℝ) (ζ : E2 → ℝ), 1 ≤ C ∧ 1 ≤ M ∧
        0 < c ∧ IsMobMollifier ρ ∧ IsFieldCutoff ζ ∧
        ∀ (β : ℝ) (R : ℕ) [NeZero R] (r B : ℝ), IsFieldRange n a β₀ M β R r B →
        ∃ S : ℕ → ℝ, max 1 (2 * A) ≤ fieldSide L r B ∧
          ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)) ∧
          FieldRangeBounds n L R β r B c ρ ζ h S T C := by
  intro n hn
  obtain ⟨Lv, hLv, hv⟩ := hval n hn
  obtain ⟨La, hLa, ha⟩ := hanc n hn
  obtain ⟨Lg, hLg, hg⟩ := hgam n hn
  obtain ⟨Ld, hLd, hd⟩ := hdr n hn
  obtain ⟨Le, hLe, he⟩ := hdir n hn
  obtain ⟨L, hL, hdy⟩ := exists_dyadic_ge (Lv + La + Lg + Ld + Le + 4)
  have hL₄ : 4 ≤ L := by omega
  refine ⟨L, hL₄, hdy, ?_⟩
  intro _ a hapos
  obtain ⟨bv, cv, hbv, hcv, hv⟩ := hv L (by omega) hdy a hapos
  obtain ⟨ba, ca, hba, hca, ha⟩ := ha L (by omega) hdy a hapos
  obtain ⟨bg, cg, hbg, hcg, hg⟩ := hg L (by omega) hdy a hapos
  obtain ⟨bd, cd, hbd, hcd, hd⟩ := hd L (by omega) hdy a hapos
  obtain ⟨be, ce, hbe, hce, he⟩ := he L (by omega) hdy a hapos
  let b := bv + ba + bg + bd + be
  let c := cv + ca + cg + cd + ce
  have hb : 0 < b := by positivity
  have hc : 0 < c := by positivity
  refine ⟨b, hb, ?_⟩
  intro h hh T A hT hA
  obtain ⟨ρ, hρ⟩ := MobNormalizer.exists_mollifier
  obtain ⟨ζ, hζ⟩ := exists_fieldCutoff
  obtain ⟨Cv, Mv, hCv, hMv, hv⟩ := hv c (by dsimp [c]; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨Ca, Ma, hCa, hMa, ha⟩ := ha c (by dsimp [c]; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨Cg, Mg, hCg, hMg, hg⟩ := hg c (by dsimp [c]; linarith) ζ h ρ hζ hh hρ 2 le_rfl
  obtain ⟨Cd, Md, hCd, hMd, hd⟩ := hd c (by dsimp [c]; linarith) ρ ζ h hρ hζ hh
  obtain ⟨Ce, Me, hCe, hMe, he⟩ := he c (by dsimp [c]; linarith) ρ ζ h hρ hζ hh T hT
  obtain ⟨M₀, hM₀, hgeom⟩ := field_range_geometry n L hn hL₄ hscale c (max 1 (2 * A))
    hc (le_max_left _ _) ρ hρ
  let C := 1 + Cv + Ca + Cg + Cd + Ce
  let M := M₀ + Mv + Ma + Mg + Md + Me
  refine ⟨C, M, c, ρ, ζ, by dsimp [C]; linarith, by dsimp [M]; linarith,
    hc, hρ, hζ, ?_⟩
  intro β R _ r B hRange
  have hMr : M ≤ r := hRange.2.2.2.1
  have hMB : M ≤ B := hRange.2.2.2.2.1
  obtain ⟨S, hS, hside, hsmooth⟩ := hgeom β r B
    (by dsimp [M] at hMr; linarith) (by dsimp [M] at hMB; linarith) hRange.2.2.2.2.2
  let m := fieldSide L r B
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hside)
  have hv := hv β R r B (fieldRange_mono (by dsimp [b]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have ha := ha β R r B (fieldRange_mono (by dsimp [b]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have hg := hg β R r B (fieldRange_mono (by dsimp [b]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have hd := hd β R r B (fieldRange_mono (by dsimp [b]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  have he := he β R r B (fieldRange_mono (by dsimp [b]; linarith)
    (by dsimp [M]; linarith) hRange) S hS
  dsimp only at hv ha hg hd he
  simp only [ENNReal.ofReal_ofNat] at hv ha hg
  refine ⟨S, hside, hsmooth, ⟨?_, ha.1, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only
    intro f hf hjet
    apply (hv f hf hjet).trans
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hm.le)) le_rfl
  · dsimp only
    intro f hf hmass
    apply (ha.2.2 f hf hmass).trans
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.sqrt_nonneg _))) le_rfl
  · dsimp only
    intro f g hf hg' hfj hgj
    apply (hg f g hf hg' hfj hgj).trans
    exact mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg m))) le_rfl) le_rfl
  · dsimp only
    intro P hP f hf hjet
    obtain ⟨y, a, d, hy, ha, hd', hb⟩ := hd P hP f hf hjet
    refine ⟨y, a, d, hy, ha, hd', hb.trans ?_⟩
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hm.le)) le_rfl
  · dsimp only
    intro Ω _ P _ q hq s hs hs'
    obtain ⟨hE, hE₀, hnear⟩ := he Ω P q hq s hs hs'
    have hC : ENNReal.ofReal (Ce / m) ≤ ENNReal.ofReal (C / m) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by dsimp [C]; linarith) hm.le)
    exact ⟨hE, hE₀.trans hC, fun t ht => (hnear t ht).trans hC⟩

end SigmaModel.FieldCouplingProof
