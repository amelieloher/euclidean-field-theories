module

public import KPZ.Proofs.Foundations.Flow.InterpolationMain.FreshTests
import KPZ.Proofs.Foundations.Flow.InterpolationMain.TestIntegrals
import KPZ.Proofs.Foundations.Flow.Interpolation.InverseStep

/-!
# Weighted expectations of the first and second mass increments

The first increment is paired with the updated test. The second increment
can be paired with a past test, since moving that test across the step costs
a cubic error. The two formulas integrate out the fresh slab exactly.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ.Foundations.InterpolationMain

variable {η : Mollifier} {d v : ℝ} {l : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ξ : NoiseSpace l → Ω → ℝ} {n : ℕ}

@[expose] public def HasPastVersion (P : Measure Ω) (ξ : NoiseSpace l → Ω → ℝ)
    (s : ℝ) (Z : Ω → ℝ) : Prop :=
  ∃ V : Ω → ℝ, Measurable[noiseSigma ξ (Icc 0 s ×ˢ univ)] V ∧ Z =ᵐ[P] V

omit [IsProbabilityMeasure P] in
public theorem HasPastVersion.mul {s : ℝ} {Y Z : Ω → ℝ}
    (hY : HasPastVersion P ξ s Y) (hZ : HasPastVersion P ξ s Z) :
    HasPastVersion P ξ s (fun ω => Y ω * Z ω) := by
  obtain ⟨Y', hmY, heY⟩ := hY
  obtain ⟨Z', hmZ, heZ⟩ := hZ
  exact ⟨fun ω => Y' ω * Z' ω, hmY.mul hmZ, heY.mul heZ⟩

private theorem memLp_two_of_four {Z : Ω → ℝ} (hZ : MemLp Z 4 P) : MemLp Z 2 P :=
  hZ.mono_exponent (by norm_num)

omit [IsProbabilityMeasure P] in
private theorem memLp_two_mul_four {Y Z : Ω → ℝ}
    (hY : MemLp Y 4 P) (hZ : MemLp Z 4 P) : MemLp (fun ω => Y ω * Z ω) 2 P := by
  have hc : ENNReal.HolderTriple 4 4 2 := by
    have h : Real.HolderTriple 4 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    simpa using h.ennrealOfReal
  exact hY.mul hZ

omit [IsProbabilityMeasure P] in
private theorem integrable_mul_two {Y Z : Ω → ℝ}
    (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) : Integrable (fun ω => Y ω * Z ω) P := by
  let : ENNReal.HolderConjugate 2 2 := NNReal.HolderConjugate.two_two.coe_ennreal
  exact hY.integrable_mul hZ

public theorem weighted_slab_ae (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] {G : (Fin n → Path) → ℝ}
    (hG : Measurable G) {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B)
    {Z : Ω → ℝ} (hZ : HasPastVersion P ξ s Z) (hZ₂ : MemLp Z 2 P) :
    ∫ ω, Z ω * testAt η d v ξ t Λ G ω ∂P =
      ∫ ω, Z ω * testAt η d v ξ s Λ
        (fun X => G X * Real.exp (slabCovariance (torusPotential η d v l) s t X)) ω ∂P := by
  obtain ⟨Z', hm, he⟩ := hZ
  have hz : MemLp Z' 2 P := hZ₂.ae_eq he
  let D := (eLpNorm Z' 2 P).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hn : eLpNorm Z' 2 P ≤ ENNReal.ofReal D := (ENNReal.ofReal_toReal hz.eLpNorm_ne_top).ge
  let H (X : Fin n → Path) := G X * Real.exp (slabCovariance (torusPotential η d v l) s t X)
  calc
    _ = ∫ ω, Z' ω * testAt η d v ξ t Λ G ω ∂P :=
      integral_congr_ae (he.mul EventuallyEq.rfl)
    _ = ∫ ω, Z' ω * testAt η d v ξ s Λ H ω ∂P :=
      weighted_slab_test hξ hd hv hdl hc hK hb hs hst Λ hG hB hGb hm hD hn
    _ = _ := integral_congr_ae (he.symm.mul EventuallyEq.rfl)

private theorem weighted_mass_ae (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hw : ∀ u ω, Measurable (fun X => weight η d v ξ (Icc 0 u) X ω))
    {Z : Ω → ℝ} (hZ : HasPastVersion P ξ s Z) (hZ₂ : MemLp Z 2 P) :
    ∫ ω, Z ω * massAt η d v ξ t μ ω ∂P = ∫ ω, Z ω * massAt η d v ξ s μ ω ∂P := by
  obtain ⟨Z', hm, he⟩ := hZ
  have hz : MemLp Z' 2 P := hZ₂.ae_eq he
  let D := (eLpNorm Z' 2 P).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hn : eLpNorm Z' 2 P ≤ ENNReal.ofReal D := (ENNReal.ofReal_toReal hz.eLpNorm_ne_top).ge
  calc
    _ = ∫ ω, Z' ω * massAt η d v ξ t μ ω ∂P := integral_congr_ae (he.mul EventuallyEq.rfl)
    _ = ∫ ω, Z' ω * massAt η d v ξ s μ ω ∂P :=
      InterpolationProof.weighted_mass_step hξ hd hv hdl hc hK hb hs hst μ hw hm hD hn
    _ = _ := integral_congr_ae (he.symm.mul EventuallyEq.rfl)

public theorem weighted_first_mass_increment (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (Λ : Measure (Fin n → Path)) [IsFiniteMeasure Λ] (μ : Measure Path) [IsProbabilityMeasure μ]
    {G : (Fin n → Path) → ℝ} (hG : Measurable G)
    {B : ℝ} (hB : 0 ≤ B) (hGb : ∀ X, ‖G X‖ ≤ B)
    {Z : Ω → ℝ} (hZ : HasPastVersion P ξ s Z) (hZ₄ : MemLp Z 4 P)
    (hMass : HasPastVersion P ξ s (massAt η d v ξ s μ))
    (hMₛ : MemLp (massAt η d v ξ s μ) 4 P) (hMₜ : MemLp (massAt η d v ξ t μ) 4 P)
    (hiμ : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P,
      Integrable (fun X => weight η d v ξ (Icc 0 u) X ω) μ) :
    let c := torusPotential η d v l
    ∫ ω, Z ω * ((massAt η d v ξ t μ ω - massAt η d v ξ s μ ω) *
      testAt η d v ξ t Λ G ω) ∂P =
      ∫ ω, Z ω * testAt η d v ξ s (appendLaw Λ μ) (fun X =>
        G (Fin.init X) * (Real.exp (slabCovariance c s t X) -
          Real.exp (slabCovariance c s t (Fin.init X)))) ω ∂P := by
  intro c
  let M := fun u => massAt η d v ξ u μ
  let A := fun u => testAt η d v ξ u Λ G
  let Λ' := appendLaw Λ μ
  let S (X : Fin n → Path) := Real.exp (slabCovariance c s t X)
  let W (X : Fin (n + 1) → Path) := Real.exp (slabCovariance c s t X)
  let G₁ (X : Fin (n + 1) → Path) := G (Fin.init X) * W X
  let G₀ (X : Fin (n + 1) → Path) := G (Fin.init X) * S (Fin.init X)
  have hmS : Measurable S := (measurable_slabCovariance hc.measurable s t).exp
  have hmW : Measurable W := (measurable_slabCovariance hc.measurable s t).exp
  have hm₁ : Measurable G₁ := (hG.comp measurable_init).mul hmW
  have hm₀ : Measurable G₀ := (hG.mul hmS).comp measurable_init
  have bExp (X : Fin n → Path) : ‖G X * S X‖ ≤ B * Real.exp (n ^ 2 * K * (t - s)) := by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hGb _) (Real.exp_le_exp.mpr (slabCovariance_bounds hK hb hst X).2)
      (Real.exp_nonneg _) hB
  have hb₁ (X : Fin (n + 1) → Path) : ‖G₁ X‖ ≤ B * Real.exp ((n + 1) ^ 2 * K * (t - s)) := by
    dsimp only [G₁, W]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hGb _) (Real.exp_le_exp.mpr (by
      have h := (slabCovariance_bounds hK hb hst X).2
      simpa only [Nat.cast_add, Nat.cast_one] using h)) (Real.exp_nonneg _) hB
  have ht := hs.trans hst
  have hA₂ : MemLp (A t) 2 P := by
    simpa using test_memLp hξ hd hv hdl Λ ht (show (1 : ℝ) ≤ 2 by norm_num) hG hB hGb
  have iΛ (u : ℝ) (hu : 0 ≤ u) : ∀ᵐ ω ∂P,
      Integrable (fun X => tupleWeight η d v ξ u X ω) Λ :=
    (integrable_tupleWeight_prod hξ hd hv hdl Λ hu).prod_left_ae
  have hZ₂ := memLp_two_of_four hZ₄
  have hZs := memLp_two_mul_four hZ₄ hMₛ
  have hZt := memLp_two_mul_four hZ₄ hMₜ
  have i₁ := integrable_mul_two hZt hA₂
  have i₀ := integrable_mul_two hZs hA₂
  have i₁' : Integrable (fun ω => Z ω * testAt η d v ξ s Λ' G₁ ω) P := by
    apply integrable_mul_two hZ₂
    simpa using test_memLp hξ hd hv hdl Λ' hs (show (1 : ℝ) ≤ 2 by norm_num) hm₁
      (mul_nonneg hB (Real.exp_nonneg _)) hb₁
  have i₀' : Integrable (fun ω => Z ω * testAt η d v ξ s Λ' G₀ ω) P := by
    apply integrable_mul_two hZ₂
    simpa using test_memLp hξ hd hv hdl Λ' hs (show (1 : ℝ) ≤ 2 by norm_num) hm₀
      (mul_nonneg hB (Real.exp_nonneg _)) (fun X => bExp (Fin.init X))
  have e₁ : (∫ ω, (Z ω * M t ω) * A t ω ∂P) =
      ∫ ω, Z ω * testAt η d v ξ s Λ' G₁ ω ∂P := calc
    _ = ∫ ω, Z ω * testAt η d v ξ t Λ' (G ∘ Fin.init) ω ∂P := by
      apply integral_congr_ae
      filter_upwards [iΛ t ht, hiμ t ⟨hst, le_rfl⟩] with ω hΛ hμ
      rw [test_append_mass Λ μ hG hGb hΛ hμ]
      change (Z ω * M t ω) * A t ω = Z ω * (A t ω * M t ω)
      ring
    _ = _ := weighted_slab_ae hξ hd hv hdl hc hK hb hs hst Λ'
      (hG.comp measurable_init) hB (fun X => hGb (Fin.init X)) hZ hZ₂
  have e₀ : (∫ ω, (Z ω * M s ω) * A t ω ∂P) =
      ∫ ω, Z ω * testAt η d v ξ s Λ' G₀ ω ∂P := calc
    _ = ∫ ω, (Z ω * M s ω) * testAt η d v ξ s Λ (fun X => G X * S X) ω ∂P :=
      weighted_slab_ae hξ hd hv hdl hc hK hb hs hst Λ hG hB hGb (hZ.mul hMass) hZs
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [iΛ s hs, hiμ s ⟨le_rfl, hst⟩] with ω hΛ hμ
      have h := test_append_mass Λ μ (G := fun X => G X * S X) (hG.mul hmS) bExp hΛ hμ
      change Z ω * M s ω * testAt η d v ξ s Λ (fun X => G X * S X) ω =
        Z ω * testAt η d v ξ s Λ' ((fun X => G X * S X) ∘ Fin.init) ω
      rw [h]
      change Z ω * M s ω * _ = Z ω * (_ * M s ω)
      ring
  change (∫ ω, Z ω * ((M t ω - M s ω) * A t ω) ∂P) = _
  simp_rw [sub_mul, mul_sub, ← mul_assoc]
  rw [integral_sub i₁ i₀, e₁, e₀, ← integral_sub i₁' i₀']
  apply integral_congr_ae
  filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ' hs).prod_left_ae] with ω hω
  have h₀ (X : Fin (n + 1) → Path) :
      ‖G₀ X‖ ≤ B * Real.exp (n ^ 2 * K * (t - s)) := bExp (Fin.init X)
  have h₁ (X : Fin (n + 1) → Path) :
      ‖G₁ X‖ ≤ max (B * Real.exp ((n + 1) ^ 2 * K * (t - s)))
        (B * Real.exp (n ^ 2 * K * (t - s))) := (hb₁ X).trans (le_max_left _ _)
  rw [← mul_sub]
  congr 1
  rw [← test_sub hω hm₁ hm₀ h₁ (fun X => (h₀ X).trans (le_max_right _ _))]

/-- Exact averaging of the product of two mass increments against a past variable. -/
public theorem weighted_second_mass_increment (hξ : IsWhiteNoise l ξ P)
    (hd : 0 < d) (hv : 0 ≤ v) (hdl : ENNReal.ofReal d ≤ l)
    (hc : Continuous (torusPotential η d v l)) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, 0 ≤ torusPotential η d v l x ∧ torusPotential η d v l x ≤ K)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (μ ν : Measure Path) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Ω → ℝ} (hZ : HasPastVersion P ξ s Z) (hZ₄ : MemLp Z 4 P)
    (hμ : HasPastVersion P ξ s (massAt η d v ξ s μ))
    (hν : HasPastVersion P ξ s (massAt η d v ξ s ν))
    (hM : ∀ u ∈ Icc s t, MemLp (massAt η d v ξ u μ) 4 P)
    (hN : ∀ u ∈ Icc s t, MemLp (massAt η d v ξ u ν) 4 P)
    (hw : ∀ u ω, Measurable (fun X => weight η d v ξ (Icc 0 u) X ω))
    (hiμ : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P,
      Integrable (fun X => weight η d v ξ (Icc 0 u) X ω) μ)
    (hiν : ∀ u ∈ Icc s t, ∀ᵐ ω ∂P,
      Integrable (fun X => weight η d v ξ (Icc 0 u) X ω) ν) :
    let c := torusPotential η d v l
    ∫ ω, Z ω * ((massAt η d v ξ t μ ω - massAt η d v ξ s μ ω) *
      (massAt η d v ξ t ν ω - massAt η d v ξ s ν ω)) ∂P =
      ∫ ω, Z ω * testAt η d v ξ s (pairLaw μ ν)
        (fun X => Real.exp (slabCovariance c s t X) - 1) ω ∂P := by
  intro c
  let M := fun u => massAt η d v ξ u μ
  let N := fun u => massAt η d v ξ u ν
  let Λ := pairLaw μ ν
  let H (X : Fin 2 → Path) := Real.exp (slabCovariance c s t X)
  have hmH : Measurable H := (measurable_slabCovariance hc.measurable s t).exp
  have hbH (X : Fin 2 → Path) : ‖H X‖ ≤ Real.exp ((2 : ℝ) ^ 2 * K * (t - s)) := by
    rw [show H X = _ from rfl, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by exact_mod_cast (slabCovariance_bounds hK hb hst X).2)
  have he (u : ℝ) (hu : u ∈ Icc s t) :
      testAt η d v ξ u Λ (fun _ => 1) =ᵐ[P] fun ω => M u ω * N u ω := by
    filter_upwards [hiμ u hu, hiν u hu] with ω hm hn
    have e := test_pairLaw μ ν (G := fun _ => 1) measurable_const (C := 1)
      (fun _ => norm_one.le) hm hn
    exact e.trans (by simp only [one_mul, integral_const_mul, integral_mul_const, M, N, massAt])
  have e₁ : (∫ ω, Z ω * (M t ω * N t ω) ∂P) =
      ∫ ω, Z ω * testAt η d v ξ s Λ H ω ∂P := calc
    _ = ∫ ω, Z ω * testAt η d v ξ t Λ (fun _ => 1) ω ∂P :=
      integral_congr_ae (EventuallyEq.rfl.mul (he t ⟨hst, le_rfl⟩).symm)
    _ = _ := by
      simpa only [one_mul] using weighted_slab_ae hξ hd hv hdl hc hK hb hs hst Λ
        (G := fun _ => 1) measurable_const zero_le_one (fun _ => norm_one.le) hZ
        (memLp_two_of_four hZ₄)
  have e₂ := weighted_mass_ae hξ hd hv hdl hc hK (fun x => (hb x).2) hs hst μ hw
    (hZ.mul hν) (memLp_two_mul_four hZ₄ (hN s ⟨le_rfl, hst⟩))
  have e₃ := weighted_mass_ae hξ hd hv hdl hc hK (fun x => (hb x).2) hs hst ν hw
    (hZ.mul hμ) (memLp_two_mul_four hZ₄ (hM s ⟨le_rfl, hst⟩))
  have hI (u w : ℝ) (hu : u ∈ Icc s t) (hw' : w ∈ Icc s t) :
      Integrable (fun ω => Z ω * (M u ω * N w ω)) P := by
    exact integrable_mul_two (memLp_two_of_four hZ₄) (memLp_two_mul_four (hM u hu) (hN w hw'))
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have htI : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have e₂' : (∫ ω, Z ω * (M t ω * N s ω) ∂P) = ∫ ω, Z ω * (M s ω * N s ω) ∂P := by
    simp only [← mul_assoc, mul_right_comm (Z _)] at *
    exact e₂
  have e₃' : (∫ ω, Z ω * (M s ω * N t ω) ∂P) = ∫ ω, Z ω * (M s ω * N s ω) ∂P := by
    simpa only [mul_assoc] using e₃
  have h₀ : Integrable (fun ω => Z ω * testAt η d v ξ s Λ (fun _ => 1) ω) P :=
    (hI s s hsI hsI).congr (EventuallyEq.rfl.mul (he s hsI).symm)
  have h₁ : Integrable (fun ω => Z ω * testAt η d v ξ s Λ H ω) P := by
    apply integrable_mul_two (memLp_two_of_four hZ₄)
    simpa using test_memLp hξ hd hv hdl Λ hs (show (1 : ℝ) ≤ 2 by norm_num) hmH
      (Real.exp_nonneg _) hbH
  change (∫ ω, Z ω * ((M t ω - M s ω) * (N t ω - N s ω)) ∂P) = _
  have ep (ω : Ω) : Z ω * ((M t ω - M s ω) * (N t ω - N s ω)) =
      (Z ω * (M t ω * N t ω) - Z ω * (M t ω * N s ω)) -
        (Z ω * (M s ω * N t ω) - Z ω * (M s ω * N s ω)) := by ring
  let F (u w : ℝ) (ω : Ω) := Z ω * (M u ω * N w ω)
  have he' : (∫ ω, F s s ω ∂P) = ∫ ω, Z ω * testAt η d v ξ s Λ (fun _ => 1) ω ∂P :=
    integral_congr_ae (EventuallyEq.rfl.mul (he s hsI).symm)
  calc
    _ = ∫ ω, ((F t t - F t s) - (F s t - F s s)) ω ∂P :=
      integral_congr_ae (ae_of_all _ ep)
    _ = (∫ ω, F t t ω ∂P) - (∫ ω, F s s ω ∂P) := by
      rw [integral_sub' ((hI t t htI htI).sub (hI t s htI hsI))
        ((hI s t hsI htI).sub (hI s s hsI hsI)),
        integral_sub' (hI t t htI htI) (hI t s htI hsI),
        integral_sub' (hI s t hsI htI) (hI s s hsI hsI)]
      dsimp only [F]
      rw [e₂', e₃', sub_self, sub_zero]
    _ = (∫ ω, Z ω * testAt η d v ξ s Λ H ω ∂P) -
        ∫ ω, Z ω * testAt η d v ξ s Λ (fun _ => 1) ω ∂P := by rw [he', show (∫ ω, F t t ω ∂P) = _ from e₁]
    _ = _ := ?_
  rw [← integral_sub h₁ h₀]
  apply integral_congr_ae
  filter_upwards [(integrable_tupleWeight_prod hξ hd hv hdl Λ hs).prod_left_ae] with ω hω
  rw [← mul_sub]
  congr 1
  let B := max 1 (Real.exp ((2 : ℝ) ^ 2 * K * (t - s)))
  exact (test_sub hω hmH measurable_const (fun X => (hbH X).trans (le_max_right _ _))
    (fun _ => norm_one.le.trans (le_max_left _ _)) (B := B)).symm

end KPZ.Foundations.InterpolationMain
