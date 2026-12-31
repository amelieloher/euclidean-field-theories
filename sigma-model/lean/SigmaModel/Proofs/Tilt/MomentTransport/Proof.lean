module

public import SigmaModel.Proofs.Tilt.MomentTransport.Exponential
public import SigmaModel.Proofs.Tilt.MomentTransport.FiniteTests
public import SigmaModel.Proofs.Tilt.MomentTransport.Profiles
public import SigmaModel.Proofs.Tilt.MomentTransport.UniformTests
public import SigmaModel.Proofs.Cal.ScalarRelative.Ratio
public import SigmaModel.Proofs.Cal.TiltProjection.Proof
public import SigmaModel.Proofs.Spin.Accumulation.Weights
public import SigmaModel.Statements.Tilt.LargeRules

/-!
# TiltMomentTransport, P2:L5294–5298,L5424

The terminal restart supplies uniform higher moments for both profile laws. The axial
estimate gives exponential moments for the reference coordinates. Uniform polynomial
comparison then supplies all the finite mean tests required for approximate transport.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace SigmaModel.TiltMomentTransport

open Compact Stiff Cal Tilt

private noncomputable def profileBudget (d : ℕ) (B : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 2 else 2 * (((d : ℝ)+1)^k * (d * (B k)^k))

private theorem corner_mem {R : ℕ} (o : Site R R) {h : ℕ} (hh : 0 < h) :
    o ∈ square o h := by
  refine Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hh, Finset.mem_range.mpr hh⟩, ?_⟩
  simp

private theorem transport_for_run {s : Schedule} {hs : s.Valid} {D : Chain s hs}
    {r : Rules} {E : Reference D true} (hE : E.Valid r)
    (T : Measure (Run s true)) [IsProbabilityMeasure T] (hT : T ≪ E.P)
    {j : ℕ} (hj : j ≤ s.J) (A : Finset (Site 0 0)) (hA : A.Nonempty)
    (U : Finset (s.LevelSite true (Fin.last s.J))) (hU : U.Nonempty)
    {p : ℝ} {ε : ℝ≥0∞} {K : ℕ} {δ : ℝ} (B : ℕ → ℝ) (hB : ∀ k, 0 ≤ B k)
    (hbound : ∀ k : ℕ, k ≠ 0 → ∀ V ∈ levelSupport D r.t true (Fin.last s.J),
      fieldLpLe (E.givenV (Fin.last s.J) V) (k : ℝ≥0)
        (fun z x => z.X hs (levelAt s j hj) x) (B k))
    (ht : MeanTestsSuffice (A × Fin r.n) (profileBudget (Fintype.card (A × Fin r.n)) B)
      1 (2 * Real.exp ((B 2)^2 / 2)) p ε K δ)
    (hg : ∀ b : A × Fin r.n → Fin (K+1), meanGap E.P (E.T0 T) U
      (fun x z => MvPolynomial.eval (runProfile hs j hj A x z) (testPolynomial b s.n)) ≤ δ) :
    ∃ π : U → Measure (EuclideanSpace ℝ (A × Fin s.n) × EuclideanSpace ℝ (A × Fin s.n)),
      (∀ x, Bg.IsCoupling ((E.T0 T).map (runProfile hs j hj A x.val))
        (E.P.map (runProfile hs j hj A x.val)) (π x)) ∧
      (∑ x, ∫⁻ z, edist z.1 z.2 ^ p ∂π x) / (U.card : ℝ≥0∞) ≤ ε := by
  classical
  let μ (x : U) := (E.T0 T).map (runProfile hs j hj A x.val)
  let ν (x : U) := E.P.map (runProfile hs j hj A x.val)
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have hT0 := (CalTiltProjection.proof r s hs D E hE T inferInstance hT (Fin.last s.J)).1
  have : ∀ x, IsProbabilityMeasure (μ x) := fun x =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_runProfile hs j hj A x.val).aemeasurable).mpr hT0
  have : ∀ x, IsProbabilityMeasure (ν x) := fun x =>
    (Measure.isProbabilityMeasure_map_iff
      (measurable_runProfile hs j hj A x.val).aemeasurable).mpr hP
  have : Nonempty U := hU.to_subtype
  have ht' : MeanTestsSuffice (A × Fin s.n) (profileBudget (Fintype.card (A × Fin s.n)) B)
      1 (2 * Real.exp ((B 2)^2 / 2)) p ε K δ := by
    rw [hE.1.1]
    exact ht
  have hsite (Q : Measure (Run s true)) [IsProbabilityMeasure Q] (hQ : Q ≪ E.P)
      (k : ℕ) (hk : k ≠ 0) (y : s.LevelSite true (levelAt s j hj)) :=
    restart_site_moment hE Q hQ (levelAt s j hj) y hk (hB k) (hbound k hk)
  have href (k : ℕ) (hk : k ≠ 0) (y : s.LevelSite true (levelAt s j hj)) :
      Integrable (fun z => ‖z.X hs (levelAt s j hj) y‖^k) E.P ∧
        (∫ z, ‖z.X hs (levelAt s j hj) y‖^k ∂E.P) ≤ (B k)^k := by
    rw [← reference_eq_terminal_restart hE]
    exact hsite E.P Measure.AbsolutelyContinuous.rfl k hk y
  have plan := ht'.on_fintype μ ν (fun k x => ?_) (fun l x => ?_) (fun a ha =>
    monomial_gaps hE.1.1 E.P (E.T0 T) U (runProfile hs j hj A)
      (measurable_runProfile hs j hj A) hg a ha)
  · simpa only [μ, ν, Fintype.card_coe] using plan
  · by_cases hk : k = 0
    · subst k
      norm_num [profileBudget]
    · obtain ⟨hμ, hμB⟩ := profile_moment hj A hA x.val k (hsite T hT k hk)
      obtain ⟨hν, hνB⟩ := profile_moment hj A hA x.val k (href k hk)
      refine ⟨hμ, hν, ?_⟩
      simpa only [profileBudget, ite_eq_right hk, two_mul] using add_le_add hμB hνB
  · simpa only [ν, one_mul] using reference_coordinate_exp hE j hj A x.val l
      ((href 2 (by decide) _).2)

end SigmaModel.TiltMomentTransport

namespace SigmaModel

open Compact Stiff Cal TiltMomentTransport

/-- Mean transport for the microscopic profiles, from the two open comparison inputs. -/
theorem TiltMomentTransport.proof_of (hm : TiltMoments.Stmt) (hc : CalScalarMoments.Stmt) :
    TiltMomentTransport.Stmt := by
  classical
  unfold TiltMomentTransport.Stmt Tilt.ForLargeRules TiltMoments.Stmt at *
  unfold CalScalarMoments.Stmt at hc
  refine Tilt.calRules_mono ?_ (Tilt.calRules_and hm hc)
  rintro r hr ⟨hm, Hc, hHc, hc⟩ hf
  obtain ⟨Hm, hHm, hm⟩ := hm hf
  refine ⟨max Hm Hc, hHm.trans (le_max_left _ _), fun H hH j A hA p hp ε hε => ?_⟩
  choose C hC hcal using hc
  let W (k : ℕ) : ℝ≥0 := max (k : ℝ≥0) 1
  have hW (k : ℕ) : 1 ≤ W k := le_max_right _ _
  let B (k : ℕ) := C (W k) (hW k) * (max r.CL 1 * (H+j)) ^ spinNu r.n 1
  have hH₁ : 1 ≤ H := (hHm.trans (le_max_left _ _)).trans hH
  have hHc' : Hc ≤ H := (le_max_right _ _).trans hH
  have hB (k : ℕ) : 0 ≤ B k := mul_nonneg (hC _ (hW k)).le
    (Real.rpow_nonneg (by positivity) _)
  obtain ⟨K, δ, hδ, ht⟩ := finite_mean_tests (A × Fin r.n)
    (profileBudget (Fintype.card (A × Fin r.n)) B) 1 (2 * Real.exp ((B 2)^2 / 2))
    one_pos p hp (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hall := uniformTilts_finset (r := r) (H := H) (j := j)
    (Finset.univ : Finset (A × Fin r.n → Fin (K+1))) (fun b _ =>
      hm H ((le_max_left _ _).trans hH) j A hA (testPolynomial b) δ hδ)
  obtain ⟨h₀, β₀, η, hh₀, hβ₀, hη, hall⟩ := hall
  refine ⟨h₀, β₀, η, hh₀, hβ₀, hη, fun s hs D hHs hβ hj E hE hS o h hh hz T _ hk => ?_⟩
  have hTac : T ≪ E.P := by
    by_contra h
    rw [klDiv_of_not_ac h] at hk
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hk)
  have hU : (square o h).Nonempty := ⟨o, corner_mem o (hh₀.trans_le hh)⟩
  refine transport_for_run hE T hTac hj A hA (square o h) hU B hB ?_ ht
    (fun b => hall s hs D hHs hβ hj E hE hS o h hh hz T hk b (Finset.mem_univ _))
  intro k hk V hV
  let i := levelAt s j hj
  have hi : i.val ≤ s.J := Nat.lt_succ_iff.mp i.isLt
  have hwi : min i.val (Fin.last s.J).val = i.val := min_eq_left hi
  have hclock : D.ClockBounds r.CL r.C₁ r.cρ r.ρ := hE.1.2.2.2.2.2.2.2.2.2.1
  have hHs₀ : 0 ≤ s.H := zero_le_one.trans (hHs ▸ hH₁)
  have hu := (CalProductRatio.clock_compare D hclock (CalProductRatio.CL_pos hr) hHs₀).2 i.val hi
  have hj' : s.J - i.val = j := by dsimp [i, levelAt]; omega
  rw [hj', hHs] at hu
  have hpos := hclock.2.2.1 i.val hi
  have hν := (SpinAccumulation.nu_range hs.1).1
  have hpow : D.b i.val ^ spinNu s.n 1 ≤ (max r.CL 1 * (H+j)) ^ spinNu r.n 1 := by
    rw [← hE.1.1]
    exact Real.rpow_le_rpow (hHs₀.trans hpos) hu (by linarith)
  have hWk : W k = (k : ℝ≥0) := max_eq_left (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk)
  have hb := hcal (W k) (hW k) s hs D (hHs ▸ hHc') E hE (Fin.last s.J) V hV i
  rw [hwi] at hb
  intro y
  obtain ⟨hMem, hle⟩ := hb y
  refine ⟨by simpa only [hWk] using hMem, ?_⟩
  calc
    _ = euclidLp (E.givenV (Fin.last s.J) V) (W k) (fun z => z.X hs i y) :=
      congrArg (fun q => euclidLp (E.givenV (Fin.last s.J) V) q (fun z => z.X hs i y)) hWk.symm
    _ ≤ _ := hle.trans (mul_le_mul_of_nonneg_left hpow (hC _ _).le)

end SigmaModel
