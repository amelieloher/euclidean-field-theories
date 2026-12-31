module

public import Phi44Eps.Statements.S1112.AmplitudeStatements
public import Phi44Eps.Statements.S1112.CutoffFacts
public import Phi44Eps.Proofs.S1112.CovarianceFlow.Data

/-!
# The facts of Sections 12.1 and 12.4 at one small `ε`

`Small C ε` collects, for one `ε` and with one constant `C`, what the proof of Lemma 12.5 (paper `paper/phi44eps.tex`, lines 4520–4585) uses of the earlier statements. `exists_small`: with a suitable absolute
constant it holds for all small `ε > 0`.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology

namespace Phi44Eps.Proofs.SmallEps

open CovFlow

/-- The coefficient of the equation of `𝒟̂_r(q)` (e.ampl.D). -/
@[expose] noncomputable def defectRate (ε : ℝ) (q : Space) (t : ℝ) : ℝ := cutDensityFourier ε t q * (signedFourier (shiftedCov ε t) q + freeCutFourier ε t q)

/-- The facts of Section 12 at one `ε`, with one constant. -/
structure Small (C ε : ℝ) : Prop where
  one_le : 1 ≤ C
  pos : 0 < ε
  le : ε ≤ 1 / 5
  small : C * ε ≤ 1 / 100
  flow : FlowData ε 2
  mass_le : fixedMass ε ≤ 1 + C * ε
  coupling : |fixedCoupling ε - 2 * Real.pi ^ 2 / 9 * ε| ≤ C * ε ^ 2
  finShape : ∀ n : ℕ, 1 ≤ n → IsFiniteMeasure (fixedShape ε n)
  probP : IsProbabilityMeasure (fixedProfile ε)
  shift : ∀ r, 0 < r → |massShift ε r| ≤ C * ε * cutMass ε r
  defect : ∀ r, 0 < r → ∀ q, |signedFourier (covDefect ε r) q| ≤ C * ε ^ 2 * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2
  momentP : ∫⁻ x, ENNReal.ofReal (1 + ‖x‖ ^ 2) ∂fixedCutCov ε 1 ≤ ENNReal.ofReal C
  momentV : ∀ n : ℕ, n = 2 ∨ n = 3 → ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂fixedCutShape ε n 1 ≤ ENNReal.ofReal (C * ε ^ (n - 1))
  quartic : ∀ f : (Fin 4 → Space) → ℝ, IsLipschitzTest f → |∫ z, f z ∂fixedShape ε 2 - 6 * fixedCoupling ε * ∫ z, f z ∂starConfig fun _ => fixedProfile ε| ≤ C * ε ^ 2
  sextic : ∀ f : (Fin 6 → Space) → ℝ, IsLipschitzTest f → (∀ z, |f z| ≤ 1) →
    |∫ z, f z ∂fixedShape ε 3 - 36 * fixedScaledChi ε * fixedCoupling ε ^ 2 * ∑ B ∈ tripleSplits, ∫ z, f z ∂pairConfig (fixedProfile ε) B| ≤ C * ε ^ 3
  flowV : ∀ r, 0 < r → ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => configFourier (fixedCutShape ε 2 r) q)
    (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * configFourier (fixedCutShape ε 2 r) q -
      1 / 2 * configFourier (configTrace (cutDensity ε r) (m := 4) (fixedCutShape ε 3 r)) q)) r
  vertexMass : ∀ r, 0 < r → vertexDefect ε r univ = 0
  forcingMass : ∀ r, 0 < r → vertexForcing ε r univ = 0
  flowR : ∀ r, 0 < r → ∀ q : Fin 4 → Space, ∑ i, q i = 0 → HasDerivAt (fun r => signedConfigFourier (vertexDefect ε r) q)
    (r⁻¹ * ((∑ i, cutDensityFourier ε r (q i) * measureFourier (fixedCutCov ε r) (q i)) * signedConfigFourier (vertexDefect ε r) q + signedConfigFourier (vertexForcing ε r) q)) r
  forcingMoment : ∫⁻ z, ENNReal.ofReal (1 + configDiam z ^ 2) ∂(vertexForcing ε 1).variation ≤ ENNReal.ofReal (C * ε ^ 2)
  defectTotal : (vertexDefect ε 1).variation univ ≤ ENNReal.ofReal (C * ε ^ 2)
  forcing : ∀ r, 0 < r → ∀ q, |signedFourier (covForcing ε r) q| ≤ C * ε ^ 2 * r ^ (alphaExp ε + 2) * ‖q‖ ^ 2
  expBound : ∀ r, 0 < r → ∀ q, ∀ s ∈ Ioc 0 r, Real.exp (∫ t in s..r, defectRate ε q t / t) ≤ (r / s) ^ (2 * alphaExp ε + C * ε)
  formula : ∀ r, 0 < r → ∀ q, IntegrableOn (fun s => Real.exp (∫ t in s..r, defectRate ε q t / t) * signedFourier (covForcing ε s) q / s) (Ioc 0 r) ∧
    signedFourier (covDefect ε r) q = -(1 / 2) * ∫ s in Ioc 0 r, Real.exp (∫ t in s..r, defectRate ε q t / t) * signedFourier (covForcing ε s) q / s

private theorem exists_flowData (h1 : Phi44Eps.ShiftedCovariance.partMass.Stmt) (h4 : Phi44Eps.CutoffFixedPointData.partMass.Stmt) (h7 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt)
    (h8 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt) : ∃ (K : ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → K * ε ≤ 1 → FlowData ε 2 := by
  obtain ⟨C, ε₁, hε₁, H1⟩ := h1
  obtain ⟨C', ε₂, hε₂, H4⟩ := h4
  obtain ⟨ε₃, hε₃, H7⟩ := h7
  obtain ⟨ε₄, hε₄, H8⟩ := h8
  refine ⟨C, min (min ε₁ ε₂) (min (min ε₃ ε₄) 1), by positivity, fun ε h0 hlt hC => ?_⟩
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, e5⟩ : (ε < ε₁ ∧ ε < ε₂) ∧ (ε < ε₃ ∧ ε < ε₄) ∧ ε < 1 := by simpa only [lt_min_iff] using hlt
  obtain ⟨y1, -, -, -, -, Hm⟩ := H4 ε h0 e2
  have hd (r : ℝ) (hr : 0 < r) : 0 < cutMass ε r := div_pos (Real.rpow_pos_of_pos hr _) (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith))
  refine
    { pos := h0
      lt_one := e5
      one_le := y1
      finP := fun r hr => ⟨by rw [(Hm r hr).1]; exact ENNReal.ofReal_lt_top⟩
      evenP := fun r hr => (H7 ε h0 e3 r hr).1
      massP := fun r hr => ?_
      finV := fun r hr => ⟨by rw [(Hm r hr).2]; exact ENNReal.ofReal_lt_top⟩
      evenV := fun r hr => ((H7 ε h0 e3 r hr).2 2 (by norm_num)).1
      massV := fun r hr => ?_
      finS := fun r hr => (H1 ε h0 e1 r hr).2.2.1
      tvS := fun r hr => ?_
      massS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.1
      fourierS := fun r hr => (H1 ε h0 e1 r hr).2.2.2.2.2.1
      flow := fun r hr => (H8 ε h0 e4 r hr).1 }
  · rw [measureReal_def, (Hm r hr).1, ENNReal.toReal_ofReal (div_nonneg (zero_le_one.trans y1) (hd r hr).le)]
  · rw [measureReal_def, (Hm r hr).2, ENNReal.toReal_ofReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  · have := hd r hr
    refine tv_le_of_le (by positivity) ((H1 ε h0 e1 r hr).2.2.2.1.trans (ENNReal.ofReal_le_ofReal ?_))
    exact div_le_div_of_nonneg_right (by linarith) this.le

/-- **The setting of Lemma 12.5**: all facts hold with one constant for all small `ε`. -/
theorem exists_small (h1 : Phi44Eps.SecondOrderBounds.partFourier.Stmt) (h3 : Phi44Eps.VertexForcingBound.Stmt) (h4 : Phi44Eps.CovarianceForcingBound.Stmt)
    (h5 : Phi44Eps.CovarianceDefectFormula.Stmt) (h6 : Phi44Eps.FixedShapeLeading.Stmt) (h8 : Phi44Eps.CutoffFixedPointData.partMass.Stmt)
    (h9 : Phi44Eps.CutoffFixedPointData.partMoments.Stmt) (h10 : Phi44Eps.CutoffFixedPointData.partSymmetry.Stmt) (h11 : Phi44Eps.CutoffFixedPointData.partFlow.Stmt)
    (h13 : Phi44Eps.ShiftedCovariance.partMass.Stmt) : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Small C ε := by
  obtain ⟨K, e₀, he₀, HF⟩ := exists_flowData h13 h8 h10 h11
  obtain ⟨C₁, e₁, he₁, H1⟩ := h1
  obtain ⟨C₃, e₃, he₃, H3⟩ := h3
  obtain ⟨C₄, e₄, he₄, H4⟩ := h4
  obtain ⟨C₅, e₅, he₅, H5⟩ := h5
  obtain ⟨C₆, e₆, he₆, H6⟩ := h6
  obtain ⟨C₈, e₈, he₈, H8⟩ := h8
  obtain ⟨C₉, e₉, he₉, H9⟩ := h9
  obtain ⟨e₁₁, he₁₁, H11⟩ := h11
  obtain ⟨C₁₃, e₁₃, he₁₃, H13⟩ := h13
  obtain ⟨C, c0, cK, c1, c3, c4, c5, c6, c8, c9, c13⟩ : ∃ C : ℝ, 1 ≤ C ∧ K ≤ C ∧ C₁ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C ∧ C₅ ≤ C ∧ C₆ ≤ C ∧ C₈ ≤ C ∧ C₉ ≤ C ∧ C₁₃ ≤ C := by
    have n (x : ℝ) := abs_nonneg x
    have l (x : ℝ) := le_abs_self x
    refine ⟨1 + |K| + |C₁| + |C₃| + |C₄| + |C₅| + |C₆| + |C₈| + |C₉| + |C₁₃|, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [n K, n C₁, n C₃, n C₄, n C₅, n C₆, n C₈, n C₉, n C₁₃, l K, l C₁, l C₃, l C₄, l C₅, l C₆, l C₈, l C₉, l C₁₃]
  have hC0 : 0 < C := zero_lt_one.trans_le c0
  refine ⟨C, ?_⟩
  have ev {a : ℝ} (ha : 0 < a) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < a := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  filter_upwards [self_mem_nhdsWithin, ev he₀, ev he₁, ev he₃, ev he₄, ev he₅, ev he₆, ev he₈, ev he₉, ev he₁₁, ev he₁₃, ev (show (0 : ℝ) < 1 / 5 by norm_num),
    ev (show (0 : ℝ) < 1 / (100 * C) by positivity)] with ε h0 l0 l1 l3 l4 l5 l6 l8 l9 l11 l13 l20 l21
  have h0 : 0 < ε := h0
  have hsm : C * ε ≤ 1 / 100 := by
    rw [lt_div_iff₀ (by positivity)] at l21
    linarith
  have F := HF ε h0 l0 (by nlinarith)
  obtain ⟨-, y2, y3, y4, y5, -⟩ := H8 ε h0 l8
  obtain ⟨v1, v2⟩ := H3 ε h0 l3
  obtain ⟨w1, w2⟩ := H4 ε h0 l4
  exact
    { one_le := c0
      pos := h0
      le := l20.le
      small := hsm
      flow := F
      mass_le := y2.trans (by gcongr)
      coupling := y3.trans (by gcongr)
      finShape := y5
      probP := y4
      shift := fun r hr => by
        obtain ⟨a1, a2, -⟩ := H13 ε h0 l13 r hr
        have hd := F.cutMass_pos hr
        rw [abs_of_nonpos a2]
        exact (neg_le.1 a1).trans (by gcongr)
      defect := fun r hr q => (H1 ε h0 l1 r hr q).trans (by gcongr)
      momentP := (H9 ε h0 l9).1.trans (ENNReal.ofReal_le_ofReal c9)
      momentV := fun n hn => ((H9 ε h0 l9).2 n hn).trans (ENNReal.ofReal_le_ofReal (by gcongr))
      quartic := fun f hf => ((H6 ε h0 l6).1 f hf).2.2.trans (by gcongr)
      sextic := fun f hf hf1 => ((H6 ε h0 l6).2 f hf hf1).trans (by gcongr)
      flowV := fun r hr => (H11 ε h0 l11 r hr).2.1
      vertexMass := fun r hr => (H13 ε h0 l13 r hr).2.2.2.2.2.2.2
      forcingMass := fun r hr => (v1 r hr).1
      flowR := fun r hr => (v1 r hr).2
      forcingMoment := (lintegral_mono fun z => le_self_add).trans (v2.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
      defectTotal := by
        rw [← lintegral_one]
        refine (lintegral_mono fun z => ?_).trans (w1.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
        refine le_trans ?_ le_self_add
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
      forcing := fun r hr q => ((w2 r hr).2.2.2 q).trans (by gcongr)
      expBound := fun r hr q s hs => by
        refine (((H5 ε h0 l5 r hr q).1 s hs).2).trans (Real.rpow_le_rpow_of_exponent_le ((one_le_div hs.1).2 hs.2) ?_)
        gcongr
      formula := fun r hr q => (H5 ε h0 l5 r hr q).2 }

end Phi44Eps.Proofs.SmallEps
