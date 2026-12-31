module

public import SigmaModel.Statements.Range.Local
public import SigmaModel.Proofs.Range.Local.Filter
public import SigmaModel.Proofs.Range.Local.SpectralError
public import SigmaModel.Proofs.Range.Local.ExteriorAverage
public import SigmaModel.Proofs.Range.Local.Cylinder
public import SigmaModel.Proofs.Range.Local.Scales
public import SigmaModel.Proofs.Range.Graph.CutoffResolvent
public import SigmaModel.Proofs.Bg.Oper.Spectrum.Calculus
public import SigmaModel.Proofs.Point.WaveLayer.Closed.RangeWave
public import SigmaModel.Proofs.Point.WaveLocal.Closed.RangeWaveLocal

/-!
# Step 2: the conditional wave (P2:L6523–L6541)

`exists_local_form` gives the one-form `Y = D_I φ` with its divergence `h`, and the closed exterior
derivatives `da` of its components, with the three-term estimate.
-/

public section

open MeasureTheory Set
open scoped NNReal InnerProductSpace

namespace SigmaModel.RangeLocal

open Bg Spectrum HeatCalculus

local notation "pair" => WithLp.toLp 2

section Compare

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {G G' : Submodule ℂ (WithLp 2 (E × F))}
  {W W' : ℝ → WithLp 2 (E × F) →L[ℂ] WithLp 2 (E × F)} {ρ : Measure ℝ} [IsFiniteMeasure ρ]

theorem sineForm_sub_le (hW : FormCalc.IsWaveGroup G W) (hW' : FormCalc.IsWaveGroup G' W') (x : E) {δ : ℝ}
    (h : ∀ᵐ t ∂ρ, ‖W t (pair (x, (0 : F))) - W' t (pair (x, (0 : F)))‖ ≤ δ) :
    ‖sineForm W ρ x - sineForm W' ρ x‖ ≤ ρ.real univ * δ := by
  rw [sineForm, sineForm, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul,
    ← integral_sub (integrable_wave_snd hW _) (integrable_wave_snd hW' _), mul_comm]
  refine norm_integral_le_of_norm_le_const (h.mono fun t ht => ?_)
  exact (WithLp.norm_snd_le _ (W t (pair (x, (0 : F))) - W' t (pair (x, (0 : F))))).trans ht

theorem cosineMean_sub_le (hW : FormCalc.IsWaveGroup G W) (hW' : FormCalc.IsWaveGroup G' W') (x : E) {δ : ℝ}
    (h : ∀ᵐ t ∂ρ, ‖W t (pair (x, (0 : F))) - W' t (pair (x, (0 : F)))‖ ≤ δ) :
    ‖cosineMean W ρ x - cosineMean W' ρ x‖ ≤ ρ.real univ * δ := by
  rw [cosineMean, cosineMean, ← integral_sub (integrable_wave_fst hW _) (integrable_wave_fst hW' _), mul_comm]
  refine norm_integral_le_of_norm_le_const (h.mono fun t ht => ?_)
  exact (WithLp.norm_fst_le _ (W t (pair (x, (0 : F))) - W' t (pair (x, (0 : F))))).trans ht

/-- The two steps for closed operators in Hilbert spaces, given the comparison of their waves. -/
theorem exists_averages [CompleteSpace E] [CompleteSpace F] {P P' : (ℝ≥0 → ℂ) → E →L[ℂ] E}
    (hP : IsFormCalculus G P) (hP' : IsFormCalculus G' P')
    (hW : FormCalc.IsWaveGroup G W) (hW' : FormCalc.IsWaveGroup G' W')
    {β g v b c₀ C₀ : ℝ} (hβ : 0 < β) (hgβ : g ≤ β) (hv : 0 ≤ v) (hgv : 0 < g + v) (hb : 0 ≤ b)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {x : E} (hx : P (fun r => if (r : ℝ) < g then 1 else 0) x = 0)
    (hdiff : ∀ s ∈ Icc 0 (b / 4 / √β), ‖W s (pair (x, (0 : F))) - W' s (pair (x, (0 : F)))‖ ≤
      C₀ * Real.exp (-c₀ * b) * ‖x‖) :
    let u := P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) x
    ∃ ρs ρc : Measure ℝ, IsFiniteMeasure ρs ∧ IsFiniteMeasure ρc ∧
      (∀ᵐ t ∂ρs, t ∈ Icc 0 (b / 4 / √β)) ∧
      (∃ φ : E, pair (φ, sineForm W' ρs x) ∈ G') ∧
      GraphAdjoint G' (sineForm W' ρs x) (x - cosineMean W' ρc x) ∧
      ∃ X : F, pair (u, X) ∈ G ∧ GraphAdjoint G X (x - (v : ℂ) • u) ∧
      ∀ d : ℝ, d ≤ ρs.real univ * (√β * (C₀ * Real.exp (-c₀ * b) * ‖x‖)) →
        √(g + v) * ‖X - sineForm W' ρs x‖ + ‖(x - (v : ℂ) • u) - (x - cosineMean W' ρc x)‖ + d ≤
          (5 / 2 + (1 / c₀ + 2) * C₀) *
            Real.exp (-min (Real.log (5 / 4) / 8) (c₀ / 2) * b / relaxHeatLength β g v) * ‖x‖ := by
  intro u
  let ℓ := relaxHeatLength β g v
  have hℓ : 1 ≤ ℓ := one_le_length β g v
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  let L : ℝ := 2 * ℓ / √β
  have hL : 0 < L := by positivity
  let k := ⌊b / (8 * ℓ)⌋₊
  have hM : k * L ≤ b / 4 / √β := time_bound hβ hb hℓ
  obtain ⟨ρs, ρc, q, _, _, hρs, hρc, hms, hma, hmc, hqm, hshift, hmoment, hq⟩ :=
    exists_filter (Real.sqrt_nonneg v) hL k
  rw [Real.sq_sqrt hv] at hshift
  have hBs : Integrable (fun t => |t|) ρs :=
    Integrable.of_bound (by fun_prop) (k * L) (hρs.mono fun t ht => by
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg ht.1]; exact ht.2)
  have hZ := sineForm_mem hP hW hBs x
  obtain ⟨-, hZh⟩ := sineForm_adjoint hP hW hBs hmoment x
  obtain ⟨hYh, -⟩ := sineForm_adjoint hP' hW' hBs hmoment x
  obtain ⟨X, hX, hXadj⟩ := cutoff_resolvent_generator hP hgv hx
  have hq' (r : ℝ≥0) (hr : g ≤ (r : ℝ)) : |q r| ≤ (4 / 5) ^ k := by
    refine (hq r).2 ?_
    rcases width_alternative (v := v) hβ hgv with h | h
    · exact Or.inl (h.trans (mul_le_mul_of_nonneg_left hr (sq_nonneg _)))
    · exact Or.inr (by rw [Real.sq_sqrt hv]; exact h)
  obtain ⟨hstep1, hstep1'⟩ := spectral_error hP hv hgv (by positivity : (0 : ℝ) ≤ (4 / 5) ^ k) hx
    (sineSymbol_average hP.calculus ρs hBs).1 (moment_symbol hP.calculus hmoment) hshift hq' hX hZ
  rw [← hZh] at hstep1'
  have hsub {t : ℝ} (ht : t ∈ Icc 0 (k * L)) : t ∈ Icc 0 (b / 4 / √β) := ⟨ht.1, ht.2.trans hM⟩
  have hdY := sineForm_sub_le hW hW' x (hρs.mono fun t ht => hdiff t (hsub ht))
  have hdh := cosineMean_sub_le hW hW' x (hρc.mono fun t ht => hdiff t (hsub ht))
  rw [hmc, one_mul] at hdh
  refine ⟨ρs, ρc, inferInstance, inferInstance, hρs.mono fun t ht => hsub ht,
    ⟨_, sineForm_mem hP' hW' hBs x⟩, hYh, X, hX, hXadj, fun d hd => ?_⟩
  have e1 := norm_sub_le_norm_sub_add_norm_sub X (sineForm W ρs x) (sineForm W' ρs x)
  have e2 := norm_sub_le_norm_sub_add_norm_sub (x - (v : ℂ) • u) (x - cosineMean W ρc x)
    (x - cosineMean W' ρc x)
  rw [sub_sub_sub_cancel_left (cosineMean W ρc x) (cosineMean W' ρc x) x,
    norm_sub_rev (cosineMean W' ρc x)] at e2
  have h := collect_errors hβ hgβ hv hb hℓ hc₀ hC₀ measureReal_nonneg (norm_nonneg x)
    (hms.trans hM) hma (filter_decay hℓ) hstep1 hdY hstep1' hdh hd
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e1 (Real.sqrt_nonneg _)) e2) le_rfl).trans h

theorem exists_wave_group [CompleteSpace E] [CompleteSpace F] (hG : IsClosedGraph G) :
    ∃ W, FormCalc.IsWaveGroup G W := by
  obtain ⟨W, h0, hadd, hiso, hcont, hd⟩ := SpectrumWaveGroup.proof E F G hG
  exact ⟨W, h0, hadd, hiso, hcont, hd⟩

theorem exists_form_calculus [CompleteSpace E] [CompleteSpace F] (hG : IsClosedGraph G) :
    ∃ P, IsFormCalculus G P := SpectrumCalculus.proof E F G hG

end Compare

section Exterior

variable {n t w : ℕ} {β : ℝ} {μ : Measure (Config (Site t w) n)} [IsProbabilityMeasure μ]
  {I J : Finset (Site t w)} {WI : ℝ → RangeState μ →L[ℂ] RangeState μ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]

/-- The components of the sine average: they are functions of the spins in `J` and lie in the domain
of the closed exterior derivative. -/
theorem sineForm_components (hWI : FormCalc.IsWaveGroup (FormCalc.partialGraph μ (I : Set _)) WI)
    (F : FunL2 μ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hJ : ∀ᵐ s ∂ρ, ∃ a : I → Fin n → FunL2 μ, IsRangeComponents I (WI s (pair (F, 0))).snd a ∧
      ∀ x i, RangeSupported J (a x i))
    (hd : ∀ᵐ s ∂ρ, ∃ e : ℝ, RangeExteriorDerivative I (WI s (pair (F, 0))) e ∧ √e ≤ κ) :
    ∃ (a : I → Fin n → FunL2 μ) (da : I → Fin n → FormL2 μ), IsRangeComponents I (sineForm WI ρ F) a ∧
      (∀ x i, RangeSupported J (a x i)) ∧
      (∀ x i, pair (a x i, da x i) ∈ FormCalc.partialGraph μ (I : Set (Site t w))ᶜ) ∧
      √(∑ x, ∑ i, ‖da x i‖ ^ 2) ≤ ρ.real univ * κ := by
  let comp (j : I × Fin n) : FormL2 μ →L[ℂ] FunL2 μ := formComponent μ (j.1 : Site t w) j.2
  let f (s : ℝ) (j : I × Fin n) : FunL2 μ := comp j (-Complex.I • (WI s (pair (F, 0))).snd)
  have hi0 : Integrable (fun s => -Complex.I • (WI s (pair (F, (0 : FormL2 μ)))).snd) ρ :=
    (integrable_wave_snd hWI _).smul (-Complex.I)
  have hi (j) : Integrable (fun s => f s j) ρ := (comp j).integrable_comp hi0
  have hint (j) : ∫ s, f s j ∂ρ = comp j (sineForm WI ρ F) := by
    change ∫ s, comp j _ ∂ρ = _
    rw [(comp j).integral_comp_comm hi0, integral_smul]
    rfl
  have hcomp {V : FormL2 μ} {a : I → Fin n → FunL2 μ} (ha : IsRangeComponents I V a) (j : I × Fin n) :
      comp j (-Complex.I • V) = -Complex.I • a j.1 j.2 := by
    rw [map_smul]
    congr 1
    exact Lp.ext ((formComponent_ae _ _ V).trans (ha j.1 j.2).symm)
  have hder : ∀ᵐ s ∂ρ, ∃ d : I × Fin n → FormL2 μ,
      (∀ j, pair (f s j, d j) ∈ FormCalc.partialGraph μ (I : Set (Site t w))ᶜ) ∧
        ∑ j, ‖d j‖ ^ 2 ≤ κ ^ 2 := by
    filter_upwards [hd] with s hs
    obtain ⟨e, ⟨d, -, a, da, ha, hda, he⟩, hκe⟩ := hs
    refine ⟨fun j => -Complex.I • da j.1 j.2, fun j => ?_, ?_⟩
    · change pair (comp j _, _) ∈ _
      rw [hcomp ha j]
      exact Submodule.smul_mem _ (-Complex.I) (hda j.1 j.2)
    · have h1 : ∑ j : I × Fin n, ‖-Complex.I • da j.1 j.2‖ ^ 2 = ∑ x, ∑ i, ‖da x i‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp [norm_smul]
      have h0 : 0 ≤ ∑ x, ∑ i, ‖da x i‖ ^ 2 := by positivity
      have he0 : 0 ≤ e := by rw [he]; positivity
      rw [h1]
      calc ∑ x, ∑ i, ‖da x i‖ ^ 2 ≤ e := by rw [he]; linarith [sq_nonneg ‖d‖]
        _ = √e ^ 2 := (Real.sq_sqrt he0).symm
        _ ≤ κ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hκe 2
  obtain ⟨d, hdG, hdn⟩ := exists_average_derivative
    (Submodule.isClosed_topologicalClosure _) hκ hi hder
  refine ⟨fun x i => comp (x, i) (sineForm WI ρ F), fun x i => d (x, i),
    fun x i => formComponent_ae _ _ _, fun x i => ?_, fun x i => ?_, ?_⟩
  · change RangeSupported J (comp (x, i) (sineForm WI ρ F))
    rw [← hint (x, i)]
    refine rangeSupported_integral (hi _) (hJ.mono ?_)
    rintro s ⟨a, ha, hsup⟩
    change RangeSupported J (comp (x, i) _)
    rw [hcomp ha (x, i)]
    exact rangeSupported_smul _ (hsup x i)
  · change pair (comp (x, i) (sineForm WI ρ F), d (x, i)) ∈ _
    rw [← hint (x, i)]
    exact hdG (x, i)
  · rw [Fintype.sum_prod_type] at hdn
    exact Real.sqrt_le_iff.2 ⟨mul_nonneg measureReal_nonneg hκ, hdn⟩

end Exterior

/-- The one-form `Y`, its potential `φ` in `I`, its divergence `h` and the closed exterior derivatives
`da` of its components, with the estimate of p.range.local. -/
theorem exists_local_form :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n t w : ℕ), 3 ≤ n → (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β : ℝ), 0 < β → ∀ (μ : Measure (Config (Site t w) n)) [IsProbabilityMeasure μ],
    Bg.IsGibbsLaw β μ → ∀ P, IsFormCalculus (gradGraph μ) P →
    ∀ (A I N : Finset (Site t w)) (b : ℝ), 1 ≤ b → RangeCollar A I b →
    (N : Set (Site t w)) = Bg.exteriorNeighbours I →
    ∀ (g v : ℝ), 0 ≤ g → g ≤ β → 0 ≤ v → 0 < g + v →
    ∀ (F : FunL2 μ), RangeSupported A F → RelaxSpectralSupport P g F →
    let u := P (fun r => if g ≤ (r : ℝ) then ((r : ℝ) + v)⁻¹ else 0) F
    ∃ X : FormL2 μ, pair (u, X) ∈ gradGraph μ ∧
      Bg.GraphAdjoint (gradGraph μ) X (F - (v : ℂ) • u) ∧
      ∃ (φ h : FunL2 μ) (Y : FormL2 μ) (a : I → Fin n → FunL2 μ) (da : I → Fin n → FormL2 μ),
        pair (φ, Y) ∈ FormCalc.partialGraph μ (I : Set _) ∧
        Bg.GraphAdjoint (FormCalc.partialGraph μ (I : Set _)) Y h ∧
        RangeSupported (I ∪ N) h ∧ IsRangeComponents I Y a ∧ (∀ x i, RangeSupported (I ∪ N) (a x i)) ∧
        (∀ x i, pair (a x i, da x i) ∈ FormCalc.partialGraph μ (I : Set (Site t w))ᶜ) ∧
        √(g + v) * ‖X - Y‖ + ‖(F - (v : ℂ) • u) - h‖ + √(∑ x, ∑ i, ‖da x i‖ ^ 2) ≤
          C * Real.exp (-c * b / relaxHeatLength β g v) * ‖F‖ := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hwave⟩ := RangeWave.proof
  have hc₁ : 0 < Real.log (5 / 4) / 8 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨5 / 2 + (1 / c₀ + 2) * C₀, min (Real.log (5 / 4) / 8) (c₀ / 2), by positivity,
    lt_min hc₁ (by positivity), ?_⟩
  intro n t w hn ht hw β hβ μ _ hμ P hP A I N b hb hA hN g v hg hgβ hv hgv F hF hsp u
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  obtain ⟨W, hW⟩ := exists_wave_group hP.graph
  have hGI := ((FormCalc.PartialGraphClosed.proof n t w (by omega) β μ hμ).2 (I : Set (Site t w))).1
  obtain ⟨PI, hPI⟩ := exists_form_calculus hGI
  obtain ⟨WI, hWI⟩ := exists_wave_group hGI
  have hwv (s : ℝ) (hs' : s ∈ Icc 0 (b / 4 / √β)) :
      ∃ e : ℝ, RangeExteriorDerivative I (WI s (pair (F, 0))) e ∧
      ‖W s (pair (F, 0)) - WI s (pair (F, 0))‖ + √e / √β ≤ C₀ * Real.exp (-c₀ * b) * ‖F‖ := by
    have hu : |s * √β| ≤ b / 4 := by
      rw [abs_of_nonneg (mul_nonneg hs'.1 hs.le), ← le_div_iff₀ hs]
      exact hs'.2
    have h := hwave n t w hn ht hw β hβ μ hμ A I b hb hA W WI hW hWI F hF (s * √β) hu
    rwa [mul_div_cancel_right₀ s hs.ne'] at h
  have hdiff (s : ℝ) (hs' : s ∈ Icc 0 (b / 4 / √β)) :
      ‖W s (pair (F, (0 : FormL2 μ))) - WI s (pair (F, 0))‖ ≤ C₀ * Real.exp (-c₀ * b) * ‖F‖ := by
    obtain ⟨e, -, he⟩ := hwv s hs'
    linarith [show 0 ≤ √e / √β by positivity]
  have hFI : RangeSupported I F := rangeSupported_mono hA.1 hF
  have hloc (s : ℝ) := RangeWaveLocal.proof n t w hn ht hw β hβ μ hμ I N hN WI hWI F hFI (s * √β)
  simp_rw [mul_div_cancel_right₀ _ hs.ne'] at hloc
  obtain ⟨ρs, ρc, _, _, hρs, ⟨φ, hφ⟩, hYh, X, hX, hXadj, herr⟩ := exists_averages hP hPI hW hWI hβ hgβ hv hgv
    (by linarith : 0 ≤ b) hc₀ hC₀ hsp hdiff
  obtain ⟨a, da, ha, hsup, hda, hdan⟩ := sineForm_components (J := I ∪ N) hWI F
    (κ := √β * (C₀ * Real.exp (-c₀ * b) * ‖F‖)) (by positivity) (ρ := ρs) (.of_forall fun s => (hloc s).2)
    (hρs.mono fun s hs' => by
      obtain ⟨e, he, hb'⟩ := hwv s hs'
      refine ⟨e, he, ?_⟩
      rw [mul_comm, ← div_le_iff₀ hs]
      linarith [norm_nonneg (W s (pair (F, (0 : FormL2 μ))) - WI s (pair (F, 0)))])
  refine ⟨X, hX, hXadj, φ, F - cosineMean WI ρc F, sineForm WI ρs F, a, da, hφ, hYh, ?_, ha, hsup, hda,
    herr _ hdan⟩
  refine rangeSupported_sub (rangeSupported_mono (hA.1.trans Finset.subset_union_left) hF) ?_
  exact rangeSupported_integral (integrable_wave_fst hWI _) (.of_forall fun s => (hloc s).1)

end SigmaModel.RangeLocal
