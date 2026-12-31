module

public import SigmaModel.Proofs.FieldLimit.Coupling.RangeInputs
public import SigmaModel.Proofs.FieldLimit.Coupling.UniformTests
public import SigmaModel.Proofs.FieldLimit.Coupling.UniformEndpoints
public import SigmaModel.Proofs.FieldLimit.Coupling.WindowCoupling
public import SigmaModel.Proofs.FieldLimit.Coupling.FieldEndpoints
public import SigmaModel.Proofs.FieldLimit.Coupling.ProfileBudget
public import SigmaModel.Proofs.FieldLimit.Coupling.CostArithmetic
public import SigmaModel.Proofs.FieldLimit.Increments.Stationary
import all SigmaModel.Proofs.FieldLimit.Coupling.PairDifference
import all SigmaModel.Proofs.FieldLimit.Coupling.HeatTime
import all SigmaModel.Proofs.FieldLimit.Coupling.FieldTest
import all SigmaModel.Proofs.FieldLimit.Coupling.PairedTerminal
import all SigmaModel.Proofs.FieldLimit.Coupling.ProfileMap
import all SigmaModel.Proofs.Bg.Process.Torus.Existence

/-! # The uniform coupling estimate at a selected field range,
L8170–L8237. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix.Norms.Frobenius

namespace SigmaModel.FieldCouplingProof

noncomputable local instance : NormedAddCommGroup (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance
noncomputable local instance : NormedSpace ℝ (E2 →L[ℝ] E2 →L[ℝ] ℝ) := inferInstance

private theorem coupling_mono {X Y : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [PseudoEMetricSpace Y] [MeasurableSpace Y] {μ ν : Measure (X × Y)} {c d : ℝ}
    (hc : 0 ≤ c) (hcd : c ≤ d) (h : CoupledWithin μ ν c) : CoupledWithin μ ν d := by
  obtain ⟨π, D, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨π, D, h₁, h₂, h₃, h₄, h₅.trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc hcd 2))⟩

private theorem profile_jet_one {f : E2 → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ D) :
    fieldJet 1 f ≤ ENNReal.ofReal (2 * D) := by
  simpa using fieldJet_le_of_pointwise (j := 1) hD (fun j hj => hb j (by omega))

private theorem gamma_rate {n R L : ℕ} [NeZero R] [NeZero L]
    {β r B c C : ℝ} {ρ : ℝ → ℝ} {ζ h f g : E2 → ℝ} {S : ℕ → ℝ} {T : ℝ}
    (H : FieldRangeBounds n L R β r B c ρ ζ h S T C) (hC : 0 ≤ C)
    (hm : 1 ≤ fieldSide L r B) {D : ℝ} (hD : 0 ≤ D)
    (hf : ContDiff ℝ 6 f) (hg : ContDiff ℝ 6 g)
    (hfD : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j f x‖ ≤ D)
    (hgD : ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 * ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    let k := fieldLevel L r B
    let m := fieldSide L r B
    let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    let v := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
    eLpNorm (fun q => fieldGamma (pointTime β r) (Y f) (Y g) q -
      (∫ x, f x * g x) • mobProjection (v q)) 2 (torusLaw β R R n) ≤
        ENNReal.ofReal (4 * C * D ^ 2 / m) := by
  let m := fieldSide L r B
  have hfj := profile_jet_one hD hfD
  have hgj := profile_jet_one hD hgD
  apply (H.gamma f g (hf.of_le (by norm_num)) (hg.of_le (by norm_num))
    (hfj.trans_lt ENNReal.ofReal_lt_top) (hgj.trans_lt ENNReal.ofReal_lt_top)).trans
  calc
    _ ≤ ENNReal.ofReal (C / m ^ 2) * ENNReal.ofReal (2 * D) * ENNReal.ofReal (2 * D) := by
      gcongr
    _ = ENNReal.ofReal (4 * C * D ^ 2 / m ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (4 * C * D ^ 2 / m) := by
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_left (by positivity) (by linarith)
      nlinarith [sq_nonneg (m - 1)]


/-- The fixed coupling rate follows from the quantitative field inputs on
the selected range. -/
theorem uniform_range_coupling (n : ℕ) (hn : 3 ≤ n) (h : E2 → ℝ) (hh : IsAnchorWeight h)
    (T A C : ℝ) (hT : 0 < T) (hA : 0 < A) (hC : 1 ≤ C)
    (hterminal : FieldMeshTerminal.Stmt) (hcov : FieldMeshCovariance.Stmt) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (L R : ℕ) [NeZero L] [NeZero R] (β r B c : ℝ)
      (ρ : ℝ → ℝ) (ζ : E2 → ℝ) (S : ℕ → ℝ), 0 < β → 0 < r → 3 ≤ R →
      IsFieldCutoff ζ → max 1 (2 * A) ≤ fieldSide L r B →
      ContDiff ℝ (⊤ : ℕ∞) (mobDirection (n := n) (L := L) ρ c S (fieldLevel L r B)) →
      FieldRangeBounds n L R β r B c ρ ζ h S T C →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (q : ℝ≥0 → Ω → Config (Site R R) n), IsLangevin β R P q →
      ∀ (Ω' : Type) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
      (E' : Ω' → Amb n) (W : (ℝ × E2 → ℝ) → Ω' → Amb n), IsLimitData P' E' W →
      ∀ (J : ℕ) (K s : ℝ) (f : Fin J → E2 → ℝ) (τ : Fin J → ℝ),
      IsFieldProfiles A K f → (∀ i, τ i ∈ Icc 0 T) → 1 ≤ s →
      s ≤ (fieldSide L r B) ^ (1 / 32 : ℝ) →
      CoupledWithin (P.map fun o => (anchorDir β r B h (fun u => q u o),
        fieldSpinSamples β r B h f τ (fun u => q u o)))
        (P'.map fun o => (E' o, fieldLimitSamples E' W h f τ o))
        (C' * fieldCouplingCost (fieldSide L r B) s K J) := by
  obtain ⟨Cw, hCw, Hjets⟩ := paired_profile_jets h hh A hA
  obtain ⟨Cn, hCn, Hnorm⟩ := weighted_profile_norms
  obtain ⟨Ch, hCh, Hheat⟩ := backward_weighted_jet
  let radius := max 1 (2 * A)
  have hradius : 0 < radius := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨Cp, hCp, Hpast⟩ := FieldPast.proof h hh T radius hT.le hradius
  obtain ⟨Ct, hCt, Htail⟩ := stoppedNoise_coupled_limit n h hh T radius hT.le hradius
  let Cj := Ch * Cw * (2 + T) ^ 4
  let a := 1 + 5 * C * (1 + ‖laplacianTrace‖) * Cj
  let b := 1 + C * Cp * Cn * Cw * (1 + (Real.log 2)⁻¹) + Ct * Cn * Cw
  let c₀ := 4 * C * Cw
  let Q₀ := (Cn * Cw) ^ 2
  let G₀ := 4 * C * Cj ^ 2
  let Λ₀ := 2 * (a * (Real.sqrt (Q₀ + G₀) + a) +
    Real.sqrt (Q₀ + G₀) * a) + 2 * G₀ + 4 * Real.sqrt n * Q₀ * C
  let e := 2 * (2 * n : ℝ) ^ (5 / 4 : ℝ) * Real.sqrt (Λ₀ * (1 + T))
  let C' := C + Real.sqrt n * (b + c₀ + 4 * a + 2 * (1 + T) * a) + e + b / Real.log 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCj : 0 < Cj := by dsimp [Cj]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hQ₀ : 0 ≤ Q₀ := by dsimp [Q₀]; positivity
  have hG₀ : 0 ≤ G₀ := by dsimp [G₀]; positivity
  have hΛ₀ : 0 ≤ Λ₀ := by dsimp [Λ₀]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hC' : 0 < C' := by
    have h1 : 0 ≤ b + c₀ + 4 * a + 2 * (1 + T) * a :=
      add_nonneg (add_nonneg (add_nonneg hb.le hc₀.le) (mul_nonneg zero_le_four ha.le))
        (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one hT.le)) ha.le)
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hC) (mul_nonneg (Real.sqrt_nonneg _) h1))
      he) (div_nonneg hb.le hlog.le)
  refine ⟨C', hC', ?_⟩
  intro L R _ _ β r B c ρ ζ S hβ hr hR hζ hside hsmooth H Ω _ P _ q hq
    Ω' _ P' _ E' W hd J K s f τ hf hτ hs hs'
  let m := fieldSide L r B
  let k := fieldLevel L r B
  let θ := pointTime β r
  let μ := torusLaw β R R n
  let V := fieldTorusPotential β R n
  let Y := fieldSmoothAmbient (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let v := fieldMeanAnchor (t := R) (w := R) (n := n) (L := L) ρ c S k m ζ h
  let F := pairedFamily f (fun i => (∫ x, f i x) • h)
  let σ := pairedFamily (fun i => s + τ i) (fun _ => s)
  have hm : 1 ≤ m := (le_max_left _ _).trans hside
  have hm' : 0 < m := by linarith
  have hs'₀ : 0 < s := by linarith
  have hK : 0 < K := by linarith [hf.2.1]
  have hθ : 0 < θ := div_pos (sq_pos_of_pos hr) hβ
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_torusLaw (by omega) β R R
  have htime : 0 ≤ s + T := by linarith
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := Bg.TorusProcessExists.torusAmbientEnergy_smooth β R n
  have hVe (x : Config (Site R R) n) : V (ambient x) = torusEnergy β x := by
    simp only [V, fieldTorusPotential, torusEnergy, energyOn, bondsMeeting_univ, bondEnergy,
      ambient]
  have hY (f : E2 → ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Y f) :=
    fieldSmoothAmbient_smooth hζ hh hm hsmooth f
  have hv : Measurable v :=
    (fieldMeanAnchor_continuous ρ c S k ζ h hζ hh hm hsmooth).measurable
  have hmap (t : ℝ) (ht : t ∈ Icc 0 (s + T)) :
      MeasurePreserving (q ((θ * t).toNNReal)) P μ :=
    ⟨hq.measurable _, FieldIncrement.stationary_map hq hn hR hβ _⟩
  have hmap0 : MeasurePreserving (q 0) P μ := by
    simpa using hmap 0 ⟨le_rfl, htime⟩
  have hjets (i : Fin (J + J)) := Hjets hf i
  have hF₁ (i : Fin (J + J)) := Hnorm (F i) (Cw * K) (by positivity)
    (hjets i).1.continuous (fun x => by
      simpa only [norm_iteratedFDeriv_zero] using ((hjets i).2.1 0 (by norm_num) x))
  have hFf (i : Fin J) : F (Fin.castAdd J i) = f i := by
    simp only [F, pairedFamily, Fin.addCases_left]
  have hFg (i : Fin J) : F (Fin.natAdd J i) = (∫ x, f i x) • h := by
    simp only [F, pairedFamily, Fin.addCases_right]
  have hfi (i : Fin J) : Integrable (f i) := hFf i ▸ (hF₁ (Fin.castAdd J i)).1
  have hgi (i : Fin J) : Integrable ((∫ x, f i x) • h) := hFg i ▸ (hF₁ (Fin.natAdd J i)).1
  have hhi : Integrable h := integral_anchorWeight hh
  have hσ (i : Fin (J + J)) : 0 < σ i ∧ σ i ≤ s + T := by
    apply Fin.addCases (motive := fun i => 0 < σ i ∧ σ i ≤ s + T) ?_ ?_ i
    · intro i
      simp only [σ, pairedFamily, Fin.addCases_left]
      exact ⟨by linarith [(hτ i).1], by linarith [(hτ i).2]⟩
    · intro i
      simp only [σ, pairedFamily, Fin.addCases_right]
      exact ⟨hs'₀, by linarith⟩
  let Djet := Cj * K * s ^ 4
  have hDjet : 0 ≤ Djet := by dsimp [Djet]; positivity
  have hheat (i : Fin (J + J)) (t : ℝ) (ht : t ∈ Icc 0 (σ i)) :
      ContDiff ℝ 6 (backwardProfile (σ i) (F i) t) ∧
        ∀ j ≤ 6, ∀ x, (1 + ‖x‖) ^ 8 *
          ‖iteratedFDeriv ℝ j (backwardProfile (σ i) (F i) t) x‖ ≤ Djet := by
    obtain ⟨hsmooth, hb⟩ := Hheat (hjets i).1 (by positivity)
      (hσ i).1.le (hjets i).2.1 t ht
    refine ⟨hsmooth, fun j hj x => (hb j hj x).trans ?_⟩
    have htime : 1 + σ i ≤ (2 + T) * s := by
      linarith only [(hσ i).2,
        mul_nonneg (add_nonneg zero_le_one hT.le) (sub_nonneg.mpr hs)]
    have hp := pow_le_pow_left₀ (by linarith [(hσ i).1] : 0 ≤ 1 + σ i) htime 4
    dsimp [Djet, Cj]
    calc
      _ ≤ Ch * (Cw * K) * (((2 + T) * s) ^ 4) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by ring
  obtain ⟨tests⟩ := uniform_window_tests hn hR hβ hr hζ hh hm (by linarith) hsmooth H
    F σ (fun i => (hσ i).1) K s Cj Cw hK hs hCj.le hCw.le
    (fun i => (hjets i).1) (fun i => (hjets i).2.1) hheat
  let err := a * K * s ^ 4 / m
  have herr : 0 ≤ err := by dsimp [err]; positivity
  let Q := Q₀ * K ^ 2 * s ^ 8
  let Γ := G₀ * K ^ 2 * s ^ 8 / m
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hΓ : 0 ≤ Γ := by dsimp [Γ]; positivity
  have htrace (i : Fin (J + J)) : (∫ x, F i x ^ 2) ≤ Q := by
    apply (hF₁ i).2.2.2.trans
    dsimp [Q, Q₀]
    nlinarith only [mul_nonneg (sq_nonneg (Cn * Cw * K))
      (sub_nonneg.mpr (show 1 ≤ s ^ 8 from one_le_pow₀ hs))]
  have hI := backward_gram_bound F σ (fun i => (hF₁ i).1) (fun i => (hF₁ i).2.1) Q htrace
  have hgram (t : ℝ) (ht : t ∈ Icc 0 (s + T)) (i j : Fin (J + J))
      (hij : t ≤ min (σ i) (σ j)) := gamma_rate H (by linarith) hm hDjet
    (hheat i t ⟨ht.1, hij.trans (min_le_left _ _)⟩).1
    (hheat j t ⟨ht.1, hij.trans (min_le_right _ _)⟩).1
    (hheat i t ⟨ht.1, hij.trans (min_le_left _ _)⟩).2
    (hheat j t ⟨ht.1, hij.trans (min_le_right _ _)⟩).2
  let E := fun o => anchorDir β r B h (fun u => q u o)
  let E₀ := fun o => anchorDir β r B h (fun u => q (u + (s * θ).toNNReal) o)
  let X := fun o => fieldSpinSamples β r B h f τ (fun u => q (u + (s * θ).toNNReal) o)
  have hE := measurable_anchorDir β r B hhi q hq.measurable
  have hE₀ := measurable_anchorDir β r B hhi
    (fun u => q (u + (s * θ).toNNReal)) (fun u => hq.measurable _)
  have hX := measurable_spinSamples β r B h f τ hhi hfi
    (fun u => q (u + (s * θ).toNNReal)) (fun u => hq.measurable _)
  obtain ⟨hdir, hshift, hclose⟩ := H.direction Ω P q hq s hs hs'
  have hunit := unit_of_uniform_direction P E hE hdir
  let start := b * K * Real.log (2 * m) / Real.sqrt s
  let endpoint := c₀ * K / m
  let tail := Real.sqrt J * b * K / Real.sqrt s
  have hstart (i : Fin J) (j : Fin n) :
      eLpNorm (fun o => Y (backwardProfile (s + τ i) (f i) 0) (ambient (q 0 o)) j -
        Y (backwardProfile s ((∫ x, f i x) • h) 0) (ambient (q 0 o)) j)
        2 P ≤ ENNReal.ofReal start := by
    have hf₂ : MemLp (f i) 2 volume := hFf i ▸ (hF₁ (Fin.castAdd J i)).2.1
    have hsupport (x : E2) (hx : radius < ‖x‖) : f i x = 0 := by
      rw [← hFf i]
      exact (hjets _).2.2 x hx
    obtain ⟨_, hPast, _⟩ := Hpast (f i) hf₂ hsupport (τ i) (hτ i)
    obtain ⟨hker, _, hmass, hnorm⟩ := hPast s hs
    have hL1 : eLpNorm (f i) 1 volume ≤ ENNReal.ofReal (Cn * (Cw * K)) :=
      hFf i ▸ (hF₁ (Fin.castAdd J i)).2.2.1
    apply (uniform_start_estimate P (q 0) hmap0 H (by linarith) hm hζ hh hsmooth
      (f i) (hfi i) hhi (τ i) s Cp _ (hτ i).1 hs hCp.le (by positivity)
      hL1 hker hmass hnorm j).trans
    apply ENNReal.ofReal_le_ofReal
    have hp : 0 ≤ (1 + Ct * Cn * Cw) * K * Real.log (2 * m) / Real.sqrt s := by
      have : 0 ≤ Real.log (2 * m) := hlog.le.trans (log_lower m hm)
      positivity
    dsimp [start, b]
    ring_nf at hp ⊢
    linarith only [hp]
  have hend (i : Fin J) (j : Fin n) :
      eLpNorm (fun o => X o (i, j) -
        (Y (f i) (ambient (q ((θ * (s + τ i)).toNNReal) o)) j -
          Y ((∫ x, f i x) • h) (ambient (q ((θ * s).toNNReal) o)) j)) 2 P ≤
          ENNReal.ofReal endpoint := by
    have hf₁ := (hjets (Fin.castAdd J i)).1
    have hg₁ := (hjets (Fin.natAdd J i)).1
    have hfD := (hjets (Fin.castAdd J i)).2.1
    have hgD := (hjets (Fin.natAdd J i)).2.1
    have hfs := (hjets (Fin.castAdd J i)).2.2
    have hgs := (hjets (Fin.natAdd J i)).2.2
    change ContDiff ℝ 10 (F (Fin.castAdd J i)) at hf₁
    change ContDiff ℝ 10 (F (Fin.natAdd J i)) at hg₁
    rw [hFf] at hf₁
    rw [hFg] at hg₁
    simp only [pairedFamily, Fin.addCases_left] at hfD hfs
    simp only [pairedFamily, Fin.addCases_right] at hgD hgs
    have h := uniform_end_estimate P q H (by linarith) hβ hm hζ hh hsmooth f τ hfi hhi
      s (Cw * K) hs'₀.le (by positivity) i j (hτ i).1
      (hmap (s + τ i) ⟨by linarith [(hτ i).1], by linarith [(hτ i).2]⟩)
      (hmap s ⟨hs'₀.le, by linarith⟩) hf₁ hg₁
      (fun x hx => hfs x (hside.trans_lt hx)) (fun x hx => hgs x (hside.trans_lt hx)) hfD hgD
    convert h using 1
    congr 1
    dsimp [endpoint, c₀, m]
    ring
  have hfdata (i : Fin J) : MemLp (f i) 2 volume ∧ Integrable (f i) ∧
      eLpNorm (f i) 1 volume ≤ ENNReal.ofReal (Cn * Cw * K) ∧
      ∀ x, radius < ‖x‖ → f i x = 0 := by
    rw [← hFf i]
    exact ⟨(hF₁ _).2.1, (hF₁ _).1, by
      rw [mul_assoc]; exact (hF₁ _).2.2.1, (hjets _).2.2⟩
  have htail₀ := Htail P' E' W hd f τ (Cn * Cw * K) s (by positivity) hs hτ hfdata
  have htail := coupling_mono (by positivity)
    (show Real.sqrt J * Ct * (Cn * Cw * K) / Real.sqrt s ≤ tail from by
      dsimp [tail, b]
      have hp : 0 ≤ Real.sqrt J * (1 + C * Cp * Cn * Cw *
        (1 + (Real.log 2)⁻¹)) * K / Real.sqrt s := by positivity
      ring_nf at hp ⊢
      linarith only [hp]) htail₀
  have hcouple := paired_window_coupling P P' μ q hq hn hR hβ hθ.le hT.le hs hterminal hcov
    V hV hVe v hv H.anchorNorm E E₀ E' W hE hE₀ hd hunit (hdir.trans hd.uniform.symm)
    (anchorDir_initial_measurable β r B hhi q hq.measurable θ (s + T) hθ.le htime)
    Y (fun f => (hY f).of_le (by simp)) h f τ hτ hfi (fun i => (hfdata i).1)
    hgi (fun i => hFg i ▸ (hF₁ (Fin.natAdd J i)).2.1)
    herr herr herr tests Q Γ (C / m) start endpoint (C / m) tail hQ hΓ
    (div_nonneg (zero_le_one.trans hC) (zero_le_one.trans hm))
    (div_nonneg (mul_nonneg (mul_nonneg hb.le hK.le) (hlog.le.trans (log_lower m hm)))
      (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg hc₀.le hK.le) (zero_le_one.trans hm))
    (div_nonneg (zero_le_one.trans hC) (zero_le_one.trans hm))
    (div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hb.le) hK.le)
      (Real.sqrt_nonneg _)) hmap
    (fun t ht => by simpa only [mul_comm θ t] using hclose t ht) hshift X hX hstart hend
    htrace (fun t ht => hI t ht.1) (fun t ht i j hij => by
      have heq : 4 * C * Djet ^ 2 / m = Γ := by dsimp [Djet, Γ, G₀]; ring
      convert hgram t ht i j hij using 1
      rw [heq]) htail
  let Λ := 2 * (err * (Real.sqrt (Q + Γ) + err) + Real.sqrt (Q + Γ) * err) + 2 * Γ +
    4 * Real.sqrt n * Q * (C / m)
  have hΛ : Λ ≤ Λ₀ * K ^ 2 * s ^ 8 / m :=
    bracket_cost_bound n m s K a Q₀ G₀ C hm hs hK.le ha.le hQ₀ hG₀
  have hmesh := mesh_cost_bound n J m s K T Λ₀ hm hs hK.le hT.le hΛ₀ Λ hΛ
  have hcost := field_cost_sum n J m s K T C b c₀ a e hm hs hf.2.1 hf.1 hT.le
    (by linarith) hb.le hc₀.le ha.le he
  have hmesh' : 2 * Real.sqrt (Real.sqrt ((J + J) * n : ℕ) *
      ((((J + J) * n : ℕ) : ℝ) ^ 2 * Λ * (s + T))) ≤
        e * (K * (J : ℝ) ^ (5 / 4 : ℝ) * s ^ (9 / 2 : ℝ) / Real.sqrt m) := hmesh
  rw [fieldSpinSamples_shift hn hR hβ hq r B h f τ hhi hfi (s * θ).toNNReal]
  refine coupling_mono ?_ ?_ hcouple
  · have := hlog.le.trans (log_lower m hm)
    positivity
  · dsimp only at hcost
    apply le_trans ?_ hcost
    change C / m + Real.sqrt ((J * n : ℕ) : ℝ) *
      (start + endpoint + 4 * err + 2 * (s + T) * err) +
      2 * Real.sqrt (Real.sqrt ((J + J) * n : ℕ) *
        ((((J + J) * n : ℕ) : ℝ) ^ 2 * Λ * (s + T))) + tail ≤ _
    have hE : start + endpoint + 4 * err + 2 * (s + T) * err =
        b * K * Real.log (2 * m) / Real.sqrt s + c₀ * K / m +
        4 * a * K * s ^ 4 / m + 2 * (s + T) * (a * K * s ^ 4 / m) := by
      dsimp [start, endpoint, err]
      ring
    rw [hE]
    exact add_le_add (add_le_add le_rfl hmesh') le_rfl

end SigmaModel.FieldCouplingProof
