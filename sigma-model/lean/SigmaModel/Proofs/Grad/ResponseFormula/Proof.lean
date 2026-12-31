module

public import SigmaModel.Statements.Grad.ResponseParts
public import SigmaModel.Proofs.Grad.CoordinateMoments.Proof
public import SigmaModel.Proofs.Grad.ResponseFormula.Chart
public import SigmaModel.Proofs.Grad.ResponseFormula.Paths
public import SigmaModel.Proofs.Euclid.Parameters.NormalizedIntegral
public import SigmaModel.Proofs.Euclid.Parameters.FamilyJets
public import SigmaModel.Proofs.Euclid.Covariance.Closed.EuclidCovarianceIdentity

/-!
# GradResponseFormula: the derivative of the regular average
`GradResponseFormula.proof` is the covariance identity for the derivative of the regular
average (P2:L3141–3145). The average is differentiated in the transported frames. The frame
velocity of the response (P2:L3082) differs from theirs by a skew rotation at each site, which
is removed by integration by parts; the covariance with the potential derivative is then
`EuclidCovarianceIdentity`.
-/

public section

open Set Filter MeasureTheory SigmaModel.Compact SigmaModel.Stiff SigmaModel.Grad
open SigmaModel.RegularFamily
open SigmaModel.GradCoordinateMoments (Field localFrame_self field_of_input)
open scoped Topology

namespace SigmaModel

namespace GradResponseFormula

variable {g : Grid} {d : ℕ}

private theorem clm_eq_sum {κ G : Type} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : (κ → ℝ) →L[ℝ] G) (v : κ → ℝ) :
    L v = ∑ k, v k • L (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

private theorem jets_lin {ι κ : Type} [Fintype ι] [Fintype κ] (c : κ → ℝ)
    {f : κ → (ι → ℝ) → ℝ} (hf : ∀ k, Bg.HasPolynomialJets (f k)) :
    Bg.HasPolynomialJets (fun z => ∑ k, c k * f k z) := by
  have he : (fun z => ∑ k, c k * f k z) = ∑ k, (fun _ : ι → ℝ => c k) * f k := by
    funext z
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact Bg.Homotopy.jets_sum _ fun k _ =>
    Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _) (hf k)

/-- The derivative of a parameter test along a line of parameters and a curve of states. -/
private theorem hasDerivAt_test {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {U : Set (κ → ℝ)} {G : (κ → ℝ) → EuclidCoords ι d → ℝ}
    (hG : EuclidParamTest U G) {θ : κ → ℝ} (hθ : θ ∈ U) (v : κ → ℝ)
    {ζ : ℝ → EuclidCoords ι d} {z ζ' : EuclidCoords ι d} (h0 : ζ 0 = z)
    (hζ : HasDerivAt ζ ζ' 0) :
    HasDerivAt (fun t : ℝ => G (θ + t • v) (ζ t))
      ((∑ k, v k * euclidJet G [k] [] θ z) + ∑ c, euclidGrad (G θ) z c * ζ' c) 0 := by
  have hd : DifferentiableAt ℝ (Function.uncurry G) (θ, z) :=
    (hG.2.1.contDiffAt ((hG.1.prod isOpen_univ).mem_nhds ⟨hθ, trivial⟩)).differentiableAt
      (by simp)
  have hp : HasDerivAt (fun t : ℝ => (θ + t • v, ζ t)) (v, ζ') 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    rw [one_smul] at h1
    exact h1.prodMk hζ
  have hp0 : (θ + (0 : ℝ) • v, ζ 0) = (θ, z) := by rw [zero_smul, add_zero, h0]
  have hf := hd.hasFDerivAt
  rw [← hp0] at hf
  have hc := hf.comp_hasDerivAt 0 hp
  rw [hp0] at hc
  refine hc.congr_deriv ?_
  have hD : HasFDerivAt (Function.uncurry G) (fderiv ℝ (Function.uncurry G) (θ, z)) (θ, z) :=
    hd.hasFDerivAt
  generalize fderiv ℝ (Function.uncurry G) (θ, z) = L at hD ⊢
  have h1 : fderiv ℝ (fun t => G t z) θ = L.comp (ContinuousLinearMap.inl ℝ _ _) := by
    have h := hD.comp θ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ z)
    exact h.fderiv
  have h2 : fderiv ℝ (G θ) z = L.comp (ContinuousLinearMap.inr ℝ _ _) := by
    have h := hD.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ z)
    exact h.fderiv
  have hsplit : L (v, ζ') = fderiv ℝ (fun t => G t z) θ v + fderiv ℝ (G θ) z ζ' := by
    rw [h1, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    congr 1
    simp
  rw [hsplit, clm_eq_sum (fderiv ℝ (fun t => G t z) θ) v, clm_eq_sum (fderiv ℝ (G θ) z) ζ']
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_eq_mul, mul_comm]
  rfl

private theorem contDiff_q {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (x : g.X) : ContDiff ℝ (⊤ : ℕ∞) (fun z => D.q V E z x) := by
  obtain ⟨-, ⟨e, he⟩, -⟩ := h.frame x
  have hτ := h.tau_pos
  have hc : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : EuclidCoords g.X d => cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
    have := (ConditionalConvexity.cut_contDiff (d := d) D.trunc hτ).comp
      (siteCLM (d := d) x).contDiff
    exact this
  have hne (z : EuclidCoords g.X d) :
      1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖^2 ≠ 0 := by
    have h1 : ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖ ≤ D.tests.τ/16 :=
      ConditionalConvexity.norm_cut_le D.trunc hτ (euclidSite z x)
    have h2 := h.tau_lt
    have h3 := norm_nonneg (cutCoord D.trunc D.tests.τ (euclidSite z x))
    exact ne_of_gt (by nlinarith)
  have hq : (fun z => D.q V E z x) = fun z =>
      Real.sqrt (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite z x)‖^2) • D.pred V x +
        e.toContinuousLinearMap (cutCoord D.trunc D.tests.τ (euclidSite z x)) := by
    funext z
    change spinAt (D.pred V x) (E x) (cutCoord D.trunc D.tests.τ (euclidSite z x)) = _
    rw [spinAt, he]
    rfl
  rw [hq]
  exact (((contDiff_const.sub (hc.norm_sq ℝ)).sqrt hne).smul contDiff_const).add
    (e.toContinuousLinearMap.contDiff.comp hc)

/-- The identity for one coarse field, frame and response. -/
private theorem formula {D : ConditionalData g d} {V : Config g.Y (d+1)} {E : Frame d g.X}
    (h : Field D V E) (hd : 0 < d) (hV : V ∈ chart D.tests.τ) (hvalid : D.tests.Valid)
    (hsym : (g.A D.φ D.incoming.K).transpose = g.A D.φ D.incoming.K)
    (hmid : ∀ z, D.q V E z ∈ ambientChart (chart (D.tests.τ/2)))
    (hb : 0 < D.b) {γ : ℝ} (hpot : EuclidPotential (D.W V E) γ)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (hleg : g.Legal)
    (hP : g.PredictionBound D.φ D.incoming.K a B)
    (hpred : ∀ x, 3/4 ≤ ‖g.predict D.φ D.incoming.K V x‖)
    {w : g.Y → Amb (d+1)} (hw : Tangent V w)
    {u : EuclidCoords g.X d → EuclidCoords g.X d} (hu : IsResponse D V E w u)
    {F : Config g.X (d+1) → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (normalizedExtension F) (ambientChart (chart D.tests.τ))) :
    Integrable (fun z => fderiv ℝ (normalizedExtension F) (D.q V E z)
        (liftVelocity D V E w u z)) (euclidLaw D.b (D.W V E)) ∧
      derivative (fun V' => ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z)
          ∂euclidLaw D.b (D.family V E none V')) V w =
        ∫ z, fderiv ℝ (normalizedExtension F) (D.q V E z) (liftVelocity D V E w u z)
          ∂euclidLaw D.b (D.W V E) := by
  obtain ⟨A, R, hskew, hrot⟩ := exists_rotation h ha hB hleg hP hpred hw
  obtain ⟨U, hUo, h0, hfam, htest, hU⟩ := exists_chart h hd hV hvalid hsym hmid hpot hF
  set θ0 := fieldCoord V with hθ0
  set W := D.ambientFamily V E none with hWdef
  set Fc := chartTest D V E F with hFc
  set μ := euclidLaw D.b (D.W V E) with hμ
  have hWeq (θ) (hθ : θ ∈ U) : W θ = D.W (read V θ) (D.localFrame V E (read V θ)) := by
    funext z
    have hne := (hU θ hθ).1
    change normalizedExtension (fun V' => D.family V E none V' z) (coordField θ) = _
    rw [normalizedExtension, dite_eq_left hne, RegularFamily.read, dite_eq_left hne]
    rfl
  have hW0 : W θ0 = D.W V E := by rw [hWeq θ0 h0, hθ0, read_base, localFrame_self h]
  have hF0 : Fc θ0 = fun z => normalizedExtension F (D.q V E z) := by
    funext z
    change normalizedExtension F (D.q (read V θ0) (D.localFrame V E (read V θ0)) z) = _
    rw [hθ0, read_base, localFrame_self h]
  -- polynomial jets
  have hf0j : Bg.HasPolynomialJets (Fc θ0) := EuclidFamilyJets.proof d U Fc htest θ0 h0 [] []
  have hjF (k) : Bg.HasPolynomialJets (euclidJet Fc [k] [] θ0) :=
    EuclidFamilyJets.proof d U Fc htest θ0 h0 [k] []
  have hjW (k) : Bg.HasPolynomialJets (euclidJet W [k] [] θ0) :=
    EuclidFamilyJets.proof d U W hfam.1 θ0 h0 [k] []
  let wc : g.Y × Fin (d+1) → ℝ := fun c => w c.1 c.2
  let Fdot := fun z => ∑ k, wc k * euclidJet Fc [k] [] θ0 z
  let Wdot := fun z => ∑ k, wc k * euclidJet W [k] [] θ0 z
  let Frot := fun z => ∑ c, euclidGrad (Fc θ0) z c * rotField A z c
  let Wrot := fun z => ∑ c, euclidGrad (D.W V E) z c * rotField A z c
  have hFdot : Bg.HasPolynomialJets Fdot := jets_lin wc hjF
  have hWdot : Bg.HasPolynomialJets Wdot := jets_lin wc hjW
  have hFrot : Bg.HasPolynomialJets Frot := jets_grad_rot A hf0j
  have hWrot : Bg.HasPolynomialJets Wrot := jets_grad_rot A hpot.2.1
  have hint {f} (hf : Bg.HasPolynomialJets f) : Integrable f μ := integrable_of_jets hb hpot hf
  -- the rotated path
  have hev : ∀ᶠ t : ℝ in 𝓝 0, θ0 + t • wc ∈ U := by
    have hc : Continuous fun t : ℝ => θ0 + t • wc :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine hc.continuousAt.preimage_mem_nhds (hUo.mem_nhds ?_)
    rwa [zero_smul, add_zero]
  have hpoint (z : EuclidCoords g.X d) :
      dotPotential D V E w z = Wdot z + Wrot z ∧
      fderiv ℝ (normalizedExtension F) (D.q V E z)
        (fun x => frameVelocity D V w x (D.q V E z x)) = Fdot z + Frot z := by
    obtain ⟨hζ0, hζ, hWd, hqd⟩ := hrot z
    constructor
    · have h1 := hasDerivAt_test (d := d) hfam.1 h0 wc hζ0 hζ
      rw [hW0] at h1
      refine hWd.unique (h1.congr_of_eventuallyEq ?_)
      filter_upwards [hev] with t ht
      exact (congrFun (hWeq _ ht) _).symm
    · have h1 := hasDerivAt_test (d := d) htest h0 wc hζ0 hζ
      have hmem : D.q V E z ∈ ambientChart (chart D.tests.τ) := by
        obtain ⟨hn, hc⟩ := hmid z
        exact ⟨hn, fun e => (hc e).trans (by linarith [h.tau_pos])⟩
      have hdF : DifferentiableAt ℝ (normalizedExtension F) (D.q V E z) :=
        (hF.contDiffAt ((CompactMinimumComparison.ambientChart_open _).mem_nhds
          hmem)).differentiableAt (by simp)
      have hbase : D.q (read V (θ0 + (0 : ℝ) • wc))
          (D.localFrame V E (read V (θ0 + (0 : ℝ) • wc)))
          (ConditionalInverse.frameCoords (R 0) z) = D.q V E z := by
        rw [zero_smul, add_zero,
          show ConditionalInverse.frameCoords (R 0) z = z from hζ0, hθ0, read_base,
          localFrame_self h]
      have hf := hdF.hasFDerivAt
      rw [← hbase] at hf
      have h2 := hf.comp_hasDerivAt 0 hqd
      rw [hbase] at h2
      exact h2.unique h1
  have hv (z : EuclidCoords g.X d) :
      fderiv ℝ (normalizedExtension F) (D.q V E z) (liftVelocity D V E w u z) =
        Fdot z + Frot z + ∑ c, euclidGrad (Fc θ0) z c * u z c := by
    have hmem : D.q V E z ∈ ambientChart (chart D.tests.τ) := by
      obtain ⟨hn, hc⟩ := hmid z
      exact ⟨hn, fun e => (hc e).trans (by linarith [h.tau_pos])⟩
    have hdF : DifferentiableAt ℝ (normalizedExtension F) (D.q V E z) :=
      (hF.contDiffAt ((CompactMinimumComparison.ambientChart_open _).mem_nhds
        hmem)).differentiableAt (by simp)
    have hdq : HasFDerivAt (fun z => D.q V E z)
        (ContinuousLinearMap.pi fun x => fderiv ℝ (fun z' => D.q V E z' x) z) z :=
      hasFDerivAt_pi.mpr fun x => ((contDiff_q h x).differentiable (by simp) z).hasFDerivAt
    have hchain : fderiv ℝ (Fc θ0) z = (fderiv ℝ (normalizedExtension F) (D.q V E z)).comp
        (ContinuousLinearMap.pi fun x => fderiv ℝ (fun z' => D.q V E z' x) z) := by
      rw [hF0]
      exact (hdF.hasFDerivAt.comp z hdq).fderiv
    have hsum : fderiv ℝ (normalizedExtension F) (D.q V E z)
        (fun x => fderiv ℝ (fun z' => D.q V E z' x) z (u z)) =
          ∑ c, euclidGrad (Fc θ0) z c * u z c := by
      have h1 : fderiv ℝ (Fc θ0) z (u z) = ∑ c, euclidGrad (Fc θ0) z c * u z c := by
        rw [clm_eq_sum (fderiv ℝ (Fc θ0) z) (u z)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_eq_mul, mul_comm]
        rfl
      rw [← h1, hchain]
      rfl
    have hsplit : liftVelocity D V E w u z =
        (fun x => frameVelocity D V w x (D.q V E z x)) +
          fun x => fderiv ℝ (fun z' => D.q V E z' x) z (u z) := rfl
    rw [hsplit, map_add, (hpoint z).2, hsum]
  -- the response
  obtain ⟨dr, hsol⟩ := hu
  have hmemLp {f} (hf : Bg.HasPolynomialJets f) : MemLp f 2 μ := by
    have := (EuclidNormalize.proof d γ D.b (D.W V E) hb hpot).2.2.2 f hf 2
    rwa [ENNReal.coe_ofNat] at this
  have hSc (c : EuclidCoord g.X d) :
      Integrable (fun z => euclidGrad (Fc θ0) z c * u z c) μ :=
    (hmemLp (Bg.Homotopy.jets_coordDeriv hf0j c)).integrable_mul (hsol.1.1 fun _ => c)
  have hS : Integrable (fun z => ∑ c, euclidGrad (Fc θ0) z c * u z c) μ :=
    integrable_finsetSum _ fun c _ => hSc c
  have hdot : dotPotential D V E w = fun z => Wdot z + Wrot z := funext fun z => (hpoint z).1
  have hneg : Bg.HasPolynomialJets (fun z => -dotPotential D V E w z) := by
    have he : (fun z => -dotPotential D V E w z) =
        (fun _ => (-1 : ℝ)) * fun z => Wdot z + Wrot z := by
      funext z
      rw [hdot, Pi.mul_apply, neg_one_mul]
    rw [he]
    exact Bg.Homotopy.jets_mul (Bg.Homotopy.jets_const _) (Bg.Homotopy.jets_add hWdot hWrot)
  have hsrc : (fun (z : EuclidCoords g.X d) (A : EuclidIndex g.X d 1) =>
        -euclidGrad (dotPotential D V E w) z (A 0)) =
      fun z A => euclidGrad (fun y => -dotPotential D V E w y) z (A 0) := by
    funext z A
    change -fderiv ℝ (dotPotential D V E w) z (Pi.single (A 0) 1) =
      fderiv ℝ (fun y => -dotPotential D V E w y) z (Pi.single (A 0) 1)
    rw [fderiv_fun_neg, neg_apply]
  rw [hsrc] at hsol
  have hcov := EuclidCovarianceIdentity.proof d γ D.b (D.W V E)
    (fun y => -dotPotential D V E w y) (Fc θ0) hb hpot hneg hf0j _ dr hsol
  have hcovS : (∫ z, ∑ A : EuclidIndex g.X d 1, u z (A 0) * euclidGrad (Fc θ0) z (A 0) ∂μ) =
      ∫ z, ∑ c, euclidGrad (Fc θ0) z c * u z c ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (EuclidCoord g.X d)) _ _ fun A => ?_
    exact mul_comm _ _
  have hneg_cov : euclidCov μ (fun y => -dotPotential D V E w y) (Fc θ0) =
      -(euclidCov μ Wdot (Fc θ0) + euclidCov μ Wrot (Fc θ0)) := by
    have h1 : (∫ z, -dotPotential D V E w z * Fc θ0 z ∂μ) =
        -((∫ z, Wdot z * Fc θ0 z ∂μ) + ∫ z, Wrot z * Fc θ0 z ∂μ) := by
      have i1 : Integrable (fun z => Wdot z * Fc θ0 z) μ :=
        hint (Bg.Homotopy.jets_mul hWdot hf0j)
      have i2 : Integrable (fun z => Wrot z * Fc θ0 z) μ :=
        hint (Bg.Homotopy.jets_mul hWrot hf0j)
      rw [← integral_add i1 i2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change -dotPotential D V E w z * Fc θ0 z = -(Wdot z * Fc θ0 z + Wrot z * Fc θ0 z)
      rw [hdot]
      ring
    have h2 : (∫ z, -dotPotential D V E w z ∂μ) = -((∫ z, Wdot z ∂μ) + ∫ z, Wrot z ∂μ) := by
      rw [integral_neg, ← integral_add (hint hWdot) (hint hWrot), hdot]
    unfold euclidCov
    rw [h1, h2]
    ring
  have hrotcov : D.b * euclidCov μ Wrot (Fc θ0) = ∫ z, Frot z ∂μ :=
    cov_grad_rot hb hpot hf0j hskew
  rw [show (∫ z, ∑ A, (fun z (A : EuclidIndex g.X d 1) => u z (A 0)) z A *
      euclidGrad (Fc θ0) z (A 0) ∂euclidLaw D.b (D.W V E)) = _ from hcovS] at hcov
  rw [← hμ, hneg_cov] at hcov
  -- the right side
  have hvfun : (fun z => fderiv ℝ (normalizedExtension F) (D.q V E z)
        (liftVelocity D V E w u z)) =
      fun z => Fdot z + Frot z + ∑ c, euclidGrad (Fc θ0) z c * u z c := funext hv
  have hright : (∫ z, fderiv ℝ (normalizedExtension F) (D.q V E z)
        (liftVelocity D V E w u z) ∂μ) =
      (∫ z, Fdot z ∂μ) + (∫ z, Frot z ∂μ) +
        ∫ z, ∑ c, euclidGrad (Fc θ0) z c * u z c ∂μ := by
    have i1 : Integrable (fun z => Fdot z + Frot z) μ := (hint hFdot).add (hint hFrot)
    rw [hvfun, integral_add i1 hS, integral_add (hint hFdot) (hint hFrot)]
  refine ⟨?_, ?_⟩
  · rw [hvfun]
    exact ((hint hFdot).add (hint hFrot)).add hS
  -- the left side
  set avg := fun V' => ∫ z, normalizedExtension F (D.q V' (D.localFrame V E V') z)
    ∂euclidLaw D.b (D.family V E none V') with havgdef
  set Ef := fun θ => ∫ z, Fc θ z ∂euclidLaw D.b (W θ) with hEf
  have hE := EuclidExpectationDerivative.proof d (γ/2) D.b U W Fc hb hfam htest
  have havg (θ) (hθ : θ ∈ U) : normalizedExtension avg (coordField θ) = Ef θ := by
    have hne := (hU θ hθ).1
    have e : (fun Y => unitSpin (coordField θ Y) (hne Y)) = read V θ := by
      rw [RegularFamily.read, dite_eq_left hne]
    rw [normalizedExtension, dite_eq_left hne, e]
    change _ = ∫ z, Fc θ z ∂euclidLaw D.b (W θ)
    rw [hWeq θ hθ]
    rfl
  let Lm : (g.Y → Amb (d+1)) →L[ℝ] (g.Y × Fin (d+1) → ℝ) :=
    ContinuousLinearMap.pi fun c =>
      (PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) c.2).comp (ContinuousLinearMap.proj c.1)
  have hLm (v : g.Y → Amb (d+1)) : coordField (Lm v) = v := rfl
  have hLm0 : Lm (Bg.ambientConfig V) = θ0 := rfl
  have heq : normalizedExtension avg =ᶠ[𝓝 (Bg.ambientConfig V)] fun v => Ef (Lm v) := by
    have hm : U ∈ 𝓝 (Lm (Bg.ambientConfig V)) := by
      rw [hLm0]
      exact hUo.mem_nhds h0
    filter_upwards [Lm.continuous.continuousAt.preimage_mem_nhds hm] with v hv
    rw [← havg (Lm v) hv, hLm]
  have hEd : DifferentiableAt ℝ Ef (Lm (Bg.ambientConfig V)) :=
    (hE.1.contDiffAt (hUo.mem_nhds h0)).differentiableAt (by simp)
  have hleft : derivative avg V w = ∑ k, wc k * Bg.coordDeriv k Ef θ0 := by
    have h1 : fderiv ℝ (fun v => Ef (Lm v)) (Bg.ambientConfig V) = (fderiv ℝ Ef θ0).comp Lm :=
      (hEd.hasFDerivAt.comp (Bg.ambientConfig V) Lm.hasFDerivAt).fderiv
    rw [derivative, heq.fderiv_eq, h1]
    change fderiv ℝ Ef θ0 wc = _
    rw [clm_eq_sum (fderiv ℝ Ef θ0) wc]
    rfl
  have hk (k) : Bg.coordDeriv k Ef θ0 = (∫ z, euclidJet Fc [k] [] θ0 z ∂μ) -
      D.b * euclidCov μ (euclidJet W [k] [] θ0) (Fc θ0) := by
    have := hE.2 θ0 h0 k
    rwa [hW0] at this
  have hsumF : (∫ z, Fdot z ∂μ) = ∑ k, wc k * ∫ z, euclidJet Fc [k] [] θ0 z ∂μ := by
    rw [integral_finsetSum _ fun k _ => (hint (hjF k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hsumW : (∫ z, Wdot z ∂μ) = ∑ k, wc k * ∫ z, euclidJet W [k] [] θ0 z ∂μ := by
    rw [integral_finsetSum _ fun k _ => (hint (hjW k)).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hsumWF : (∫ z, Wdot z * Fc θ0 z ∂μ) =
      ∑ k, wc k * ∫ z, euclidJet W [k] [] θ0 z * Fc θ0 z ∂μ := by
    have he : (fun z => Wdot z * Fc θ0 z) =
        fun z => ∑ k, wc k * (euclidJet W [k] [] θ0 z * Fc θ0 z) := by
      funext z
      simp only [Wdot, Finset.sum_mul, mul_assoc]
    have hi (k) : Integrable (fun z => euclidJet W [k] [] θ0 z * Fc θ0 z) μ :=
      hint (Bg.Homotopy.jets_mul (hjW k) hf0j)
    rw [he, integral_finsetSum _ fun k _ => (hi k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hleft' : derivative avg V w =
      (∫ z, Fdot z ∂μ) - D.b * euclidCov μ Wdot (Fc θ0) := by
    rw [hleft, hsumF]
    unfold euclidCov
    rw [hsumWF, hsumW, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hk]
    unfold euclidCov
    ring
  rw [hleft', hright]
  rw [mul_neg, mul_add] at hcov
  linarith [hcov, hrotcov]

end GradResponseFormula

open GradResponseFormula in
/-- The covariance identity for the derivative of the regular average. P2:L3141–3145. -/
theorem GradResponseFormula.proof : GradResponseFormula.Stmt := by
  intro d L hd hL trunc M M' p a B γ csp ha hB hγ _
  have hL0 : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  refine ⟨min (1/2) (1 / (4 * L)), lt_min (by norm_num) (by positivity), fun τ hτ hττ => ?_⟩
  refine ⟨1, le_rfl, fun g D hgL hDτ _ hb V hV E hI w hw u _ hu => ?_⟩
  intro μ v F hF avg
  have hτpos : 0 < D.tests.τ := hDτ ▸ hτ
  have hfield : Field D V E := by
    refine field_of_input hI hτpos ?_ ?_
    · rw [hDτ]
      exact hττ.trans (min_le_left _ _)
    · rw [hDτ, hgL]
      exact hττ.trans (min_le_right _ _)
  obtain ⟨hleg, hvalid, -, -, hprec, -, -, -, hunit, -, -, hpred, hpot, -⟩ := hI
  obtain ⟨hsym, -, -, -, -, hP⟩ := hprec
  rw [← hDτ] at hV hF
  exact formula hfield (by omega) hV hvalid hsym (fun z => (hunit z).2)
    (lt_of_lt_of_le one_pos hb) hpot ha hB hleg hP hpred hw hu hF

end SigmaModel
