module

public import SigmaModel.Statements.Step.LowMomentsAssembly
public import SigmaModel.Proofs.Step.WindowRetained.RegionalEnvelopeRead
public import SigmaModel.Proofs.Step.WindowRetained.CalmRegionalRead
public import SigmaModel.Proofs.Step.WindowRetained.RegionalNoiseBounds
public import SigmaModel.Proofs.Step.WindowRetained.PhysicalFarBound
public import SigmaModel.Proofs.Step.WindowRetained.FormalFarBound
public import SigmaModel.Proofs.Step.WindowRetained.FormalPairRead
public import SigmaModel.Proofs.Step.WindowRetained.RegionalCumulantBound
public import SigmaModel.Proofs.Step.WindowRetained.PlaneTransfer

/-! LowWindowRetainedBound, the sixth-order error of the retained low moment,
paper L2012–L2060. -/

public section

namespace SigmaModel

open Classical WindowRetained LowExpansionAux WindowTail

private theorem calm_constant_le (n : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    K ≤ calmConstant n K := by
  unfold calmConstant
  exact le_mul_of_one_le_left (zero_le_one.trans hK)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem small_rotation_radius (X : StepData) {s : ℕ} {J : ℝ}
    (hX : X.IsLarge s J) (hs : 9 ≤ s) (hJ : 4*(3:ℝ)^8 ≤ J) :
    X.u'*(1+2*(X.M':ℝ))^8 ≤ 1 := by
  have h := (rotation_scale_estimate X hX hs hJ).2.1
  have hM : (X.M':ℝ) ≤ X.M := by exact_mod_cast hX.ratioM.1
  apply le_trans _ h
  unfold rotationScale
  apply mul_le_mul_of_nonneg_left _ (hX.ratioU.1.le.trans hX.ratioU.2.1)
  apply pow_le_pow_left₀ (by positivity)
  unfold StepData.big
  linarith [hX.one_le_p]

private theorem retained_uniform (hP : FormalWindowPolynomial.Stmt)
    (hW : LowWindowMarginals.Stmt) (n : ℕ) (Cl : StepClass)
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    Uniformly n Cl fun m K X₀ => ∀ (𝕜 : Type) [RCLike 𝕜]
      (D : BulkPart 𝕜 n) r δ κ, X₀.Admits r δ κ D true →
      ∀ Y, LowWindowRetained (X₀.onPlane D) r Y (lowMomentWindow X₀ Y)
        (K*X₀.eps^6*X₀.big^m/2) := by
  obtain ⟨U,hU,henv⟩ := regional_envelope_read n
  obtain ⟨M,N,Jn,hJn,hnoise⟩ := regional_noise_bounds n (by omega) U hU
  obtain ⟨A,Jc,hJc,hcalm⟩ := regional_calm_read n
  obtain ⟨Cf,hCf,hfar⟩ := physical_far_bound n
  obtain ⟨Cw,hCw,hformal⟩ := formal_far_bound n
  let F (K : ℝ) := A (calmConstant n K)
  let Jp (K : ℝ) := max Cf (max (2*Cf*K)
    (450*covarianceEnvelopeConstant (M K) (N K)*(originCountConstant K)^7*(Real.exp 1*K)))
  let Jw (K : ℝ) := max (8*K) (9*connectedConstant n 3000 3000 K*K*K*Cw)
  let J (K : ℝ) := max (max (Jn K) (Jc (calmConstant n K)))
    (max (max (Jp K) (Jw K)) (4*(3:ℝ)^8))
  have hdata := Uniformly.and (by omega : 2 ≤ n) (uniform_retained_data n Cl hn hCl)
    (uniform_wick_data hW n Cl hn hCl)
    (fun _ _ _ _ _ _ _ hK hKK h => ⟨h.basic.mono hK hKK,
      fun hM => (h.gaussian hM).mono hKK,h.margins.mono hK hKK,h.laws⟩)
    (by unfold IsMonotoneBound; intros; assumption)
  refine Uniformly.step LargeStep.proof hn hdata (fun _ => 100000000)
    (fun _ => 324000902) (fun _ => J) (fun _ K => retainedBudget (F K) K)
    (fun _ K hK => retained_budget_one _ _ ((hJc _ (hK.trans (calm_constant_le n K hK))).1) hK)
    ?_
  intro _ K X₀ hK hX H 𝕜 _ D r δ κ hAdm Y
  let J₀ := max 1 (J K)
  let Kc := calmConstant n K
  have hKK : K ≤ Kc := calm_constant_le n K hK
  have hKc := hK.trans hKK
  have hJ : J K ≤ J₀ := le_max_right _ _
  have hJ₁ : Jn K ≤ J₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hJ)
  have hJ₂ : Jc Kc ≤ J₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hJ)
  have hJ₃ : Jp K ≤ J₀ := (le_max_left _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hJ))
  have hJ₄ : Jw K ≤ J₀ := (le_max_right _ _).trans ((le_max_left _ _).trans
    ((le_max_right _ _).trans hJ))
  have hJ₅ : 4*(3:ℝ)^8 ≤ J₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  obtain ⟨hM,hN,hJlow⟩ := hJn K hK
  have hJlow' := hJlow.trans hJ₁
  have hMpos : 0 < X₀.M := by
    exact_mod_cast (show (0:ℝ) < X₀.M by linarith [hJlow',hX.range.1])
  have hG := H.1.gaussian hMpos
  have hsmall := small_rotation_radius X₀ hX (by decide) hJ₅
  obtain ⟨L,S⟩ := setup_window X₀ Y hP hK hJlow' hX H.1 H.2
  have hjet := henv X₀ K J₀ _ hK hJlow' hX H.1.basic hG hsmall H.1.basic.symmetry
    Y L (gather_subset_padding X₀ Y) S.labels
  have hno := hnoise X₀ K J₀ _ hK hJ₁ (by decide) hX H.1.basic hG Y
  have hca := hcalm X₀ Kc J₀ _ hKc hJ₂ (by decide) hX
    (H.1.basic.mono hK hKK) (hG.mono hKK) (H.1.margins.mono hK hKK) Y L S.labels
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  obtain ⟨he,he₁,_,_⟩ := eps_properties X₀ hX.normal.strength
  have hA := (hJc Kc hKc).1
  have hnear := regional_near_bound X₀ Y L Kc (A Kc*X₀.big^162000450) _
    (by positivity) ⟨he.le,he₁⟩ hu hX.normal.big S hca hno.exceptional
    (fun z _ => tail_jet_bounds X₀ Y L z _ (hjet z).1 hu (hjet z).2)
  have hf := hfar X₀ K J₀ _ (U K) (M K) (N K) hK (hU K hK) hM hN hJlow'
    ((le_max_left _ _).trans hJ₃)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hJ₃))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hJ₃))
    (by decide) (by decide) hX H.1.basic hG Y L S.labels
    (gather_subset_padding X₀ Y) S.integrability hno (fun z => (hjet z).2)
  have hg (o : Lattice) (ho : (X₀.M':ℝ)/2 < Periods.plane.dist Y o) :=
    hformal X₀ K J₀ _ hK ((le_max_left _ _).trans hJ₄)
      ((le_max_right _ _).trans hJ₄) (by decide) hX H.1.basic.formal hsmall
      Y o (paddedRegion (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) Y)
      (lowMomentWindow X₀ Y) ho (formal_pair_read X₀ Y L hP S H.2 o)
  have hr := regional_cumulant_bound X₀ Y L hP H.2 (by omega) K (A Kc) J₀ _
    hK hA (by linarith) hX H.1.basic S hnear hf hg
  exact plane_transfer X₀ Y (by omega) hu K _ H.1 L S hr 𝕜 D r δ κ hAdm

theorem LowWindowRetainedBound.proof : LowWindowRetainedBound.Stmt := by
  intro _hO _hE _hJ hP _hF hW n Cl hn hCl
  exact retained_uniform hP hW n Cl hn hCl

end SigmaModel
