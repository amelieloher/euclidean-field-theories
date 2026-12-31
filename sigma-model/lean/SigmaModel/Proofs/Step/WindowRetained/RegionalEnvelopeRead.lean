module

public import SigmaModel.Proofs.Step.WindowRetained.RegionalJetEnvelope
public import SigmaModel.Proofs.Step.WindowRetained.EnvelopeScalars

/-! A regional polynomial scale controls every physical and formal retained jet,
LowWindowRetainedBound, L2028–L2034. -/

public section

namespace SigmaModel.WindowRetained

open Classical Finset LowExpansionAux CommonRead

theorem regional_envelope_read (n : ℕ) : ∃ U : ℝ → ℝ,
    (∀ K ≥ 1, 1 ≤ U K) ∧
    ∀ (X₀ : StepData) (K J₀ : ℝ) (s : ℕ), 1 ≤ K → 100 ≤ J₀ →
      X₀.IsLarge s J₀ → RetainedBasic n X₀ K → PlaneGaussianInputs n X₀ K →
      X₀.u'*(1+2*(X₀.M':ℝ))^8 ≤ 1 →
      (X₀.sym = Finset.univ ∨ X₀.sym = turnCodes) →
      let X := X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
      ∀ Y (L : Finset (StepLabel Lattice Lattice)),
        let P := Periods.plane.ball X₀.M' Y
        let B := paddedRegion X Y
        P ⊆ B → (∀ a, a ∈ L ↔ a.order < 6 ∧ X.supp a ⊆ P) →
        ∀ Z : X.free B ∅ × Fin n → ℝ,
        65540 ≤ U K*X₀.big^64*X₀.b*(1+‖Z‖) ∧
        RegionalJetEnvelope X₀ Y L Z (U K*X₀.big^64*X₀.b*(1+‖Z‖)) := by
  obtain ⟨Cl,hCl,hl⟩ := factor_smooth_tail n
  obtain ⟨Co,hCo,ho⟩ := origin_physical_tail n
  obtain ⟨Cw,hCw,hw⟩ := window_value_tail n
  let C := max Cl (max Co Cw)
  have hClC : Cl ≤ C := le_max_left _ _
  have hCoC : Co ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCwC : Cw ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨U,hU,hscale⟩ := uniform_tail_scale n C (hCl.trans hClC)
  refine ⟨U,hU,?_⟩
  intro X₀ K J₀ s hK hJ hX h0 hG hsmall hsym X Y L P B hPB hL Z
  let T := U K*X₀.big^64*X₀.b*(1+‖Z‖)
  obtain ⟨hS,hcut,hCT,hKT,hZT,hpath⟩ := hscale X₀ K J₀ s hK hJ hX h0 hG Y Z
  have hT : 1 ≤ T := le_trans (by norm_num) hS.large
  have hu := hX.ratioU.1.trans_le hX.ratioU.2.1
  have hg := plane_read_geometry h0.plane hG.read (hJ.trans hX.range.1) hsym
  let E := Periods.plane.bondsIn P
  have hlabel (a : StepLabel Lattice Lattice) (ha : a ∈ L) (hoa : a.order = 2) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (labelValue X B P Y a · Z) (T^600000*labelCharge X a) := by
    obtain ⟨k,o,R,rfl,hk⟩ := order_two_label a hoa
    have H := hl X B P Y Z T (X₀.u^2/4) k o R 8 0 0 hg hS hcut
      (hClC.trans hCT) hZT (((hL _).mp ha).2.trans hPB) (Or.inl hk)
      (fun V _ m hm A hA y _ => hpath V m A hm hA y)
    exact smoothLe_mono_real H.1 (label_envelope_scalar hS.large (termCharge_nonneg X k o R))
  have hO := ho X B P Y L Z T (X₀.u^2/4) 8 0 0 hg hS hcut (hCoC.trans hCT) hZT
    hu hPB hL (fun V _ m hm A hA y _ => hpath V m A hm hA y)
  have hfirst (o : Lattice) (j : Fin 2) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (originFirst X B P Y L o j · Z) (T^600000) := by
    exact smoothLe_mono_real (hO o j).1 (origin_envelope_scalar hS.large)
  have hrepeat (o : Lattice) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (originRepeat X B P Y L o · Z) (T^600000) :=
    smoothLe_mono_real (hO o 0).2 (repetition_envelope_scalar hS.large)
  have hb0 : 0 ≤ X₀.b*(1+‖Z‖) :=
    mul_nonneg (zero_le_one.trans hX.normal.strength) (add_nonneg zero_le_one (norm_nonneg _))
  have hB : X₀.b*(1+‖Z‖) ≤ T := by
    dsimp [T]
    calc
      _ ≤ (U K*X₀.big^64)*(X₀.b*(1+‖Z‖)) :=
        le_mul_of_one_le_left hb0
          (one_le_mul_of_one_le_of_one_le (hU K hK) (one_le_pow₀ hX.normal.big))
      _ = _ := by ring
  have hformal (o : Lattice) (j : ℕ) (hj : j ≤ 6) :
      Periods.plane.SmoothLe 8 X₀.u' Y E (fun V => windowFormalValue Y B Z o (X.windowLegs
        (lowMomentWindow X₀ Y)) j V) (T^6002) := by
    apply smoothLe_mono_real (hw X₀ K hK hX.normal hu.le hsmall h0.coefficient Y o B Z _ j hj)
    calc
      _ = Cw*K*(X₀.b*(1+‖Z‖))^6000 := by rw [mul_pow]; ac_rfl
      _ ≤ _ := formal_envelope_scalar hS.large (zero_le_one.trans hCw)
        (zero_le_one.trans hK) hb0 (hCwC.trans hCT) hKT hB
  refine ⟨hS.large,hlabel,hfirst,hrepeat,?_,?_⟩
  · intro o j hj
    exact smoothLe_mono_real (hformal o j hj) (pow_le_pow_right₀ hT (by decide))
  · intro o j hj
    have HH := smoothLe_sub (hformal o (j+1) (by omega)) (hformal o j (by omega))
    have heq : (fun V => windowFormalValue Y B Z o (X.windowLegs (lowMomentWindow X₀ Y))
        (j+1) V-windowFormalValue Y B Z o (X.windowLegs (lowMomentWindow X₀ Y)) j V) =
        (weightedCoefficient X₀ Y B (lowMomentWindow X₀ Y) o j · Z) := by
      funext V
      simp [windowFormalValue,weightedCoefficient,Finset.sum_range_succ,readLegs]
      exact Or.inl rfl
    rw [heq] at HH
    apply smoothLe_mono_real HH
    calc
      _ ≤ T*T^6002 := by rw [← two_mul]; gcongr; exact le_trans (by norm_num) hS.large
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ hT (by decide)

end SigmaModel.WindowRetained



