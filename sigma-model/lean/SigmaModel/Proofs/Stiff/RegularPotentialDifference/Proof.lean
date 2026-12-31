module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Chart
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Decompose
public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Readout
public import SigmaModel.Proofs.Stiff.SpinLiftDifference.Proof
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Proof
public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Proof

/-!
# RegularPotentialDifference (P2:L2679–2691)

At common fine coordinates, the spin-lift comparison controls the incoming energy and the noise
term. The area correction cancels, and the moving precision correction has a field-independent
diagonal. Summing the off-diagonal frame differences gives the site weight.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff

namespace SigmaModel.RegularPotentialDifference

private theorem spin_bound_weaken {g : Grid} {d m : ℕ}
    {a ρ C H M : ℝ} (hρ : ρ ≤ a) (hC : 0 ≤ C) (hH : 0 ≤ H) (hM : 0 ≤ M)
    {V W : Config g.Y (d+1)} {τ : ℝ} (ht : 0 < τ) (ht₁ : τ ≤ 1)
    (z : EuclidCoords g.X d) (I : Fin m → g.X ⊕ g.Y) (i : Fin m) :
    let J := blockLabel g ∘ I
    let u := (diameter J : ℝ) + changedDist V W (J i)
    C * (H + H*(1+M)) * cutLoss τ z I * Real.exp (-a*u) ≤
      (2*C*H) * (1+M) * cutLoss τ z I * siteWeight ρ z (J i) * Real.exp (-ρ*u) := by
  intro J u
  have hu : 0 ≤ u := add_nonneg (Nat.cast_nonneg _) (changedDist_nonneg ..)
  have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hρ) hu)
  have hcut : 0 ≤ cutLoss τ z I := zero_le_one.trans (one_le_cutLoss ht ht₁ z I)
  have hW : 1 ≤ siteWeight ρ z (J i) :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  have h₁ : C * (H + H*(1+M)) ≤ (2*C*H) * (1+M) := by
    have h := mul_nonneg (mul_nonneg hC hH) hM
    nlinarith
  calc
    _ ≤ (2*C*H) * (1+M) * cutLoss τ z I * Real.exp (-ρ*u) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hcut) hExp (Real.exp_nonneg _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hW)
      (Real.exp_nonneg _)

private theorem merge_bounds {A B c₀ c₁ M P Q R : ℝ}
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (h₀ : |c₀| ≤ A*(1+M)*P*Q*R) (h₁ : |c₁| ≤ B*P*Q*R) :
    |c₀+c₁| ≤ (A+B)*(1+M)*P*Q*R := by
  refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  have hb : B ≤ B*(1+M) := le_mul_of_one_le_right hB (by linarith)
  have h : B*P*Q*R ≤ B*(1+M)*P*Q*R := by gcongr
  refine (add_le_add_right h _).trans (le_of_eq ?_)
  ring

end SigmaModel.RegularPotentialDifference

namespace SigmaModel

open RegularPotentialDifference

/-- P2:L2679–2691. Pointwise mixed-derivative comparison of the regular potential. -/
theorem RegularPotentialDifference.proof : RegularPotentialDifference.Stmt := by
  intro d hd c B a hc hB ha trunc
  obtain ⟨rS, hrS, LS, hLS, hS⟩ :=
    SpinLiftDifference.proof d hd c B a hc hB ha trunc 1 one_pos
  obtain ⟨rF, hrF, LF, hLF, hF⟩ := FrameFieldDifference.proof d hd c B a hc hB ha
  obtain ⟨LG, hLG, τG, hτG, hG⟩ := chart_threshold d hB ha trunc
  obtain ⟨K, hK, hk⟩ := coord_derivative_bound d trunc
  let q := min a rF
  have hq : 0 < q := lt_min ha hrF
  let ρ := min rS (q/8)
  have hρ : 0 < ρ := lt_min hrS (by positivity)
  have hρq : 8*ρ ≤ q := by linarith [min_le_right rS (q/8)]
  let L₀ := max LS (max LF LG)
  refine ⟨ρ, hρ, fun csp hcsp => ⟨L₀, hLS.trans (le_max_left _ _), ?_⟩⟩
  intro L hL hLc M hM
  have hLS' := (le_max_left LS (max LF LG)).trans hL
  have hLF' := (le_max_left LF LG).trans ((le_max_right LS (max LF LG)).trans hL)
  have hLG' := (le_max_right LF LG).trans ((le_max_right LS (max LF LG)).trans hL)
  obtain ⟨CS, τS, hCS, hτS, hτS₁, hs⟩ := hS L hLS'
  obtain ⟨CF, τF, hCF, hτF, _, hf⟩ := hF L hLF'
  obtain ⟨CE, τE, hCE, hτE, _, he⟩ :=
    RegularFieldControl.proof d hd c B csp hc hB hcsp L (hLS.trans hLS') hLc M hM
  let τ₀ := min (min τS τF) (min τE τG)
  have hτ₀ : 0 < τ₀ := lt_min (lt_min hτS hτF) (lt_min hτE hτG)
  have hτ₀S : τ₀ ≤ τS := (min_le_left _ _).trans (min_le_left _ _)
  have hτ₀F : τ₀ ≤ τF := (min_le_left _ _).trans (min_le_right _ _)
  have hτ₀E : τ₀ ≤ τE := (min_le_right _ _).trans (min_le_left _ _)
  have hτ₀G : τ₀ ≤ τG := (min_le_right _ _).trans (min_le_right _ _)
  let KP := 2*128^3*(2*(1+CF))^2*K^2
  let H := fun r => ((L + 1 : ℕ) : ℝ)^2 * DriftHighPrediction.latticeExpSum r
  let CQ := KP * B * Real.exp (8*a) * (2 * H (q/2) * (1 + H ρ))
  have hKP : 0 ≤ KP := by dsimp only [KP]; positivity
  have hH (r : ℝ) (hr : 0 < r) : 0 ≤ H r :=
    mul_nonneg (sq_nonneg _) (DriftHighPrediction.latticeExpSum_pos hr).le
  have hCQ : 0 ≤ CQ := by
    have h₁ := hH (q/2) (by positivity)
    have h₂ := hH ρ hρ
    dsimp only [CQ]
    positivity
  refine ⟨2*CS*CE + 2*CQ, τ₀, by positivity, hτ₀, hτ₀S.trans_lt hτS₁, ?_⟩
  intro g hgL hg D hφ htr hτ hτle _ hA hQuad M' p hM' hStep
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hMatch z m hm₁ hm₇ I v hv i
  let T₀ : Endpoint D := ⟨V₀, E₀, hE₀⟩
  let T₁ : Endpoint D := ⟨V₁, E₁, hE₁⟩
  let F : Field g d := fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2
  have hτ₁ : D.tests.τ < 1 := (hτle.trans hτ₀S).trans_lt hτS₁
  have hField : FieldControl D.tests.τ F CE (CE*(1+M')) 1 :=
    he g hgL hg D hφ hτ (hτle.trans hτ₀E) hQuad M' p hM' hStep
  have hQ (T : Endpoint D) (hV : T.V ∈ chart (2*D.tests.τ)) :=
    hG g (hgL ▸ hLG') hg D hφ htr hτ (hτle.trans hτ₀G) c hA T.V hV T.E T.frame z
  have hsm (T : Endpoint D) (hV : T.V ∈ chart (2*D.tests.τ)) :
      ContDiffAt ℝ m (lifted T F z) 0 :=
    (lifted_smooth T hField hτ hτ₁ hV z (hQ T hV)).of_le (by simp)
  have hframes := hf g hgL hg D hφ hτ (hτle.trans hτ₀F) hA
    V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hMatch
  have hpairs (b : Bool) :=
    pair_localized T₀ T₁ hCF.le hq.le (min_le_right a rF) hK hτ hτ₁.le
      (by simpa only [htr] using hk hτ hτ₁.le)
      (fun x => ⟨fun hr => ((hframes x).1 hr).2, fun j hj hj₈ J w hw u hu =>
        ((hframes x).2 j hj hj₈ J w hw).2 u hu⟩) z hm₇ I v hv b
  let J := blockLabel g ∘ I
  let P := cutLoss D.tests.τ z I
  let Q := siteWeight ρ z (J i)
  let R := Real.exp (-ρ * ((diameter J : ℝ) + changedDist V₀ V₁ (J i)))
  have hP : 0 ≤ P := zero_le_one.trans (one_le_cutLoss hτ hτ₁.le z I)
  have hQ₀ : 0 ≤ Q := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
  have hR : 0 ≤ R := Real.exp_nonneg _
  have hquad (b : Bool) :
      |iteratedFDeriv ℝ m (quadTerm T₁ b z - quadTerm T₀ b z) 0
          (fun i => direction (I i) (v i))| ≤ CQ * P * Q * R := by
    have hb := quadTerm_bound T₀ T₁ hg hA hB.le hρ (min_le_left a rF) (min_le_right a rF)
      hρq hKP hτ hτ₁.le z I v i b (hpairs b)
    simpa only [CQ, H, P, Q, R, J, q, T₀, T₁, hgL, Function.comp_apply] using hb
  have hspin :=
    hs g hgL hg D hφ htr hτ (hτle.trans hτ₀S) hA F CE (CE*(1+M'))
      hCE.le (by positivity) hField V₀ hV₀ V₁ hV₁ E₀ E₁ hE₀ hE₁ hMatch z m hm₁ hm₇ I v hv i
  have hsp : |conditionalJet (D.spinLift V₁ E₁ F) V₁ z I v -
      conditionalJet (D.spinLift V₀ E₀ F) V₀ z I v| ≤ (2*CS*CE)*(1+M')*P*Q*R :=
    hspin.trans (spin_bound_weaken (min_le_left rS _) hCS.le hCE.le hM'.le
      (V := V₀) (W := V₁) hτ hτ₁.le z I i)
  have hde := jet_decomposition T₀ T₁ hτ hτ₁ z I v (hsm T₀ hV₀) (hsm T₁ hV₁)
  rw [show conditionalJet (D.family V₁ E₁ none) V₁ z I v -
      conditionalJet (D.family V₀ E₀ none) V₀ z I v = _ from hde]
  rw [add_sub_assoc]
  let a₀ := iteratedFDeriv ℝ m (quadTerm T₁ false z - quadTerm T₀ false z) 0
    (fun i => direction (I i) (v i))
  let a₁ := iteratedFDeriv ℝ m (quadTerm T₁ true z - quadTerm T₀ true z) 0
    (fun i => direction (I i) (v i))
  have hab : |a₀-a₁| ≤ |a₀| + |a₁| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a₀ 0 a₁
  have hqb' : |a₀-a₁| ≤ (2*CQ)*P*Q*R :=
    hab.trans ((add_le_add (hquad false) (hquad true)).trans (le_of_eq (by ring)))
  exact merge_bounds (by positivity) hM'.le hP hQ₀ hR hsp hqb'

end SigmaModel
