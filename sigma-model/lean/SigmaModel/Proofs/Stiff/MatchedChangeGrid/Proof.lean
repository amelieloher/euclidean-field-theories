module

public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.DiskGradient
public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.EnergyBounds
public import SigmaModel.Proofs.Stiff.MatchedChangeGrid.Oscillation
public import SigmaModel.Proofs.Stiff.GluedFineMatch.Proof
public import SigmaModel.Proofs.Stiff.GluedGeometry.Proof
public import SigmaModel.Proofs.Stiff.DiskFieldMatch.Proof

/-!
# `MatchedChangeGrid`, P2:L2834–2838 and L2845–2855
At a fixed endpoint, the grid difference has uniformly bounded first derivatives.
Near the changed set, singleton agreement and two Taylor expansions give the
exponential bound with inverse disk radius.
-/

public section

namespace SigmaModel

open Compact Stiff GluedCovariance CentreDiskExtension

namespace MatchedChangeGrid

private theorem radii_mono {tests : Tests} {τ σ τ' σ' : ℝ}
    (h : ConditionalRadii tests τ σ) (hτ : τ ≤ τ') (hσ : σ ≤ σ') :
    ConditionalRadii tests τ' σ' :=
  ⟨h.1, h.2.1.trans hτ, h.2.2.1,
    h.2.2.2.1.trans (mul_le_mul_of_nonneg_right hσ h.1.le), h.2.2.2.2⟩

private theorem fixedFrame {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) {fr : Amb (d+1) → Amb d → Amb (d+1)} (hfr : IsSpinFrame fr) :
    Stiff.IsFrame (fun x => (D.centres V x : Amb (d+1))) (fun x => fr (D.centres V x)) :=
  fun x => ⟨norm_eq_of_mem_sphere (D.centres V x), hfr _ (norm_eq_of_mem_sphere _)⟩

end MatchedChangeGrid

open MatchedChangeGrid in
/-- The fixed-endpoint grid derivative bound (P2:L2834–2838, L2845–2855). -/
theorem MatchedChangeGrid.proof : MatchedChangeGrid.Stmt := by
  intro d hd φ hφ c B a vh hc hB ha hvh trunc
  let rate := min 1 vh / 16
  have hr : 0 < rate := div_pos (lt_min one_pos hvh) (by norm_num)
  have hr₁ : rate ≤ 1/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hr₂ : rate ≤ vh/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  refine ⟨rate, hr, fun η csp hη _ hcsp => ?_⟩
  obtain ⟨L₁, hL₁, hfield⟩ := DiskFieldMatch.proof d hd φ hφ c B a vh hc hB ha hvh trunc
    η csp hη hcsp
  obtain ⟨L₂, _, hjet⟩ := uniform_diskBase_bounds d hd B a vh hB ha hvh csp hcsp
  refine ⟨max L₁ L₂, hL₁.trans_le (le_max_left _ _), ?_⟩
  intro L hL h8 M M' p Cc ac hM hM' hp hCc hac
  have hLbig : 1000000 < L := hL₁.trans_le ((le_max_left _ _).trans hL)
  have h8c : 8 ≤ (L : ℝ)*csp :=
    h8.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
  have h8η : 8 ≤ (L : ℝ)*η :=
    h8.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
  obtain ⟨τ₁, σ₁, hτ₁, hσ₁, hσ₁', hfield⟩ :=
    hfield L ((le_max_left _ _).trans hL) h8 M M' p Cc ac hM hM' hp hCc hac
  obtain ⟨τ₂, K, hτ₂, hK, hjet⟩ :=
    hjet L ((le_max_right _ _).trans hL) h8c M M' p Cc ac hM hM' hCc hac
  let τ₀ := min 1 (min τ₁ τ₂)
  let σ₀ := min σ₁ (1/128)
  let CL := 4+4*K
  refine ⟨τ₀, σ₀, CL, lt_min one_pos (lt_min hτ₁ hτ₂), lt_min hσ₁ (by norm_num),
    (min_le_left _ _).trans_lt hσ₁', by dsimp [CL]; positivity, ?_⟩
  intro tests htests hrad j Ader Ch ch hCh hch
  have hrad₁ : ConditionalRadii tests τ₁ σ₁ :=
    radii_mono hrad ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _)
  have hrad₂ : ConditionalRadii tests τ₂ (1/128) :=
    radii_mono hrad ((min_le_right _ _).trans (min_le_right _ _)) (min_le_right _ _)
  refine ⟨max 1 (Real.log Ch / ch), le_max_left _ _, ?_⟩
  intro g g' D D' s₀ same hb hs₀ hpair A A' s m hA hss₀ hsame P hP i i' hglue
    fr hfr V V' hV
  have hfields := hfield tests htests hrad₁ j Ader Ch ch hCh hch g g' D D' s₀ same
    hs₀ hpair A A' s m hA hss₀ hsame P hP i i' hglue fr hfr V V' hV
  have ⟨hgL, hg'L, _, _, _, ht, ht', _, _, hb', hin, hin', hsame', hcross, _, _, _⟩ := hpair
  have hs : 16 ≤ s := by omega
  have ⟨_, _, hlift, _, _, hnear⟩ := GluedGeometry.proof g g' hin.1 hin'.1 (hgL.trans hg'L.symm)
    A A' s j m hA (by omega) (fun h => hsame' (hsame ▸ h))
    (fun h => ⟨(hcross (hsame ▸ h)).1, (hcross (hsame ▸ h)).2.1⟩) P hP i i' hglue
  let tstep := Real.exp (-2*rate*s)
  have hstep : 0 < tstep := Real.exp_pos _
  have hstep' : tstep ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg s))
  have hstep2 : tstep^2 = Real.exp (-4*rate*s) := by
    dsimp [tstep]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hσsm : tests.σ ≤ 1/8 := by
    have hτ1 : tests.τ ≤ 1 := hrad.2.1.trans (min_le_left _ _)
    linarith [hrad₂.2.2.2.1]
  intro G z hz t x
  have hz₁ : V t ∈ chart (2*tests.τ) := fun e =>
    ((hV.1 t).1 e).trans_le (by linarith [hrad.1])
  have hz₂ : V' t ∈ chart (2*tests.τ) := fun e =>
    ((hV.1 t).2.1 e).trans_le (by linarith [hrad.1])
  have hj := hjet tests hrad₂ j Ader Ch ch hCh hch g D c hgL ht hb hin
    (V t) hz₁ _ (fixedFrame D (V t) hfr) (Glued P) i
  have hj' := hjet tests hrad₂ j Ader Ch ch hCh hch g' D' c hg'L ht' (hb' ▸ hb) hin'
    (V' t) hz₂ _ (fixedFrame D' (V' t) hfr) (Glued P) i'
  let F := fun w => diskBase D' (V' t) (fun x => fr (D'.centres (V' t) x)) i' w -
    diskBase D (V t) (fun x => fr (D.centres (V t) x)) i w
  have hsm (w : EuclidCoords (Glued P) d) (hw : w ∈ diskDomain tests.σ) :
      ContDiffAt ℝ 2 F w := (hj' w hw).1.sub (hj w hw).1
  change ‖euclidSite (euclidGrad F z) x‖ ≤ CL ∧
    ((∃ y ∈ gluedChange P j, 20*(gluedGraph P).dist x y ≤ L*s) →
      ‖euclidSite (euclidGrad F z) x‖ ≤ CL*(1+tests.σ⁻¹)*tstep)
  refine ⟨norm_siteGrad_le (fun v hv => ?_), fun hn => ?_⟩
  · simp only [F]
    rw [fderiv_fun_sub ((hj' z hz).1.differentiableAt (by norm_num))
      ((hj z hz).1.differentiableAt (by norm_num)), sub_apply]
    refine (abs_sub _ _).trans ((add_le_add ((hj' z hz).2 x v v hv hv).1
      ((hj z hz).2 x v v hv hv).1).trans ?_)
    dsimp [CL]
    linarith
  · obtain ⟨u, hu, hi⟩ := hnear x (by simpa only [hgL] using hn)
    let hu₁ := neighbourhood_mono (show s/4 ≤ s by omega) hu
    let u' := (P.fine ⟨u, hu₁⟩).val
    have hi' : i u = i' u' :=
      (hlift ⟨u, hu₁⟩ (neighbourhood_mono (show s/4 ≤ 3*s/4 by omega) hu)).symm
    have hCL : CL = 4+2*(2*K) := by dsimp [CL]; ring
    rw [hCL]
    refine disk_gradient_of_oscillation hrad.2.2.1 hσsm hstep hstep' (by positivity : 0 ≤ 2*K)
      x hz hsm (fun w hw v hv => ?_) (fun w hw hoff => ?_)
    · simp only [F]
      rw [hess_sub (hj' w hw).1 (hj w hw).1]
      exact (abs_sub _ _).trans ((add_le_add ((hj' w hw).2 x v v hv hv).2
        ((hj w hw).2 x v v hv hv).2).trans_eq (by ring))
    · let zs : Bool → EuclidCoords (Glued P) d := fun b => if b then w else z
      have hsZ (b : Bool) : zs b ∈ diskDomain tests.σ := by cases b <;> assumption
      choose q q' hq ha hleft hright using fun b => hfields (zs b) (hsZ b)
      rw [hstep2]
      exact fiber_oscillation GluedFineMatch.proof hpair hP hsame hrad.1 hη hvh hr₁ hr₂ h8η
        hLbig hs hss₀ hb hCh hch (hV.1 t) u hu (fun _ => rfl) hi' zs
        (fun y hy => hoff y (hi ▸ hy)) (fun b => q b t) (fun b => q' b t)
        (fun b => hq b t) (fun b v hv => (ha b t v hv).2)

end SigmaModel

