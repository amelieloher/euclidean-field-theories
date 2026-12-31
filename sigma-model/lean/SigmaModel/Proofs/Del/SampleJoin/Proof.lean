module

public import SigmaModel.Statements.Del.RefinementPieces
public import SigmaModel.Proofs.Del.LocalIncrement.Proof
public import SigmaModel.Proofs.Del.SmoothIncrement.Proof
public import SigmaModel.Proofs.JoinCont.DiskBounds.Bounds
public import SigmaModel.Proofs.Del.SampleJoin.EndpointApproximation
public import SigmaModel.Proofs.Del.SampleJoin.EndpointTransfer
public import SigmaModel.Proofs.Del.SampleJoin.FineThresholds
public import SigmaModel.Proofs.Del.SampleJoin.JoinConstants
public import SigmaModel.Proofs.Del.SampleJoin.FinishTemplate

/-!
# DelSampleJoin

The approximate endpoint fields select a finite continuum template. The two
normalized endpoint arcs, the exact samples of its smooth pieces, and the
rounded and shrunk profile jumps give the required lattice path.
P2:L4476–4519.
-/

public section

namespace SigmaModel

open Compact Del Stiff Set
open DelSampleJoin

theorem DelSampleJoin.proof : DelSampleJoin.Stmt := by
  intro L rules hrules a ha ψ hψ frame hframe eps lstar G heps hl hG
  obtain ⟨hL, hτ, hε, hc, hzero, hcutEnergy⟩ := rules_sampling_bounds hrules
  let b := min rules.t.τ rules.t.ε / 4
  let e := eps / 8
  have he : 0 < e := by positivity
  have hb : 0 < b := div_pos (lt_min hτ hε) (by norm_num)
  obtain ⟨Dmin, hDmin, hD⟩ := choose_profile_controls DelSmoothIncrement.proof hrules hψ hframe
    hb he (show e ≤ eps / 2 by dsimp [e]; linarith)
  refine ⟨Dmin, hDmin, fun D hD' => ?_⟩
  obtain ⟨smin, hsmin, hS⟩ := hD D hD'
  refine ⟨smin, hsmin, fun s hs => ?_⟩
  obtain ⟨controls⟩ := hS s hs
  have hs' : 0 < s := by linarith [controls.scale]
  obtain ⟨_, δ, hδ, hbδ, hτδ, hδs⟩ := choose_path_margin hrules hs'
  obtain ⟨r, _, hr, htemplates⟩ := continuum_templates hψ hl hG he
  have hr' : 1 ≤ r := by linarith
  let rad := pathRadius r
  have hρ : 2 * blendRadius r + 6 + 3 ≤ rad + 1 := by
    unfold rad pathRadius blendRadius
    linarith
  have hrad : lstar + 2 < rad := by
    unfold rad pathRadius blendRadius
    linarith
  have hbuffer : bufferRadius r + 1 ≤ rad := by
    unfold rad bufferRadius pathRadius blendRadius
    linarith
  have hrad₁ : 1 ≤ rad := by linarith
  refine ⟨rad, hrad, fun C_R hCR => ?_⟩
  obtain ⟨C_G, hC_G, hDisk⟩ := JoinContDiskBound.proof
  let G₁ := C_G * G * (2 * blendRadius r + 6) ^ 2
  have hG₁ : 0 ≤ G₁ := by positivity
  obtain ⟨η, C, h₁, hη, hC, hh₁, hbridge⟩ :=
    endpoint_transfer DelLocalIncrement.proof hrules hr' hG₁ hCR.le he hc.le
  obtain ⟨γ, hγ, jmin, hjmin, happ⟩ := endpoint_approximation hL hρ hCR hη
  refine ⟨jmin, hjmin, fun j hj B hB => ?_⟩
  have hrle : r ≤ rad := by unfold rad pathRadius blendRadius; linarith
  obtain ⟨net, hnet, hchains, hcover⟩ :=
    htemplates rad (10000 * (D + 1)) B γ hrle (by linarith [controls.ratio]) hB hγ
  have hchains' (v : EndpointPair rad lstar G B) (hv : v ∈ net) :
      ∃ n : ℕ, JoinContChain ψ (10000 * (D + 1)) (bufferRadius r + 1) (Metric.ball 0 r)
        (max (templateEnergy r v.left) (templateEnergy r v.right) + e) n v.left v.right := by
    obtain ⟨n, _, hn⟩ := hchains v hv (bufferRadius r + 1)
      (by unfold bufferRadius; linarith) hbuffer
    exact ⟨n, hn⟩
  obtain ⟨h₂, b₀, len, hh₂, hb₀, hlen, hT⟩ :=
    uniform_template_net DelSmoothIncrement.proof hrules (by omega) hψ hframe hr hl
      controls hnet hchains'
  obtain ⟨kmin, hkmin, hfine⟩ := fine_thresholds (B := B) (C := C) (C_R := C_R)
    hL hr' (lt_min hh₁ hh₂) hη hb he rules.t.rcut
  refine ⟨len + Real.pi, kmin, by positivity, hkmin, fun k hk => ?_⟩
  obtain ⟨hh, hhSmall, hh₀, hBh, hBpow, hCpow, hChord, hWindow⟩ := hfine k hk
  let H₀ := max (s ^ 2) b₀
  refine ⟨Nat.ceil len + 2, δ, H₀, hδ, le_max_left _ _, fun H hH =>
    ⟨H, le_rfl, ?_⟩⟩
  intro β R hβ hR hsched chain hchain i
  let J : SamplingLevel rules := ⟨H, β, R, hsched, chain, hchain, i⟩
  intro h g o q q' hqEq hq'Eq hqq' hside hch hch' U V hU hV hUd hVd hUB hVB
    hUV hgrad hgrad' hclose P faces
  have hstiff : b₀ ≤ J.stiffness := ((le_max_right _ _).trans hH).trans J.le_stiffness
  let orig : EndpointPair rad lstar G B := ⟨U, V, hU, hV, hUd, hVd, hUB, hVB, hUV⟩
  obtain ⟨v, hv, hnetClose⟩ := hcover orig
  have hUv (x : E2) (hx : x ∈ joinContDisk (rad + 1)) :
      ‖U x - v.left x‖ < γ ∧ ‖fderiv ℝ U x - fderiv ℝ v.left x‖ < γ :=
    ⟨(hnetClose x hx).1, (hnetClose x hx).2.2.1⟩
  have hVv (x : E2) (hx : x ∈ joinContDisk (rad + 1)) :
      ‖V x - v.right x‖ < γ ∧ ‖fderiv ℝ V x - fderiv ℝ v.right x‖ < γ :=
    ⟨(hnetClose x hx).2.1, (hnetClose x hx).2.2.2⟩
  obtain ⟨hleftGrad, hleftRead⟩ := happ j hj J.side h hh hhSmall o q U v.left B hUB
    v.left_deriv hgrad
    (fun x hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (hclose x hx)) hUv
  obtain ⟨hrightGrad, hrightRead⟩ := happ j hj J.side h hh hhSmall o q' V v.right B hVB
    v.right_deriv hgrad'
    (fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (hclose x hx)) hVv
  have hEleft := hDisk rad G hrad₁ hG v.left v.left_regular v.left_density (2 * blendRadius r + 6)
    (by unfold blendRadius; linarith) (by linarith)
  have hEright := hDisk rad G hrad₁ hG v.right v.right_regular v.right_density
    (2 * blendRadius r + 6) (by unfold blendRadius; linarith) (by linarith)
  have hδ' : 0 < 2 * δ := by positivity
  have hguard : 2 * (C_R + 2) * h ^ (9 / 10 : ℝ) + 2 * (2 * δ) ≤ min rules.t.τ rules.t.ε :=
    (add_le_add hChord le_rfl).trans hbδ
  obtain ⟨hnear, harc, hleftChord⟩ :=
    hbridge J hh hhSmall (hh₀.trans (min_le_left _ _)) hCpow hside hWindow hδ' hτδ hguard
      hB.le hBh hBpow q v.left (hqEq.le.trans hcutEnergy) hch v.left_regular v.left_deriv hEleft
      hleftGrad hleftRead
  obtain ⟨hnear', harc', _⟩ :=
    hbridge J hh hhSmall (hh₀.trans (min_le_left _ _)) hCpow hside hWindow hδ' hτδ hguard
      hB.le hBh hBpow q' v.right (hq'Eq.le.trans hcutEnergy) hch' v.right_regular v.right_deriv
      hEright hrightGrad hrightRead
  have hsub : joinContDisk (lstar + 1) ⊆ Metric.ball (0 : E2) r :=
    Metric.closedBall_subset_ball (by linarith)
  have hqq : agreesOff (sampleSupport o r h) q q' :=
    fun x hx => hqq' x (fun hmem => hx ((ball_subset_of_le (Nat.ceil_mono
      (div_le_div_of_nonneg_right (by linarith : lstar + 1 ≤ r) hh.le))) hmem))
  have hfinish := finish_template (c := rules.τzero) he controls.reserve
    (regular_restrict (by linarith) v.left_regular) (regular_restrict (by linarith) v.right_regular)
    (v.exterior.mono (compl_subset_compl.2 hsub)) (hT v hv) k J hnear hnear' harc harc'
    hqq hr' hh hhSmall (hh₀.trans (min_le_right _ _)) hstiff hside hc.le
    (hqEq.le.trans hcutEnergy) hτδ hWindow (hleftChord 1 (by simp)) hδ' hChord hbδ hδs
  let Q := pathBall (R := J.side) o r h
  let facesQ : Finset (Site J.side J.side) :=
    Finset.univ.filter (fun p => testSquare D s p ⊆ Q)
  have hP : Q = P := spacing_path_ball (L := L) (R := J.side) k o r
  let := (rules.schedule H β R).levelNeZero hsched false i
  have hfaceP (p : (rules.schedule H β R).LevelSite false i) :
      p ∈ faces ↔ testSquare D s p ⊆ P := by
    simp only [faces, Finset.mem_filter, Finset.mem_univ, true_and]
  have hfaces : facesQ = faces := by
    ext p
    have hp := hfaceP p
    simp only [facesQ, Finset.mem_filter, Finset.mem_univ, true_and, hP]
    exact hp.symm
  have hresult : BallPath rules.t Q facesQ ((J.chain.laws false).U J.i)
      ψ D s frame eps (2 * δ) ((len + Real.pi) * (1 + k)) (Nat.ceil len + 2) q q' := hfinish
  rw [hfaces, hP] at hresult
  exact hresult

end SigmaModel
