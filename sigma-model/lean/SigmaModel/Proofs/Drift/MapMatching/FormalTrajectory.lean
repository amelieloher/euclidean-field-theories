module

public import SigmaModel.Statements.Drift.FormalJets
import SigmaModel.Proofs.Drift.MapMatching.Match
import SigmaModel.Proofs.Drift.MapMatching.TrajectoryTools
import SigmaModel.Proofs.Drift.MapMatching.Upgrade
import SigmaModel.Proofs.Drift.MapMatching.OutputRate
import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Drift.MapRegularity.TensorLineInputs
import SigmaModel.Proofs.Drift.PlaneMap.Closed.DriftPlaneMap

/-!
# Construction of the matched trajectory, L2283–L2308 and L2410–L2416

Identify finite formal jets at any common positive rate, then propagate
the prescribed localization rate using the plane map's output bounds.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapMatching

private theorem tower_axis {𝒯 : FormalTower} {𝒞 : StepClass}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    (hreg : 𝒯.IsRegular 𝒞 κ C ε) (hsym : 𝒯.sym = Finset.univ) (i : ℕ) :
    ∀ x, κ i (swapAxes x) = κ i x := by
  rcases (hreg.adapted i).symm with h | h
  · exact False.elim ((by decide : turnCodes ≠ Finset.univ) (h.symm.trans hsym))
  · exact h.2.2.1

/-- Matching uses the finite comparison at the smaller of the rates carried
by the input and output energies. -/
theorem formal_step_match (hFold : DriftFormalFoldedJets.Stmt)
    (hTorus : DriftFormalTorusMatch.Stmt) {d L : ℕ} [NeZero L] {φ : ℝ → ℝ}
    (hd : 2 ≤ d) (hφ : IsBump φ) (hL : 8 ≤ L) (hDy : IsDyadic L)
    {𝒞 : StepClass} {𝒯 : FormalTower}
    {κ : ℕ → Lattice → ℝ} {C : ℕ → Lattice → Lattice → ℝ} {ε : ℕ → EdgeCoef}
    {σ : ℕ → ℕ → ℝ} {K h : ℝ} (hh : 0 < h) (hhF : h < 𝒞.F.rate/4)
    (hn : 𝒯.n = d+1) (hg : 𝒯.grid = fun _ => ordinaryGrid φ L)
    (hsym : 𝒯.sym = Finset.univ) (hreg : 𝒯.IsRegular 𝒞 κ C ε)
    (hcoef : ∀ i, CoefBound (𝒯.poly i) σ K) (hrate : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (i : ℕ) (T T' : DriftSeries d Lattice) (M : ℝ → DriftTensors d Lattice)
    (hK : T.K 0 = convKer (κ i)) (hT : IsDriftJetLocal h T) (hT' : IsDriftJetLocal h T')
    (hE : IsDriftEnergyJet 𝒯.sym (κ i) (𝒯.poly i) T)
    (hE' : IsDriftEnergyJet 𝒯.sym (κ (i+1)) (𝒯.poly (i+1)) T')
    (hM : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L (T.eval t) t (M t)) :
    DriftMapMatches M T' (𝒯.α i) (𝒯.ζ i) := by
  obtain ⟨A,c,hA,hc,hcompare⟩ := hTorus d hd φ hφ L hL hDy 𝒞 h hh σ K hrate
  apply DriftMapMatch.proof d hd φ hφ L hL 𝒞.F h A c hh hhF hA.le hc T T' M
    (κ i) (𝒯.α i) (𝒯.ζ i) (hreg.adapted i).regular.form hK hT hT' hM
  intro s _ hs m hm P j hj
  have hfold := hFold d hd φ hφ L hL hDy 𝒞 h hh 𝒯 κ C ε σ K hn hg hsym hreg
    hcoef i T hT hE s hs m hm j hj
  have hc' := hcompare 𝒯 κ C ε hn hg hsym hreg hcoef i T' hT' hE' s hs m hm j hj
  simpa only [hfold] using hc'

/-- The algebraic data read from one localized unmasked energy. -/
structure EnergyData {d : ℕ} (κ : Lattice → ℝ) (a : PolyCoef) (T : DriftSeries d Lattice) :
    Prop where
  jet : IsDriftEnergyJet Finset.univ κ a T
  lead : T.K 0 = convKer κ
  affine0 : driftAffine (T.K 0 0) = 1
  affine1 : driftAffine (T.K 1 0) = 0
  affine2 : driftAffine (T.K 2 0) = 0
  isoF : ∀ j, IsDriftIsotropic (T.F j)
  isoG : IsDriftIsotropic T.G

theorem formal_trajectory_of_local_energies (hFold : DriftFormalFoldedJets.Stmt)
    (hTorus : DriftFormalTorusMatch.Stmt) (d : ℕ) (hd : 2 ≤ d) (φ : ℝ → ℝ) (hφ : IsBump φ)
    (𝒞 : StepClass) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ) (C : ℕ → Lattice → Lattice → ℝ)
        (ε : ℕ → EdgeCoef) (σ : ℕ → ℕ → ℝ) (K : ℝ),
        𝒯.n = d+1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
        𝒯.IsRegular 𝒞 κ C ε → (∀ i, CoefBound (𝒯.poly i) σ K) →
        ∀ T : ℕ → DriftSeries d Lattice,
          (∀ i, EnergyData (κ i) (𝒯.poly i) (T i)) →
          IsDriftJetLocal h (T 0) →
          (∃ h' : ℝ, 0 < h' ∧ h' ≤ h ∧ (∀ p ∈ polyOrders, 2*h' ≤ σ p.1 p.2) ∧
            ∀ i, IsDriftJetLocal h' (T i)) →
          ∃ M : ℕ → ℝ → DriftTensors d Lattice,
            (∀ i, IsDriftJetLocal h (T i)) ∧
            IsDriftMapTrajectory φ L κ 𝒯.poly T M 𝒯.α 𝒯.ζ := by
  obtain ⟨a,h₁,ha,hh₁,hF₁,hout⟩ := output_rate d φ hφ 𝒞.F
  obtain ⟨b,h₂,hb,hh₂,hF₂,hplane⟩ := DriftPlaneMap.proof φ hφ 𝒞.F d hd
  let h₀ := min (a/4) (min h₁ h₂)
  have hh₀ : 0 < h₀ := lt_min (by positivity) (lt_min hh₁ hh₂)
  refine ⟨h₀,hh₀,fun h hh hsmall => ?_⟩
  have hsmall' := hsmall.trans (min_le_right _ _)
  have hha : 2*h < a := by linarith [hsmall.trans (min_le_left _ _)]
  have hhF : h < 𝒞.F.rate/4 := (hsmall'.trans (min_le_left _ _)).trans_lt hF₁
  obtain ⟨L₁,hout⟩ := hout h hh (hsmall'.trans (min_le_left _ _))
  obtain ⟨ρ,hρ,L₂,hplane⟩ := hplane h hh (hsmall'.trans (min_le_right _ _))
  refine ⟨max 8 (max L₁ L₂), ?_⟩
  intro L _ hL hDy 𝒯 κ C ε σ K hn hg hsym hreg hcoef T hData hInit hlocal
  have hL8 := (le_max_left 8 _).trans hL
  have hL' := (le_max_right 8 _).trans hL
  have hL₁ := (le_max_left L₁ L₂).trans hL'
  have hL₂ := (le_max_right L₁ L₂).trans hL'
  obtain ⟨h',hh',hh'h,hrate,hraw⟩ := hlocal
  have hmap (k : Lattice → ℝ) (A : DriftTensors d Lattice) (t : ℝ)
      (hk : IsDriftScalar 𝒞.F h ρ k) (hK : A.K = convKer k)
      (hF : IsDriftTensor h A.F) (hG : IsDriftTensor h A.G)
      (hiF : IsDriftIsotropic A.F) (hiG : IsDriftIsotropic A.G) :
      ∃ M : DriftTensors d Lattice, IsDriftPlaneMap φ L A t M ∧
        IsDriftIsotropic M.F ∧ IsDriftIsotropic M.G := by
    obtain ⟨M, hM, _, _, hiF', hiG', _⟩ := hplane L hL₂ hDy k A t hk hK hF hG hiF hiG
    exact ⟨M, hM, hiF', hiG'⟩
  have hstep (i : ℕ) (hi : IsDriftJetLocal h (T i)) :
      ∃ M : ℝ → DriftTensors d Lattice,
        (∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ → IsDriftPlaneMap φ L ((T i).eval t) t (M t)) ∧
        DriftMapMatches M (T (i+1)) (𝒯.α i) (𝒯.ζ i) ∧ IsDriftJetLocal h (T (i+1)) := by
    obtain ⟨M,δ,hδ,hM⟩ := plane_path hh hρ hmap (hreg.adapted i).regular.form (T i)
      (hData i).lead hi (hData i).isoF (hData i).isoG
    have hMg : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| < δ →
        IsDriftPlaneMap φ L ((T i).eval t) t (M t) :=
      ⟨δ,hδ,fun t ht => (hM t ht).1⟩
    have hmatch := formal_step_match hFold hTorus hd hφ hL8 hDy hh'
      (hh'h.trans_lt hhF) hn hg hsym hreg hcoef hrate i (T i) (T (i+1)) M
      (hData i).lead (hraw i) (hraw (i+1))
      (by simpa only [hsym] using (hData i).jet)
      (by simpa only [hsym] using (hData (i+1)).jet) hMg
    obtain ⟨J,hJ,hbound⟩ := hout L hL₁ (T i) M (κ i) (hreg.adapted i).regular.form
      (hData i).lead hi hMg
    exact ⟨M,hMg,hmatch,upgrade_matched_local (by omega) hh hha hJ (hraw (i+1)) hmatch hbound⟩
  have hLoc (i : ℕ) : IsDriftJetLocal h (T i) := by
    induction i with
    | zero => exact hInit
    | succ i ih => exact (hstep i ih).choose_spec.2.2
  choose M hM using fun i => hstep i (hLoc i)
  refine ⟨M,hLoc,fun i => ?_⟩
  exact ⟨(hData i).jet,(hData i).lead,(hData i).affine0,(hData i).affine1,
    (hData i).affine2,(hM i).1,(hM i).2.1,⟨σ,K,hcoef i⟩,tower_axis hreg hsym i⟩

end SigmaModel.DriftMapMatching
