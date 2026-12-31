module

public import SigmaModel.Proofs.Gap.TerminalDensity.Rectangle
public import SigmaModel.Proofs.Gap.TerminalDensity.StepEnergy
public import SigmaModel.Proofs.Gap.TerminalDensity.Weights
public import SigmaModel.Proofs.Hist.LocalAgreement.Closed.HistoryLogIncrement
public import SigmaModel.Proofs.Prob.Path.Proof

/-!
# GapTerminalDensity
Energy comparison on the four incident faces, P2:L6209–6218. The density comparison
uses the bounded history log increment and drops the passes on the affected bonds.
-/

public section

namespace SigmaModel

open Compact Gap Hist Stiff Del Set GapTerminalDensity
open scoped ENNReal NNReal

theorem GapTerminalDensity.proof : GapTerminalDensity.Stmt := by
  classical
  intro n hn a₂ ha₂ d₀ hd₀
  have hn₃ : 3 ≤ n := by omega
  obtain ⟨V, k, _, _, hpaths⟩ := ProbRectSpinPath.proof n (by omega) d₀ (by linarith)
  refine ⟨max d₀ (V : ℝ), max 2 k, le_max_left _ _, le_max_left _ _, ?_⟩
  intro L r hr _ hmesh
  have hK : 0 < r.t.mesh := by omega
  have ht := hr.2.2.2.2.1
  have hCL := hr.2.2.2.2.2.2.1
  have hα := hr.2.2.2.2.2.2.2.2.2.1
  have hmove := hr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hCm, hcDrop, hcPath, _⟩ := hmove
  have hT : 0 < r.t.T := ht.2.2.2.2.2.2.2.1
  obtain ⟨_, _, hlog⟩ := HistoryLogIncrement.proof r.α hα
  obtain ⟨B, c, b₀, hB, hc, hb₀, hlog⟩ :=
    hlog n hn₃ r.Cmove r.Pmove r.cDrop r.cPath r.s₀ hCm hcDrop hcPath
  obtain ⟨F, _, hF⟩ := hpaths r.t.mesh (4 * r.t.mesh) (4 * r.t.mesh) (by omega)
    (by omega) le_rfl (by omega) le_rfl
  refine ⟨b₀, hb₀, ?_⟩
  intro H hH
  have hHpos : 0 < H := by linarith
  let N : ℝ := ↑((4 * r.t.mesh + 1)^2 : ℕ)
  let Ubound := r.Cmove * (H + r.CL)^r.Pmove * N * (V : ℝ)
  let M := (H + r.CL) * Ubound + B * N
  refine ⟨Real.exp M, Real.exp_pos _, ?_⟩
  intro β R hs D hD hmar
  dsimp only
  let s := r.schedule H β R
  let i := Fin.last s.J
  let w := s.sideAt false i
  have : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
  let _ : LinearOrder (Bond (s.sideAt false (Fin.last s.J))) := (D.terminal false).order
  let p := (D.terminal false).data
  obtain ⟨hp, hsm, hstep, hb, hZ⟩ := (hD.1 false).2.2.2
  obtain ⟨hblock, _, hchart, _, _, henergy, _, _⟩ := hstep
  have hclock := hD.2.2.2.1
  have hbl : H ≤ p.b := by
    rw [hb]
    exact hclock.2.2.1 _ le_rfl
  have hbu : p.b ≤ H + r.CL := by
    rw [hb]
    exact hclock.2.2.2.2.2
  have hbp : 0 < p.b := hHpos.trans_le hbl
  have hin := hD.2.2.2.2.2.2.2.2.2
  have hmar' := hmar.2 false
  have hw : 4 * r.t.mesh + 1 < w := by
    have hh := hmar'.1
    change 2000 * (10 * r.t.mesh + r.s₀ + 1) < w at hh
    omega
  have hw₃ : 3 ≤ w := by omega
  refine ⟨finalLaw_eq_withDensity D r.t r.a₂ r.cut, ?_⟩
  intro z q v hq hv hag
  change Config (s.LevelSite false i) s.n at q v
  have chart_of_short (u : Config (s.LevelSite false i) s.n)
      (hu : ∀ e, chord u e ≤ max d₀ (V : ℝ) / r.t.mesh) :
      u ∈ chart r.t.τ ∧ Ecut r.t.rate u < r.t.T := by
    obtain ⟨hc', ht'⟩ := hmar'.2 u hu
    exact ⟨hc', ht'.trans (by linarith)⟩
  have hq' := chart_of_short q fun e => (hq e).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hv' := chart_of_short v fun e => (hv e).trans
    (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpc (u : Config (s.LevelSite false i) s.n) (hu : u ∈ chart r.t.τ) :
      spinState u ∈ p.chart := by
    change spinState u ∈ (D.terminal false).data.chart
    rw [hchart]
    exact hu
  obtain ⟨I, γ, hcard, hγ0, hγ1, hLip, hfix, hshort⟩ :=
    incident_path hK hw F hF z hq hv hag
  have hcard' : (I.card : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast hcard
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : spinState (γ t) ∈ p.chart :=
    hpc _ (chart_of_short _ (hshort t ht)).1
  have hE := terminal_energy_change hin hp.domains.1 hp.energy.2 I γ hγ hLip
    (fun x hx t ht => (hfix x hx t ht).trans (congrFun hγ0 x).symm)
  rw [hγ0, hγ1] at hE
  have hdiff : |p.energy (spinState v) - p.energy (spinState q)| ≤ Ubound := by
    refine hE.trans ?_
    unfold Ubound
    gcongr
  have hagP : p.Agree (Finset.univ \ I) (spinState q) (spinState v) := by
    intro x hx
    cases x with
    | inl x =>
      have hx' : x ∉ I := by
        change (D.terminal false).data.block x ∈ Finset.univ \ I at hx
        simpa only [hblock, id_eq, Finset.mem_sdiff, Finset.mem_univ, true_and] using hx
      exact ((congrFun hγ1 x).symm.trans (hfix x hx' 1 (by simp))).symm
    | inr x => exact x.elim
  have hlog' := hlog w hw₃ (Site w w) Empty (Bond w) p (hH.trans hbl) hp hsm
    hin ∅ MeasurableSet.empty _ (hpc q hq'.1) _ (hpc v hv'.1) I hagP
  have hlogBound :
      |Real.log (p.Z ∅ (spinState v)) - Real.log (p.Z ∅ (spinState q))| ≤ B * N := by
    refine hlog'.trans ?_
    have hexp : Real.exp (-c * p.b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      _ ≤ B * (I.card : ℝ) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have hnorm := (HistoryNormalisation.proof n hn₃ r.Cmove r.Pmove r.cDrop r.cPath
    hCm hcDrop hcPath w hw₃ (Site w w) Empty (Bond w) p hp hsm ∅ MeasurableSet.empty).2.2.2.2.2
  have hpos (u : Config (s.LevelSite false i) s.n) (hu : u ∈ chart r.t.τ) :
      0 < (D.laws false).Zterminal u := by
    rw [hZ]
    exact zero_lt_one.trans_le (hnorm _ (hpc u hu)).2.1
  apply finalDensity_le D r.t r.a₂ r.cut z hq' hv' hag (hpos q hq'.1) (hpos v hv'.1) M
  have heq (u : Config (s.LevelSite false i) s.n) (hu : u ∈ chart r.t.τ) :
      p.energy (spinState u) = (D.laws false).U (Fin.last s.J) u + r.t.V u :=
    henergy _ (hpc u hu)
  rw [hZ, ← heq q hq'.1, ← heq v hv'.1, ← hb]
  have hmul : p.b * (p.energy (spinState v) - p.energy (spinState q)) ≤
      (H + r.CL) * Ubound := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiff) hbp.le).trans ?_
    exact mul_le_mul_of_nonneg_right hbu (by positivity)
  unfold M
  dsimp only
  linarith only [hmul, (abs_le.mp hlogBound).1]

end SigmaModel
