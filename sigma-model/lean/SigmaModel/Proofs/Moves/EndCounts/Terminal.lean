module

public import SigmaModel.Statements.Moves.SupportedCounts
public import SigmaModel.Proofs.Compact.Margins.Distance
public import SigmaModel.Proofs.Moves.Count.Closed.CompactEnergyMoveCount
public import SigmaModel.Proofs.Moves.Retest.GraphDegree
public import SigmaModel.Proofs.Moves.Retest.RetestCount
public import SigmaModel.Proofs.Moves.Running.Proof
public import SigmaModel.Proofs.Moves.EndCounts.Words
public import SigmaModel.Proofs.Moves.EndCounts.EnergySum

/-! # CompactTerminalCounts (P2:L1686–1706, L1762–1767)

A certified move keeps the field in the chart τ/8, so every failure of a supported word
starting with truncated energy at most 3T carries a certificate. The energy count bounds the
failures per centre, `CompactRunningSpin` then bounds the truncated energy along the word
(and along the paths), and the retest charge bounds the attempts per label.
The open input is `CompactPenaltyRegularity`, which makes spins plus penalty a regular energy.
-/

public section

namespace SigmaModel

open Compact MoveEndCounts

namespace CompactTerminalCounts

/-- Changed bonds have chords at most 3τ/32 at both ends, so the chart τ/8 is kept. -/
private theorem chart_of_certificate {R n : ℕ} [NeZero R] {d : Tests} (hτ : 0 < d.τ)
    {U : Config (Site R R) n → ℝ} {k D : ℕ} {c₀ : ℝ} {y : Site R R}
    {q q' : Config (Site R R) n} (h : SpinCertificate d U k D c₀ y q q')
    (hq : q ∈ chart (d.τ / 8)) : q' ∈ chart (d.τ / 8) := by
  obtain ⟨r, _, hout, hch, _⟩ := h
  intro e
  by_cases he : e.1 ∈ ball y r ∨ e.tip ∈ ball y r
  · exact lt_of_le_of_lt (hch e he).2 (by linarith)
  · rw [not_or] at he
    have h₁ : chord q' e = chord q e := by
      unfold chord
      rw [hout e.1 he.1, hout e.tip he.2]
    rw [h₁]
    exact hq e

private theorem chart_start {R n : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    (hsmall : (8 * d.T) ^ (1 / p) < d.τ / 32) {q : Config (Site R R) n}
    (hq : Ecut d.rate q ≤ 3 * d.T) : q ∈ chart (d.τ / 8) := by
  obtain ⟨_, _, _, _, hτ, _, _, hT, _⟩ := hd
  intro e
  have hp : (0 : ℝ) ≤ 1 / p := by norm_num [p]
  have h := (CompactMargins.chord_le_of_Ecut q d.rate hq e).trans
    (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ 3 * d.T)
      (by linarith : 3 * d.T ≤ 8 * d.T) hp)
  exact lt_of_le_of_lt h (hsmall.trans (by linarith))

end CompactTerminalCounts

open CompactTerminalCounts in
theorem CompactTerminalCounts.proof_of (penalty : CompactPenaltyRegularity.Stmt) :
    CompactTerminalCounts.Stmt := by
  intro n hn C c agr hC hc hagr d hd hsmall s₀ kf c₀ hc₀
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hτ1 : d.τ < 1 := hd.2.2.2.2.2.1
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hrate : 0 < min c agr := lt_min hc hagr
  obtain ⟨Cp, hCp, hpen⟩ := penalty n hn d hd (min c agr) hrate
  obtain ⟨N₀, hcount⟩ := CompactEnergyMoveCount.proof n hn (C + Cp) (min c agr) (min c agr)
    d.τ (add_pos hC hCp) hrate hrate hτ hτ1 (max s₀ 1) kf c₀ hc₀
  obtain ⟨Dsw, hrun⟩ := CompactRunningSpin.proof n hn d hd hsmall kf N₀ c₀ hc₀
  refine ⟨Dsw, fun k Λ => ?_⟩
  let N := N₀ * (2 * (4 * k) + 1) ^ 2
  refine ⟨N, 1 + (1 + Λ * (4 * k + 9) ^ 2) * (2 * k + 1) ^ 2 * N, ?_⟩
  intro R _ hR htr U hU hUm rules paths D hD hrules hΛ r hr word hw
  have hG : IsRegularEnergy d.τ (C + Cp) (min c agr) (spinEnergy d U) :=
    (hU.weaken hC.le le_rfl (min_le_left _ _)).fun_add (hpen R hR).1
  have hGm : IncrementMatch true d.τ (C + Cp) (min c agr) (max s₀ 1) (spinEnergy d U)
      (spinEnergy d U) :=
    (hUm.weaken hC.le le_rfl (min_le_right _ _) (le_max_left _ _)).fun_add
      ((hpen R hR).2.weaken hCp.le le_rfl le_rfl (le_max_right _ _))
  -- every supported failure from the chart τ/8 carries a certificate
  have hone : ∀ z : Config (Site R R) n × Config Empty n, z.1 ∈ chart (d.τ / 8) →
      ∀ a : Attempt rules, Supported a z → failureAt a = true →
        ∃ y ∈ (rules a.1).moving,
          SpinCertificate d U kf Dsw c₀ y z.1 (attemptMap a z).1 ∧
          (paths = true → ∀ mark, a.2 = some mark →
            PathRise d z.1 (fun t => ((rules a.1).path mark t z).1)) := by
    intro z hz a hsup hfail
    obtain ⟨j, m⟩ := a
    cases m with
    | none => simp [failureAt] at hfail
    | some mark =>
      have hs : (z, mark) ∈ (rules j).support := hsup
      obtain ⟨_, _, _, hspin, hkind⟩ := hrules j
      obtain ⟨y, hy, hcert, hpath⟩ :=
        hspin z mark hs (fun e => (hz e).trans (by linarith)) (hkind mark)
      refine ⟨y, hy, hcert, fun hp mark' hm => ?_⟩
      obtain rfl := Option.some.inj hm
      exact hpath hp
  have hstart : r.1 ∈ chart (d.τ / 8) := chart_start hd hsmall hr
  have hchart : ∀ j ≤ (word.filter failureAt).length,
      (runState r ((word.filter failureAt).take j)).1 ∈ chart (d.τ / 8) := by
    refine invariant_take (fun z => z.1 ∈ chart (d.τ / 8)) (fun z hz a hsup hfail => ?_)
      hstart (supportedWord_filter hw) (fun a ha => (List.mem_filter.mp ha).2)
    obtain ⟨y, _, hcert, _⟩ := hone z hz a hsup hfail
    exact chart_of_certificate hτ hcert hz
  have hstep : ∀ i : Fin (word.filter failureAt).length,
      ∃ y ∈ (rules (getElem (word.filter failureAt) i.val i.isLt).1).moving,
        SpinCertificate d U kf Dsw c₀ y
          (runState r ((word.filter failureAt).take i.val)).1
          (runState r ((word.filter failureAt).take (i.val + 1))).1 := by
    intro i
    have hsup := supportedWord_filter hw i
    simp only [Fin.getElem_fin] at hsup
    obtain ⟨y, hy, hcert, _⟩ := hone _ (hchart i.val i.isLt.le) _ hsup
      (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    refine ⟨y, hy, ?_⟩
    rw [← List.take_append_getElem i.isLt, runState_append_singleton]
    exact hcert
  choose y hy hcert using hstep
  let q : Fin ((word.filter failureAt).length + 1) → Config (Site R R) n :=
    fun i => (runState r ((word.filter failureAt).take i.val)).1
  have hqcert : ∀ i : Fin (word.filter failureAt).length,
      SpinCertificate d U kf Dsw c₀ (y i) (q i.castSucc) (q i.succ) := hcert
  have hper := hcount R hR (spinEnergy d U) hG hGm (word.filter failureAt).length q y
    (fun i => hchart i.val (Nat.le_of_lt_succ i.isLt)) (fun i => by
      obtain ⟨s, hs, hout, _, hdrop, _⟩ := hqcert i
      exact ⟨hdrop, fun z hz => (hout z fun h => hz (ball_mono _ hs h)).symm⟩)
  have hq0 : q 0 = r.1 := by simp [q, runState]
  have henergy := hrun R hR htr U (word.filter failureAt).length q y
    (hq0 ▸ hr) hqcert hper
  have hstate : ∀ m, Ecut d.rate (runState r (word.take m)).1 ≤ 5 * d.T := by
    intro m
    rw [runState_take_eq]
    exact henergy ⟨((word.take m).filter failureAt).length,
      Nat.lt_succ_of_le ((List.take_prefix m word).filter failureAt).length_le⟩
  have htouch : ∀ o, (word.filter (touches o)).length ≤ N :=
    touches_bound word k N₀ (fun j => (hrules j).2.1) y hy hper
  refine ⟨fun m _ => ?_, htouch, fun hreset j => ?_, fun hp m mark hm t ht0 ht1 => ?_⟩
  · change Ecut d.rate (runState r (word.take m)).1 ≤ 6 * d.T
    exact (hstate m).trans (by linarith)
  · refine (retest_bound CompactRetestCount.proof CompactMoveGraphDegree.proof hR rules k D Λ N
      (fun j => ⟨(hrules j).1, (hrules j).2.1, (hrules j).2.2.1⟩) hΛ word hreset htouch j).trans ?_
    have h1 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
    have h2 : 8 * D + 4 * k + 1 ≤ (4 * k + 9) * D := by nlinarith
    have h3 : 1 + Λ * (8 * D + 4 * k + 1) ^ 2 ≤ (1 + Λ * (4 * k + 9) ^ 2) * D ^ 2 := by
      have h := Nat.mul_le_mul_left Λ (Nat.pow_le_pow_left h2 2)
      rw [mul_pow, ← mul_assoc] at h
      rw [add_mul, one_mul]
      exact Nat.add_le_add h1 h
    calc 1 + (1 + Λ * (8 * D + 4 * k + 1) ^ 2) * (2 * k + 1) ^ 2 * N
        ≤ D ^ 2 + (1 + Λ * (4 * k + 9) ^ 2) * D ^ 2 * (2 * k + 1) ^ 2 * N :=
          Nat.add_le_add h1 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
      _ = (1 + (1 + Λ * (4 * k + 9) ^ 2) * (2 * k + 1) ^ 2 * N) * D ^ 2 := by ring
  · have hsup : Supported (getElem word m.val m.isLt) (runState r (word.take m.val)) := hw m
    have hz : (runState r (word.take m.val)).1 ∈ chart (d.τ / 8) := by
      rw [runState_take_eq]
      exact hchart _ ((List.take_prefix m.val word).filter failureAt).length_le
    simp only [Fin.getElem_fin] at hm ⊢
    have hfail : failureAt (getElem word m.val m.isLt) = true := by
      unfold failureAt
      rw [hm]
      rfl
    obtain ⟨_, _, _, hpath⟩ := hone _ hz _ hsup hfail
    have hrise := hpath hp mark hm t ht0 ht1
    refine ciSup_le fun x => (hrise x).trans ?_
    have h := (CompactMargins.energy_le_Ecut _ d.rate x).trans (hstate m.val)
    linarith

end SigmaModel
