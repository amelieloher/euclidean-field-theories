module

public import SigmaModel.Proofs.Del.SampleJoin.MoveProfileFamily
public import SigmaModel.Proofs.Del.SampleJoin.FamilyInstances
public import SigmaModel.Proofs.Del.SampleJoin.PhysicalProfile

/-!
# Transferring the cutoff and centre move for DelSampleJoin

A uniform compact family permits choosing the rounded face after the mesh
is known. Its energy increment is bounded by the tail cost of the target
cutoff plus the D4 error, P2:L4509–4511.
-/

public section

namespace SigmaModel.DelSampleJoin

open Compact Del Set

@[expose] def MoveRule {L : ℕ} (rules : Rules 3 L) (ψ : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ {D D' t r : ℝ}, 1 ≤ D → D ≤ D' → 0 < t → 1 ≤ r →
      ∀ (A : E2 ≃ₗᵢ[ℝ] E2) (O : Amb 3 ≃ₗᵢ[ℝ] Amb 3) (z : E2),
      ∀ {anchor flat round : JoinContField},
      JoinContRegular (bufferRadius r + 1) flat →
      JoinContRegular (bufferRadius r + 1) round →
      EqOn flat anchor (Metric.ball (0 : E2) r)ᶜ →
      Metric.closedBall z (3 * D' * t) ⊆ Metric.ball 0 r →
      (∀ x ∈ Metric.closedBall z (3 * D' * t),
        flat x = O (EuclideanSpace.single 2 1) ∧
          round x = O (insertionProfile ψ (D' * t) t A.toContinuousLinearEquiv (x - z))) →
      EqOn flat round (Metric.closedBall z (3 * D' * t))ᶜ →
      joinContEnergy flat (joinContDisk (bufferRadius r + 1)) + 4 * Real.pi ≤
        joinContEnergy round (joinContDisk (bufferRadius r + 1)) →
      ∀ e > (0 : ℝ), ∃ h₀ b₀ B len : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧ 1 ≤ B ∧ 0 < len ∧
        ∀ (J : SamplingLevel rules) {o : Site J.side J.side} {h δ : ℝ},
        ∀ W : PatchWindow rules.t o r h δ, W.anchor = anchor →
        h ≤ h₀ → b₀ ≤ J.stiffness → 0 < δ → B * h + 2 * δ ≤ min rules.t.τ rules.t.ε →
        ∀ z' ∈ Metric.closedBall z (D' * t / 2),
        let moved := flatPatch flat (fun x => O (insertionProfile ψ (D * t) t
          A.toContinuousLinearEquiv (x - z'))) (O (EuclideanSpace.single 2 1))
        JoinContRegular (bufferRadius r) moved ∧ EqOn moved anchor (Metric.ball (0 : E2) r)ᶜ ∧
        compactArc rules.t (pathBall o r h) J.energy
          (J.energy (W.sample round) + (C / D ^ 2 + e)) δ len (W.sample round) (W.sample moved)

theorem move_transfer (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {rules : Rules 3 L} (hrules : rules.Valid) {ψ : ℝ → ℝ}
    (hψ : InsertionCutoff ψ) :
    ∃ C > (0 : ℝ), MoveRule rules ψ C := by
  obtain ⟨C, hC, hmove⟩ := profile_move_homotopy hψ
  refine ⟨C, hC, fun {D D' t r} hD hDD ht hr A O z {anchor flat round}
    hf hrnd hext hdisc hform hfr hE e he => ?_⟩
  let R := bufferRadius r
  let Z := Metric.closedBall z (D' * t / 2)
  let I := Icc (0 : ℝ) 1 ×ˢ Z
  let v (p : ℝ × E2) := profileMove ψ D D' t A O z p.2 flat p.1
  have hrnd' := joinContInsertion_eq_flatPatch hψ (hD.trans hDD) ht A O hform hfr
  have hρ : 3 * (D' * t) = 3 * D' * t := by ring
  have hdisc' : Metric.closedBall z (3 * (D' * t)) ⊆ Metric.ball 0 r := hρ ▸ hdisc
  have hhom (b : E2) (hb : b ∈ Z) :=
    hmove hD hDD ht A O (z := z) (z' := b)
      (by simpa only [Z, Metric.mem_closedBall, dist_eq_norm] using hb)
      (R := R) hdisc' hf (fun x hx => (hform x (hρ ▸ Metric.ball_subset_closedBall hx)).1)
  have h0 (b : E2) (hb : b ∈ Z) : v (0, b) = round := (hhom b hb).1.trans hrnd'.symm
  have hernd : EqOn round anchor (Metric.ball (0 : E2) r)ᶜ :=
    (hfr.symm.mono (compl_subset_compl.2 hdisc)).trans hext
  have hF' (p : ℝ × E2) (hp : p ∈ I) :=
    (homotopy_sample_family (r := r) le_rfl (hhom p.2 hp.2)
      (by simpa only [hrnd'] using hernd)).regular p.1 hp.1
  have hforeign (p : ℝ × E2) (hp : p ∈ I) : EqOn (v p) anchor (Metric.ball (0 : E2) r)ᶜ :=
    (((hhom p.2 hp.2).2.2.1 p.1 hp.1).2.1.trans (by simpa only [hrnd'] using hernd))
  obtain ⟨hder, K, hK, hspeed⟩ := profileMove_uniform hψ hD hDD ht A O z hf
  have F : ContinuumSampleFamily I r anchor v := ⟨isCompact_Icc.prod (isCompact_closedBall _ _),
    hF', hforeign, hder.mono (prod_mono_right (Metric.closedBall_subset_closedBall (by linarith)))⟩
  obtain ⟨h₀, b₀, B, hh₀, hb₀, hB, hincr⟩ := sampleFamily_uniform increment hrules hr F he
  refine ⟨h₀, b₀, B, Real.pi / 2 * (K + 1), hh₀, hb₀, hB, by positivity, ?_⟩
  intro J o h δ W hanchor hh hb hδ hguard b hZ moved
  obtain ⟨hm, hdiff⟩ := hincr J W hanchor hh hb hδ hguard
  have hb₀ : (0, b) ∈ I := ⟨by simp, hZ⟩
  have hb₁ : (1, b) ∈ I := ⟨by simp, hZ⟩
  have h1 : v (1, b) = moved := (hhom b hZ).2.1
  have hreg₁ := F.regular _ hb₁
  have hext₁ := F.exterior _ hb₁
  rw [h1] at hreg₁ hext₁
  refine ⟨hreg₁, hext₁, ?_⟩
  have hle : r ≤ R := by unfold R bufferRadius; linarith
  have hdiffR := paired_energy_extension hle (by linarith : R ≤ R + 1) hf hrnd
    (hfr.symm.mono (compl_subset_compl.2 (hdisc.trans Metric.ball_subset_closedBall)))
  have hF'' : ContinuumSampleFamily (Icc 0 1) r W.anchor (fun u => v (u, b)) := by
    rw [hanchor]
    exact homotopy_sample_family le_rfl (hhom b hZ) (by simpa only [hrnd'] using hernd)
  have hArc := W.compactArc_of_sampledFamily hK hF''
    (E := J.energy) (height := J.energy (W.sample round) + (C / D ^ 2 + e)) ?_ ?_
  · simpa only [h0 b hZ, h1] using hArc
  · intro u hu
    have hui : (u, b) ∈ I := ⟨hu, hZ⟩
    refine ⟨(hm _ hui).1, ?_⟩
    have hd := (abs_le.mp (hdiff _ hb₀ _ hui)).2
    rw [h0 b hZ] at hd
    have hcap := ((hhom b hZ).2.2.1 u hu).2.2
    change joinContEnergy (v (u, b)) (joinContDisk R) ≤ _ at hcap
    linarith only [hE, hdiffR, hcap, hd]
  · intro u hu w hw x hx
    exact hspeed b hZ u hu w hw x (Metric.closedBall_subset_closedBall (by linarith) hx)

end SigmaModel.DelSampleJoin

