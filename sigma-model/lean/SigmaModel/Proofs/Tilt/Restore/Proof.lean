module

public import SigmaModel.Statements.Tilt.Assembly
public import SigmaModel.Proofs.Cal.ForwardStage.ReferenceJoint
public import SigmaModel.Proofs.Cal.SamplingLaw.Proof
public import SigmaModel.Proofs.Tilt.Restore.Average

/-!
# TiltTerminalRestore (P2:L5761–5767)
A tilt of the vertex law lifts to the reference experiment at the same entropy, and the spin
local law applies to it on the spin square of side `K h`. The vertex windows deep inside the
vertex square are compared through the restored vertex kernels, whose mean error is bounded by
conditional Pinsker on colour classes; the at most `4(u+10)h` other windows contribute nothing in
the limit.
-/

public section

open SigmaModel.Tilt SigmaModel.Compact MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace SigmaModel

open TiltTerminalRestore

theorem TiltTerminalRestore.proof : TiltTerminalRestore.Stmt := by
  classical
  intro r hr H hH hSpin u δ hδ
  have hmesh2 : 2 ≤ r.t.mesh := hr.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hK0 : 0 < r.t.mesh := by omega
  set δ' : ℝ := δ / (3 * (r.t.mesh : ℝ) ^ 2) with hδ'def
  have hδ' : 0 < δ' := by positivity
  obtain ⟨h₁, β₀, ε', hh₁, hβ₀, hε', hlaw⟩ := hSpin (r.t.mesh * (u + 8)) δ' hδ'
  set N : ℕ := (2 * (2 * u) + 1) ^ 2 + 1 with hNdef
  have hN : (0 : ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  set ε : ℝ := min ε' (2 * (δ / 3) ^ 2 / N) with hεdef
  have hε : 0 < ε := lt_min hε' (by positivity)
  refine ⟨max h₁ ⌈12 * ((u + 10 : ℕ) : ℝ) / δ⌉₊, β₀, ε, lt_max_of_lt_left hh₁, hβ₀, hε, ?_⟩
  intro s hs D hsH hβ E hE hsupport _ o h hh hw μ _ hkl
  -- the data of the experiment
  have hCI := hE.1
  have hmesh : s.mesh = r.t.mesh := hCI.2.2.1
  have : NeZero (s.sideAt true (Fin.last s.J : Fin (s.J+1))) :=
    s.levelNeZero hs true (Fin.last s.J)
  have hn : 3 ≤ s.n := hCI.1 ▸ hr.1
  have hleg : 3 ≤ s.sideAt true (Fin.last s.J : Fin (s.J+1)) / s.mesh := by
    rw [hmesh]
    exact hCI.2.2.2.2.2.1 true s.J le_rfl
  have ha : 8 ≤ r.a₂ := hr.2.2.2.2.2.2.2.2.2.2.2.1.le
  obtain ⟨cK, hcK, hPieces⟩ := hE.2.2.1
  have hsamp := CalSamplingLaw.proof s.n hn s.mesh
    (s.sideAt true (Fin.last s.J : Fin (s.J+1))) (hmesh ▸ hmesh2) hleg r.a₂ r.cut ha cK hcK
    E.samplers hPieces (fun _ => 0) measurable_const ⟨0, by simp⟩
  have hF : Measurable (Cal.output (K := s.mesh) E.samplers :
      Cal.VArray s true (Fin.last s.J) → _) := hsamp.1
  have hV := hE.2.2.2.2.2.2.2.1 (Fin.last s.J)
  have hP : IsProbabilityMeasure E.P := hE.2.2.2.1.1
  have := hE.2.2.2.1.2.2.2.2.2.1 (Fin.last s.J)
  have := hE.2.2.2.1.2.2.2.2.2.2.2.1 (Fin.last s.J)
  have := fun y => hE.2.2.2.1.2.2.2.2.2.2.2.2.1 (Fin.last s.J) y
  set ρ := Cal.vertexLaw (K := s.mesh) E.samplers (E.W r.t (Fin.last s.J)) r.a₂ r.cut with hρdef
  have hω : E.P.map Cal.Run.ω = ρ := by
    have h1 := congrArg Measure.snd (CalForwardStage.reference_terminal_forward hE)
    rw [Measure.snd_compProd,
      Measure.snd_map_prodMk (CalForwardStage.measurable_v (Fin.last s.J))] at h1
    · rw [h1, hE.2.2.2.2.2.1.2.1 (Fin.last s.J)]
      exact hV.1
    · exact CalForwardStage.measurable_ω
  have hρ : IsProbabilityMeasure ρ := hω ▸
    (Measure.isProbabilityMeasure_map_iff CalForwardStage.measurable_ω.aemeasurable).2
      inferInstance
  -- the lift of the tilt
  have hac : μ ≪ ρ := by
    by_contra hcon
    rw [klDiv_of_not_ac hcon, top_le_iff] at hkl
    exact ENNReal.ofReal_ne_top hkl
  obtain ⟨T, hT, hTμ, hTkl⟩ := exists_lift_klDiv E.P CalForwardStage.measurable_ω μ
    (hω.symm ▸ hac)
  rw [hω] at hTkl
  -- the spin law
  have hhh₁ : h₁ ≤ h := (le_max_left _ _).trans hh
  have hh0 : 0 < h := hh₁.trans_le hhh₁
  have hKh : h ≤ s.mesh * h := Nat.le_mul_of_pos_left _ (hmesh ▸ hK0)
  have hwidth : 2 * (s.mesh * h) ≤ s.sideAt true s.J := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left s.mesh hw).trans (Nat.mul_div_le _ _)
  have hklT : klDiv T E.P ≤ ENNReal.ofReal (ε' * ((s.mesh * h : ℕ) : ℝ) ^ 2) := by
    rw [hTkl]
    refine hkl.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (min_le_left _ _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hKh) 2) (by positivity) hε'.le
  have hspin := hlaw s hs D hsH hβ (Nat.zero_le _) E hE hsupport
    (Cal.spinSite (s.sideAt true (Fin.last s.J : Fin (s.J+1))) s.mesh o) (s.mesh * h)
    (hhh₁.trans hKh) hwidth T hklT
  have hmapT : T.map (fun z : Cal.Run s true => Cal.output (K := s.mesh) E.samplers z.ω) =
      μ.map (Cal.output (K := s.mesh) E.samplers) := by
    rw [← hTμ, Measure.map_map hF CalForwardStage.measurable_ω]
    rfl
  have hmapP : E.P.map (fun z : Cal.Run s true => Cal.output (K := s.mesh) E.samplers z.ω) =
      ρ.map (Cal.output (K := s.mesh) E.samplers) := by
    rw [← hω, Measure.map_map hF CalForwardStage.measurable_ω]
    rfl
  simp only [windowVariation, hmapT, hmapP] at hspin
  rw [ENNReal.div_le_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr
    (Nat.mul_ne_zero (hmesh ▸ hK0.ne') hh0.ne')))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)),
    show r.t.mesh * (u + 8) = s.mesh * (u + 8) by rw [hmesh]] at hspin
  -- the average over the vertex windows
  refine (windowVariation_le (hmesh ▸ hK0) r.a₂ μ ρ hF (fun ω => (hsamp.2.2.2.2.1 ω).1)
    (E.vertexBack (Fin.last s.J)) (E.vertexSite (Fin.last s.J)) hV.2.2.1 hV.2.2.2.2 hV.2.1
    o u h hh0 hw hε.le hkl hδ'.le hspin).trans ?_
  have h1 : Real.sqrt (N * ε / 2) ≤ δ / 3 := by
    rw [Real.sqrt_le_left (by positivity)]
    have h := (le_div_iff₀ hN).mp (show ε ≤ 2 * (δ / 3) ^ 2 / N from min_le_right _ _)
    linarith
  have h2 : δ' * (s.mesh : ℝ) ^ 2 = δ / 3 := by
    have : (r.t.mesh : ℝ) ≠ 0 := by positivity
    rw [hmesh, hδ'def]
    field_simp
  have h3 : 4 * ((u + 10 : ℕ) : ℝ) / h ≤ δ / 3 := by
    have hbig : 12 * ((u + 10 : ℕ) : ℝ) / δ ≤ h :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hh)
    rw [div_le_iff₀ hδ] at hbig
    rw [div_le_iff₀ (by exact_mod_cast hh0)]
    linarith
  rw [h2]
  refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h1) le_rfl)
    (ENNReal.ofReal_le_ofReal h3)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end SigmaModel
