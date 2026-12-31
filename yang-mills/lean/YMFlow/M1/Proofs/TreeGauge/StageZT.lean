module

public import YMFlow.M1.Proofs.TreeGauge.Su
public import YMFlow.M1.Proofs.TreeGauge.Torus
public import YMFlow.M1.Statements.Energy

/-!
# TreeGauge: the covariance and the bound, on `ℤ⁴` (`ZStmt`) and on a torus (`TStmt`)
-/

public section

noncomputable section

namespace YMFlow.M1.TreeGauge

open YMFlow

variable {N : ℕ}

theorem cst_int (z : Pt ℤ) : (cst z : Pt ℤ) = z := by
  funext a
  simp [cst]

theorem zStmt (hSU : Facts.SU.Stmt N) : _root_.YMFlow.TreeGauge.ZStmt N := by
  intro o R hR
  have hcube : ∀ w : Pt ℤ, (∀ a, |w a| ≤ R) → InCube o R (o + cst w) := fun w hw a => by
    simpa [cst] using hw a
  have key : ∀ (U : Field ℤ (SU N)) (e : Link ℤ), InCube o R e.1 → InCube o R e.tgt →
      gaugeAct (treeGaugeZ o R U) U e = loopHol U o (e.1 - o) e.2 := by
    intro U e h1 h2
    have hpt : (o + cst (e.1 - o) : Pt ℤ) = e.1 := by
      funext a
      simp [cst]
    have ht : e.tgt - o = (e.1 - o) + unit e.2 := by
      simp only [Link.tgt]
      abel
    show _ = pathProd U o (e.1 - o) * U (o + cst (e.1 - o), e.2) *
      (pathProd U o ((e.1 - o) + unit e.2))⁻¹
    rw [hpt, ← ht]
    simp only [gaugeAct, treeGaugeZ, if_pos h1, if_pos h2]
  refine ⟨fun g U z => ?_, fun U e h1 h2 => key U e h1 h2, fun g U e h1 h2 => ?_,
    fun U δ hU e h1 h2 => ?_⟩
  · rw [pathProd_gauge, cst_int]
  · rw [key _ e h1 h2, key U e h1 h2, loopHol_gauge]
  · rw [key U e h1 h2]
    refine loopHol_le hSU (InCube o R) o R hR hcube U δ hU e.2 (e.1 - o) (fun a => h1 a) ?_
    have ht : (e.1 - o) + (unit e.2 : Pt ℤ) = e.tgt - o := by
      simp only [Link.tgt]
      abel
    rw [ht]
    exact fun a => h2 a

theorem key_torus {L : ℕ+} (o : Pt (Torus L)) (R : ℕ) (hR1 : 1 ≤ R) (hR : 4 * R < (L : ℕ))
    (U : Field (Torus L) (SU N)) (e : Link (Torus L)) (he : LinkOfCubeT o R e) :
    ∃ z : Pt ℤ, (∀ a, |z a| ≤ R) ∧ (∀ a, |(z + (unit e.2 : Pt ℤ)) a| ≤ R) ∧
      (fun α => (e.1 α - o α).valMinAbs) = z ∧
      gaugeAct (torusTreeGauge o R U) U e = loopHol U o z e.2 := by
  obtain ⟨z, hz, hz1, h1, h2, h3⟩ := linkOfCubeT_decomp o R hR1 hR e he
  refine ⟨z, hz, hz1, funext h2, ?_⟩
  have g1 := torusTreeGauge_apply o R U e.1 z h2 hz
  have g2 := torusTreeGauge_apply o R U e.tgt (z + unit e.2) h3 hz1
  show _ = pathProd U o z * U (o + cst z, e.2) * (pathProd U o (z + unit e.2))⁻¹
  rw [← h1]
  simp only [gaugeAct, g1, g2]

theorem tStmt (hSU : Facts.SU.Stmt N) : _root_.YMFlow.TreeGauge.TStmt N := by
  intro L o R hR1 hR
  have hP : ∀ w : Pt ℤ, (∀ a, |w a| ≤ R) → InCubeT o R (o + cst w) :=
    fun w hw => inCubeT_cst o R w hw
  refine ⟨fun g U z => ?_, fun g U z i => loopHol_gauge g U o z i, fun U e he => ?_,
    fun g U e he => ?_, fun U δ hU => ⟨fun e he => ?_, fun z i hz hz1 => ?_⟩⟩
  · exact pathProd_gauge g U o z
  · obtain ⟨z, -, -, hz, h⟩ := key_torus o R hR1 hR U e he
    rw [h, hz]
  · obtain ⟨z, -, -, hz, h⟩ := key_torus o R hR1 hR U e he
    obtain ⟨z', -, -, hz', h'⟩ := key_torus o R hR1 hR (gaugeAct g U) e he
    rw [h', h, ← hz', ← hz, loopHol_gauge]
  · obtain ⟨z, hz, hz1, -, h⟩ := key_torus o R hR1 hR U e he
    rw [h]
    exact loopHol_le hSU (InCubeT o R) o R hR1 hP U δ hU e.2 z hz hz1
  · exact loopHol_le hSU (InCubeT o R) o R hR1 hP U δ hU i z (fun a => by simpa using hz a)
      (fun a => by simpa using hz1 a)

end YMFlow.M1.TreeGauge
