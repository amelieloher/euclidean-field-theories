module

public import SigmaModel.Proofs.Excess.RealTime.RealTime
public import SigmaModel.Proofs.Excess.Small.ExcessBound
public import SigmaModel.Proofs.Loc.RectanglePressure.Pressure
public import SigmaModel.Statements.Excess.Assembly

/-! CountRectCompare and CountRect, the shorter-side excess bound, L7286–L7292. -/

public section

namespace SigmaModel

theorem CountRectCompare.proof : CountRectCompare.Stmt := by
  intro n hn β p hβ hp D t w _ _ ht hw
  let v := min t w
  have hv : 3 ≤ v := le_min ht hw
  have : NeZero v := ⟨by omega⟩
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have hreal := CountRealTime.proof n hn β p hβ hp w hw (D β hβ w hw)
  have hs : 0 ≤ (D β hβ w hw).excited t := (hreal.2.1 t ht2).2.1
  have hlog : 0 ≤ Real.log (1 + (D β hβ w hw).excited t) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + (D β hβ w hw).excited t) ≤ excess n β p t w := by
    rw [← hreal.2.2.2.2.2.2 t ht, CountSpectrum.realExcess]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hreal.1)
  have hs_eq : D.s β t w = (D β hβ w hw).excited t := by
    simp [CountFamily.s, CountFamily.eval, hβ, hw]
  have hg (a b : ℕ) [NeZero a] [NeZero b] (ha : 3 ≤ a) (hb : 3 ≤ b) :
      D.g (fun _ => p) β a b = excess n β p a b := by
    simpa [CountFamily.g, CountFamily.eval, hβ, hb] using
      (CountRealTime.proof n hn β p hβ hp b hb (D β hβ b hb)).2.2.2.2.2.2 a ha
  have hmesh := countMesh_assembly CountRealTime.proof LocRectanglePressure.proof hn hβ hp D
  have hnonneg : 0 ≤ D.g (fun _ => p) β t w := by
    rw [hg t w ht hw]
    exact hlog.trans hlog_le
  have hcompare := (CountExcessBound.proof _ hmesh v hv t w
    (Nat.cast_le.mpr (min_le_left t w)) (min_le_right t w) hnonneg).2
  rw [hg t w ht hw, hg v v hv hv] at hcompare
  exact ⟨by simpa only [hs_eq] using hlog, by simpa only [hs_eq] using hlog_le, hcompare⟩

theorem CountRect.proof_of (htrace : CountTrace.Stmt) : CountRect.Stmt :=
  countRect_assembly CountRealTime.proof CountRectCompare.proof htrace

end SigmaModel
