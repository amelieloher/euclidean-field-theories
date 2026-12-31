module

public import SigmaModel.Statements.Gap.PathParts
public import SigmaModel.Proofs.Gap.Annulus.Mass
public import SigmaModel.Proofs.Gap.GoodRing.Disintegrate

/-!
# Terminal density with omitted bonds
The comparison of pass factors in `GapTerminalDensity`, P2:L6217–6224.
-/

public section

namespace SigmaModel.GapTerminalDensity

open MeasureTheory Gap Compact Stiff Del
open scoped ENNReal

theorem finalLaw_eq_withDensity {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (a₂ : ℝ) (cut : PassProfile 1 2) :
    letI := s.levelNeZero hs false (Fin.last s.J)
    finalLaw D t a₂ cut = fun B =>
      (productUnif (s.LevelSite false (Fin.last s.J)) s.n).withDensity
        (finalDensity D t a₂ cut B) := rfl

private theorem passes_le_of_agreesOff {R K n : ℕ} [NeZero R]
    (z : Site (R / K) (R / K)) {q v : Config (Site R R) n}
    (hag : agreesOff (incidentInterior (R := R) (K := K) z) q v)
    (a₂ : ℝ) (cut : PassProfile 1 2) :
    (∏ e : Bond R, terminalPass K 8 a₂ cut q e) ≤
      ∏ e ∈ Finset.univ \ incidentBonds (R := R) (K := K) z, terminalPass K 8 a₂ cut v e := by
  classical
  calc
    _ ≤ ∏ e ∈ Finset.univ \ incidentBonds (R := R) (K := K) z,
          terminalPass K 8 a₂ cut q e :=
      Finset.prod_le_prod_of_subset_of_le_one₀ Finset.sdiff_subset
        (fun _ _ => (cut.bounds _).1) (fun _ _ _ => (cut.bounds _).2)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro e he
      have hb := (Finset.mem_sdiff.mp he).2
      have hends : e.1 ∉ incidentInterior (R := R) (K := K) z ∧
          e.tip ∉ incidentInterior (R := R) (K := K) z := by
        simpa [incidentBonds] using hb
      simp only [terminalPass, chord, hag e.1 hends.1, hag e.tip hends.2]

private theorem weighted_pass_le {w w' P P' Z M : ℝ} (hw : 0 ≤ w) (hP : 0 ≤ P)
    (hw' : 0 ≤ w') (hM : 0 ≤ M) (hweight : w ≤ M * w') (hpass : P ≤ P') :
    ENNReal.ofReal (w * P / Z) ≤ ENNReal.ofReal M * ENNReal.ofReal (w' * P' / Z) := by
  by_cases hZ : 0 < Z
  · rw [← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      rw [← mul_assoc]
      exact mul_le_mul hweight hpass hP (mul_nonneg hM hw')) hZ.le
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hP)
      (le_of_not_gt hZ))]
    exact zero_le

/-- Exponent comparison on the two fields and equality off the moving sites imply domination
by the density with incident bonds omitted. -/
theorem finalDensity_le {s : Schedule} {hs : s.Valid} (D : Chain s hs)
    (t : Tests) (a₂ : ℝ) (cut : PassProfile 1 2)
    (z : Site (s.sideAt false (Fin.last s.J) / t.mesh) (s.sideAt false (Fin.last s.J) / t.mesh))
    {q v : Config (s.LevelSite false (Fin.last s.J)) s.n} :
    let : NeZero (s.sideAt false (Fin.last s.J)) := s.levelNeZero hs false (Fin.last s.J)
    q ∈ chart t.τ ∧ Ecut t.rate q < t.T → v ∈ chart t.τ ∧ Ecut t.rate v < t.T →
    agreesOff (incidentInterior (R := s.sideAt false (Fin.last s.J)) (K := t.mesh) z) q v →
    0 < (D.laws false).Zterminal q → 0 < (D.laws false).Zterminal v →
    ∀ M : ℝ,
    -(D.b s.J) * ((D.laws false).U (Fin.last s.J) q + t.V q) +
        Real.log ((D.laws false).Zterminal q) ≤
      M + (-(D.b s.J) * ((D.laws false).U (Fin.last s.J) v + t.V v) +
        Real.log ((D.laws false).Zterminal v)) →
    finalDensity D t a₂ cut ∅ q ≤ ENNReal.ofReal (Real.exp M) *
      finalDensity D t a₂ cut
        (incidentBonds (R := s.sideAt false (Fin.last s.J)) (K := t.mesh) z) v := by
  classical
  intro inst hq hv hag hZq hZv M hM
  unfold finalDensity
  rw [ite_eq_left hq, ite_eq_left hv, Finset.sdiff_empty]
  refine weighted_pass_le (by positivity) (Finset.prod_nonneg fun _ _ => (cut.bounds _).1)
    (by positivity) (Real.exp_nonneg _) ?_ (passes_le_of_agreesOff z hag a₂ cut)
  have h := Real.exp_le_exp.mpr hM
  rwa [Real.exp_add, Real.exp_add M, Real.exp_add, Real.exp_log hZq, Real.exp_log hZv] at h

end SigmaModel.GapTerminalDensity
