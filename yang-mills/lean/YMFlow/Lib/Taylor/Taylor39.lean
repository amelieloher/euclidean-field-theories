module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.SmoothSeries
public import YMFlow.M1.Statements.Basics
public import YMFlow.Lib.Graphs.Graphs05
public import YMFlow.Lib.Misc.Misc11
public import YMFlow.Lib.SUChart.SUChart03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Taylor.Taylor20
public import YMFlow.Lib.Taylor.Taylor32
public import YMFlow.Lib.Taylor.Taylor36
public import YMFlow.Lib.Torus.Torus08
public import YMFlow.Lib.Torus.Torus11

/-!
# YMFlow.Lib.Taylor.Taylor39

Library subject `Taylor`: canonical copies of declarations that two or more proofs of M1, M2, M3 had copied,
moved here unchanged except for their names. Sources:

- `YMFlow.M1.Proofs.PerRule.TorusLift`
- `YMFlow.M1.Proofs.PerRule.AsmMix`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius
variable {N : ℕ} {L : ℕ+}

open Classical in
theorem mixedDeriv_tTerm_expand (a : Finset (Link ℤ) → Field ℤ (SU N) → ℝ) (X : Finset (Link ℤ))
    (hdep : DependsOn (a X) (X : Set (Link ℤ))) (hCk : IsCk ((⊤ : ℕ∞) : WithTop ℕ∞) (a X) X)
    (x : Pt (Torus L)) (U : Field (Torus L) (SU N)) {l : ℕ} (es : Fin l → Link (Torus L))
    (Xs : Fin l → Lie N) :
    mixedDeriv (YMFlow.Lib.Torus.tTerm a L x X) (fun i => atLink (es i) (Xs i)) U =
      ∑ r : YMFlow.Lib.Torus.LiftsIn L x X es,
        mixedDeriv (a X) (fun i => atLink (r i).1.1 (Xs i)) (fun e => U (YMFlow.Lib.SUChart.tau L x e)) := by
  have h := deriv_lift (G := a X) (Y := X) hdep hCk (fun e => U (YMFlow.Lib.SUChart.tau L x e)) Xs
    (fun k f => YMFlow.Lib.SUChart.tau L x f.1 = es k)
    (fun s => translate (liftPt x) (periodic L (expSeq (fun i => atLink (es i) (Xs i)) s U))) (by
      intro s e he
      show expSeq _ s U (YMFlow.Lib.SUChart.tau L x e) = _
      rw [YMFlow.Lib.SUChart.expSeq_apply]
      congr 2
      funext k
      by_cases hk : YMFlow.Lib.SUChart.tau L x e = es k <;> simp [atLink, hk])
  have e : mixedDeriv (YMFlow.Lib.Torus.tTerm a L x X) (fun i => atLink (es i) (Xs i)) U =
      iteratedFDeriv ℝ l (fun s => a X (translate (liftPt x)
        (periodic L (expSeq (fun i => atLink (es i) (Xs i)) s U)))) 0 (fun i => Pi.single i 1) := rfl
  rw [e, h]
  congr 1
  ext r
  simp

end YMFlow.Lib.Taylor

namespace YMFlow.Lib.Taylor

open scoped Matrix.Norms.Frobenius ENNReal
variable {N : ℕ} {L : ℕ+} {c : ℝ} {Cj : ℕ → ℝ}

theorem translate_periodic_proj (x' : Pt ℤ) (U : Field (Torus L) (SU N)) :
    translate x' (periodic L U) = fun e => U (YMFlow.Lib.SUChart.tau L (proj L x') e) := by
  funext e
  show U (projLink L (e.1 + x', e.2)) = U (projLink L (e.1 + liftPt (proj L x'), e.2))
  unfold projLink
  rw [YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Misc.proj_add, YMFlow.Lib.Torus.proj_liftPt]

theorem cover_term (W : LocalTerms N c Cj) {j : ℕ} {es : Fin (j + 1) → Link (Torus L)}
    (e₁ : Link ℤ) (Xs : Fin (j + 1) → Lie N) (U : Field (Torus L) (SU N)) (fs : FibreLifts es)
    (t : Pt ℤ × Finset (Link ℤ)) :
    coverMixedTerm W.a (fun i => atLink (fs.links e₁ i) (Xs i)) (periodic L U) t =
      thetaM W Xs U (proj L t.1) (YMFlow.Lib.Torus.chl e₁ fs t.1) t.2 := by
  unfold coverMixedTerm thetaM
  rw [mixedDeriv_shift, translate_periodic_proj]
  rfl

theorem summable_thetaM {C : ℝ} {j : ℕ} (hB : _root_.YMFlow.Mixed.Bound N (j + 1) C) (hC : 0 ≤ C)
    (W : LocalTerms N c Cj) {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (Xs : Fin (j + 1) → Lie N) (U : Field (Torus L) (SU N)) :
    Summable fun q : (FibreLifts es × Pt ℤ) × Finset (Link ℤ) =>
      |thetaM W Xs U (proj L q.1.2) (YMFlow.Lib.Torus.chl e₁ q.1.1 q.1.2) q.2| := by
  classical
  refine YMFlow.Lib.Torus.summable_of_count e₁
    (fun X => C * (cNorm (W.a X) X (j + 1)).toReal * ∏ i, ‖Xs i‖)
    (fun X => by positivity) (fun p X => ?_) ?_
  · by_cases hp : p ∈ YMFlow.Lib.Torus.Sx e₁ X
    · rw [if_pos hp]; exact thetaM_bound hB W Xs U _ _ X
    · rw [if_neg hp]
      have : ∃ i, YMFlow.Lib.Torus.chl e₁ p.1 p.2 i ∉ X := by
        by_contra h
        push Not at h
        exact hp h
      rw [thetaM_vanish W Xs U _ _ X this]
      simp
  · have := (YMFlow.Lib.Graphs.summable_card_weight W (j + 1) (j + 1)).mul_left (C * ∏ i, ‖Xs i‖)
    refine this.congr fun X => ?_
    ring

theorem part_ii {C : ℝ} {j : ℕ} (hB : _root_.YMFlow.Mixed.Bound N (j + 1) C) (hC : 0 ≤ C)
    (W : LocalTerms N c Cj) {es : Fin (j + 1) → Link (Torus L)} (e₁ : Link ℤ)
    (h₀ : projLink L e₁ = es 0) (Xs : Fin (j + 1) → Lie N) (U : Field (Torus L) (SU N)) :
    CoverFibreSummable W.a U es e₁ Xs ∧
      mixedDeriv (torusSum W.a) (fun i => atLink (es i) (Xs i)) U = coverFibreDeriv W.a U es e₁ Xs := by
  classical
  have hs := summable_thetaM hB hC W (es := es) e₁ Xs U
  have hs' : Summable fun u : FibreLifts es × (Pt ℤ × Finset (Link ℤ)) =>
      |thetaM W Xs U (proj L u.2.1) (YMFlow.Lib.Torus.chl e₁ u.1 u.2.1) u.2.2| :=
    (Equiv.prodAssoc (FibreLifts es) (Pt ℤ) (Finset (Link ℤ))).symm.summable_iff.2 hs
  refine ⟨⟨fun fs => ?_, ?_⟩, ?_⟩
  · unfold CoverMixedSummable
    simp only [cover_term]
    exact hs'.prod_factor fs
  · simp only [coverMixedDeriv, cover_term]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun fs => ?_) hs'.prod
    have := norm_tsum_le_tsum_norm (f := fun t : Pt ℤ × Finset (Link ℤ) =>
      thetaM W Xs U (proj L t.1) (YMFlow.Lib.Torus.chl e₁ fs t.1) t.2)
      (by simpa only [Real.norm_eq_abs] using hs'.prod_factor fs)
    simpa only [Real.norm_eq_abs] using this
  · rw [mixedDeriv_torusSum]
    have h1 : ∀ x : Pt (Torus L), ∀ X, mixedDeriv (YMFlow.Lib.Torus.tTerm W.a L x X) (fun i => atLink (es i) (Xs i)) U =
        ∑ r : YMFlow.Lib.Torus.LiftsIn L x X es, thetaM W Xs U x (fun i => (r i).1.1) X := fun x X =>
      mixedDeriv_tTerm_expand W.a X (W.dep X) (W.smooth X) x U es Xs
    simp only [h1]
    rw [YMFlow.Lib.Torus.reindex h₀ (thetaM W Xs U) (fun x f X h => thetaM_vanish W Xs U x f X h) hs]
    simp only [coverFibreDeriv, coverMixedDeriv, cover_term]

end YMFlow.Lib.Taylor
