module

public import YMFlow.M3.Statements.Joint
public import YMFlow.M3.Proofs.Compositions.Lead
import YMFlow.Lib.SUChart.SUChart05

/-!
# l.compositions (B:470-486, Lemma B.5)

(1) `closure_left` (helper `Closure`): `JF` converges absolutely and is `O_a`; (2) the same for `FJ*` from (1)
applied to `F*` (helper `Adjoint`); (3) `lead_left` (helper `Lead`): the gains `O_{a-1}`, `O_{a-2}` and the lead of
`JF`; (4) the same for `FJ*` from (3) applied to `F*` with the flipped lead functions (`leadR = (leadL Fl')*`).
-/

public section

namespace YMFlow.M3.Proofs.Compositions

open YMFlow

/-- **Clause 2**: `FJ*` from `J F*`. -/
theorem closure_right {N : ℕ} (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (a : ℤ)
    (J : TKer N κ.Ty κ₀.Ty) (hJE : J.ExpDecay X (κ.sites b) (κ₀.sites b))
    (hJM : J.CommMagnetic X (κ.sites b) (κ₀.sites b)) (hJC : J.CommColourX X) (F : ℝ → TKer N κ'.Ty κ₀.Ty)
    (hF : IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) a F) :
    (∀ R : ℝ, 2 ≤ R → (F R).MulSummable J.adj) ∧
      IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) a (fun R => (F R).mul J.adj) := by
  obtain ⟨hs, hc⟩ := closure_left X hb κ κ₀ κ' a J hJE hJM hJC _ (Lib.Resolvent.isClassO_adj (Lib.Resolvent.pos_shift κ' hb) (Lib.Resolvent.pos_shift κ₀ hb) hF)
  refine ⟨fun R hR => Lib.Resolvent.mulSummable_adj (hs R hR), ?_⟩
  refine Lib.Resolvent.isClassO_congr (fun R _ => (Lib.Resolvent.mul_adj_eq J (F R)).symm) ?_
  exact Lib.Resolvent.isClassO_adj (Lib.Resolvent.pos_shift κ hb) (Lib.Resolvent.pos_shift κ' hb) hc

/-- **Clause 4**: `FJ*` with the lead at the second label, from clause 3 for `J F*`. -/
theorem lead_right {N : ℕ} (X : Lie N) {b : ℕ} (hb : 1 ≤ b) (κ κ₀ κ' : JSpace) (a : ℤ) (J : TKer N κ.Ty κ₀.Ty)
    (hJE : J.ExpDecay X (κ.sites b) (κ₀.sites b)) (hJM : J.CommMagnetic X (κ.sites b) (κ₀.sites b))
    (hJC : J.CommColourX X) (F : ℝ → TKer N κ'.Ty κ₀.Ty)
    (Fl : Option Dir → ℝ → Fin 3 → (Bool × Pt ℤ × Option Dir) → LieIdx N → LieIdx N → (Dir → ℝ) → ℝ)
    (hFl : Compositions.IsLeadFun X a Fl)
    (hF : IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) a F)
    (hF2 : IsClassO X (κ'.sites b) (κ₀.sites b) (κ'.typ b) (κ₀.typ b) (a - 2)
      (fun R => F R - Compositions.leadR b X κ' κ₀ Fl R)) :
    (∀ R : ℝ, 2 ≤ R → (F R).MulSummable J.adj) ∧
    ((∀ c, J.MapsAtZero (Compositions.jAffine b κ₀ c 0) 0) →
      IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 1) (fun R => (F R).mul J.adj)) ∧
    ((∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) 0) →
      IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 2) (fun R => (F R).mul J.adj)) ∧
    ((∀ c d, J.MapsAtZero (Compositions.jAffine b κ₀ c d) (Compositions.jAffine b κ c d)) →
      IsClassO X (κ'.sites b) (κ.sites b) (κ'.typ b) (κ.typ b) (a - 2)
        (fun R => (F R).mul J.adj - Compositions.leadR b X κ' κ Fl R)) := by
  have hp := Lib.Resolvent.pos_shift κ hb
  have hp₀ := Lib.Resolvent.pos_shift κ₀ hb
  have hp' := Lib.Resolvent.pos_shift κ' hb
  have hG2 : IsClassO X (κ₀.sites b) (κ'.sites b) (κ₀.typ b) (κ'.typ b) (a - 2)
      (fun R => (F R).adj - Compositions.leadL b X κ₀ κ' (Lib.Resolvent.flipLead Fl) R) := by
    refine Lib.Resolvent.isClassO_congr (fun R hR => ?_) (Lib.Resolvent.isClassO_adj hp' hp₀ hF2)
    rw [Lib.SUChart.adj_sub, Lib.Resolvent.leadR_eq b κ' κ₀ hFl hR, Lib.SUChart.adj_adj_Compositions]
  obtain ⟨hs, hA, hB, hC⟩ := lead_left X hb κ κ₀ κ' a J hJE hJM hJC _ (Lib.Resolvent.flipLead Fl) (Lib.Resolvent.isLeadFun_flip hFl)
    (Lib.Resolvent.isClassO_adj hp' hp₀ hF) hG2
  have e : ∀ R : ℝ, 2 ≤ R → (J.mul (F R).adj).adj = (F R).mul J.adj := fun R _ => (Lib.Resolvent.mul_adj_eq J (F R)).symm
  refine ⟨fun R hR => Lib.Resolvent.mulSummable_adj (hs R hR), fun h => Lib.Resolvent.isClassO_congr e (Lib.Resolvent.isClassO_adj hp hp' (hA h)),
    fun h => Lib.Resolvent.isClassO_congr e (Lib.Resolvent.isClassO_adj hp hp' (hB h)), fun h => ?_⟩
  refine Lib.Resolvent.isClassO_congr (fun R hR => ?_) (Lib.Resolvent.isClassO_adj hp hp' (hC h))
  rw [Lib.SUChart.adj_sub, ← Lib.Resolvent.mul_adj_eq, ← Lib.Resolvent.leadR_eq b κ' κ hFl hR]

theorem proof : ∀ (N : ℕ), _root_.YMFlow.M3.Compositions.Stmt N := by
  intro N b hb X _ κ κ₀ κ' a J hJE hJM hJC
  exact ⟨fun F hF => closure_left X hb κ κ₀ κ' a J hJE hJM hJC F hF,
    fun F hF => closure_right X hb κ κ₀ κ' a J hJE hJM hJC F hF,
    fun F Fl hFl hF hF2 => lead_left X hb κ κ₀ κ' a J hJE hJM hJC F Fl hFl hF hF2,
    fun F Fl hFl hF hF2 => lead_right X hb κ κ₀ κ' a J hJE hJM hJC F Fl hFl hF hF2⟩

end YMFlow.M3.Proofs.Compositions
