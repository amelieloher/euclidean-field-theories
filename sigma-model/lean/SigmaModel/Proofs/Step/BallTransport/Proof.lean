module

public import SigmaModel.Statements.Step.RawErrorAssembly
public import SigmaModel.Proofs.Step.BallTransport.Support
public import SigmaModel.Proofs.Step.BallTransport.Gather
public import SigmaModel.Proofs.Exp.Tests.SelectionTests

/-! LowBallTransport (L2008–L2010, L2097–L2114): gather the low terms on the common lift. -/

public section

namespace SigmaModel

open scoped Classical

namespace LowBallTransport

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
  [AddCommGroup G] [AddCommGroup G']

private theorem low_sub_single_zero (X : StepOn 𝕜 n G G')
    (o : G') (P : Finset G') (E : Finset (EdgeOf G')) (V : Config G' n)
    (h : ¬ (o ∈ P ∧ X.T'.sites E ⊆ P)) :
    (X.lowOut - X.smoothSingles) o P E V = 0 := by
  have ha := (SelectionTests.proof 𝕜 n G G' X).2.2.2.1
  simp only [StepOn.lowOut, StepOn.smoothSingles, Selections.lowOut, Pi.sub_apply]
  rw [Selections.smoothPart_zero_of_invalid (fun l o => ha l o) _ _ _ _ _ _ h,
    Selections.smoothPart_zero_of_invalid (fun l o => ha l o) _ _ _ _ _ _ h, sub_zero]

private theorem gather_eq (X : StepOn 𝕜 n G G') (X₀ : StepData)
    (D : BulkPart 𝕜 n) (w : ℝ)
    (hT : X.T'.Long w) (hw : 4 * (X₀.M' : ℝ) + 4 ≤ w)
    (hL : (⟨0, (X₀.onPlane D).lowOut, (X₀.onPlane D).coverOut⟩ : BulkPart 𝕜 n).Agrees
      X.T' w X.lowOut X.coverOut)
    (hS : (⟨0, (X₀.onPlane D).smoothSingles, 0⟩ : BulkPart 𝕜 n).Agrees
      X.T' w X.smoothSingles 0)
    (Y : G') (V : Config G' n) :
    (X.lowOut - X.smoothSingles).gather X.T' X₀.M' Y
      (X.T'.ball X₀.M' Y) (X.T'.bondsIn (X.T'.ball X₀.M' Y)) V =
    ((X₀.onPlane D).lowOut - (X₀.onPlane D).smoothSingles).gather Periods.plane X₀.M'
      (X.T'.lift Y) (Periods.plane.ball X₀.M' (X.T'.lift Y))
      (Periods.plane.bondsIn (Periods.plane.ball X₀.M' (X.T'.lift Y)))
        (fun x => V (X.T'.proj x)) := by
  apply TermFamily.gather_ball_eq_of_agrees hT hw (low_sub_single_zero X)
    (low_sub_single_zero (X₀.onPlane D)) _ Y V
  intro P E hP hE q
  refine ⟨fun o ho => ?_, rfl⟩
  exact congrArg₂ (· - ·) ((hL P E hP hE q).1 o ho) ((hS P E hP hE q).1 o ho)

private theorem low_agrees (h : OutputAgrees.Stmt) {n : ℕ} {Cl : StepClass}
    (hn : 3 ≤ n) (hCl : Cl.IsValid) :
    ForBulk (disk := true) n Cl fun {𝕜} _ {_ _} _ _ _ _ _ _ _ w X₀ D X =>
      (⟨0, (X₀.onPlane D).lowOut, (X₀.onPlane D).coverOut⟩ : BulkPart 𝕜 n).Agrees
        X.T' w X.lowOut X.coverOut := by
  refine Uniformly.mono (by omega) (h n Cl hn hCl) ?_
  intro m K X₀ _ _ hOut 𝕜 _ G G' _ _ D X r δ κ w hOver
  obtain ⟨hData, hInput, hRegular, hLong, hScale, hAgree⟩ := hOver
  have hPlane := StepData.isOver_plane hInput hScale
  have hf : X.IsFolded (X₀.onPlane D) w := by
    refine ⟨hData.symm, ⟨rfl, rfl⟩, hLong, ?_⟩
    simpa only [BulkPart.Agrees, StepData.onPlane, StepData.onTorus, hData] using hAgree
  exact (hOut 𝕜 G G' X r δ κ hData hRegular _ w hPlane.regular hf).2

end LowBallTransport

theorem LowBallTransport.proof : LowBallTransport.Stmt := by
  intro hO hS _ _ n Cl hn hCl
  have hL := LowBallTransport.low_agrees hO hn hCl
  have h := ForBulk.and (by omega) hL (hS n Cl hn hCl)
    (by intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' hOver hh; exact hh)
    (by intro 𝕜 _ G G' _ _ D X X₀ r δ κ w m m' K K' hX hm hK hK' hOver hh; exact hh)
  refine Uniformly.mono (by omega) h ?_
  intro m K X₀ _ _ hA 𝕜 _ G G' _ _ D X r δ κ w hOver hw Y V
  dsimp only
  intro _
  obtain ⟨hl, hs⟩ := hA 𝕜 G G' D X r δ κ w hOver
  exact LowBallTransport.gather_eq X X₀ D w hOver.long hw hl hs Y V

end SigmaModel
