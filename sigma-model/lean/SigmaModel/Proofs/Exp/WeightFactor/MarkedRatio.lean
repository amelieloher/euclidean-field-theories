module

public import SigmaModel.Proofs.Exp.WeightFactor.ReadGeometry
public import SigmaModel.Proofs.Exp.WeightFactor.JetPairs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Compulsory factor comparison by its changing real exponent (L7073–L7078). -/

public section

namespace SigmaModel.WeightFactor

open LiftFlatScore Set

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type}
    [AddCommGroup G] [AddCommGroup G']

/-- The data-dependent real exponent of the compulsory factor. -/
@[expose] noncomputable def markedLog (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (A : G' → Option Lattice) : ℝ :=
  -X.b*X.assigned s A - ∑ x ∈ X.fixed s.B s.m, X.nuFree n (X.T.lift x) +
    ∑ x ∈ X.free s.B s.m, X.within s.m 4 (X.T.sitePlace x)
      (X.nu s.B s.m x-X.nuFree n (X.T.lift x))

open Classical in
private noncomputable def markedCommon (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) : ℝ :=
  (gaussVol n X.b)⁻¹ ^ (X.fixed s.B s.m).card * X.markTests s act A *
    (∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 14 (X.T.sitePlace x),
      X.cutA (X.turnSq s.V s.q x) * (inner ℝ (X.parent s.V x : Amb n) (s.q x))⁻¹) *
    ∏ x ∈ (X.free s.B s.m).filter fun x => X.Near s.m 20 (X.T.sitePlace x),
      X.cutB (X.turnSq s.V s.q x)

private theorem marked_factorization (X : StepOn 𝕜 n G G') (s : StepState n G G')
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.marked s act A = Real.exp (markedLog X s A) * markedCommon X s act A := by
  unfold StepOn.marked markedLog markedCommon
  ring

/-- All multipliers outside the real exponential coincide, so the weight changes by an
exponential ratio even when one of the common tests vanishes. -/
theorem marked_ratio {X Y : StepOn 𝕜 n G G'} (h : Common X Y) (s : StepState n G G')
    (act : Finset (EdgeOf G)) (A : G' → Option Lattice) :
    X.marked s act A = Real.exp (markedLog X s A-markedLog Y s A) * Y.marked s act A := by
  have hc : markedCommon X s act A = markedCommon Y s act A := by rw [h.same]; rfl
  rw [marked_factorization X,marked_factorization Y,hc,← mul_assoc,← Real.exp_add,
    sub_add_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ratio differs from one in proportion to its small exponent jet. -/
theorem exp_sub_one_jet (r : ℕ) :
    ∃ C > 0, ∀ (f : E → ℝ) (x : E) (t : ℝ), 0 ≤ t → t ≤ 1 →
      LiftFlatScore.JetAt r f x t →
      LiftFlatScore.JetAt r (fun z => Real.exp (f z)-1) x (C*t) := by
  let S := Icc (-1 : ℝ) 1
  obtain ⟨C,hC,h⟩ := compact_composition_difference (E := E) r Real.exp S
    isCompact_Icc (convex_Icc _ _) (fun y _ => Real.contDiff_exp.contDiffAt) 1 zero_le_one
  refine ⟨C,hC,fun f x t ht ht' hf => ?_⟩
  have hfx : f x ∈ S := by
    have hv : |f x| ≤ t := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hf.norm_le 0 (Nat.zero_le r)
    exact abs_le.mp (hv.trans ht')
  have h0 : (0:ℝ) ∈ S := by simp [S]
  have hz := LiftFlatScore.JetAt.const (E := E) r (0:ℝ) x
  have hz' : LiftFlatScore.JetAt r (fun _ : E => (0:ℝ)) x 1 := hz.mono (by norm_num)
  have hd : LiftFlatScore.JetAt r (fun z => f z-(0:ℝ)) x t := by simpa only [sub_zero] using hf
  simpa only [Real.exp_zero] using h f (fun _ => 0) x t hfx h0 (hf.mono ht') hz' hd

/-- The compulsory factor difference is small once the normalization and assigned-energy
difference is small, using any common bound on the second factor. -/
theorem marked_difference_jet (r : ℕ) :
    ∃ C > 0, ∀ (X Y : StepOn 𝕜 n G G') (s : E → StepState n G G')
      (act : Finset (EdgeOf G)) (A : G' → Option Lattice) (x : E) (t M : ℝ),
      0 ≤ t → t ≤ 1 → Common X Y →
      LiftFlatScore.JetAt r (fun z => markedLog X (s z) A-markedLog Y (s z) A) x t →
      LiftFlatScore.JetAt r (fun z => Y.marked (s z) act A) x M →
      LiftFlatScore.JetAt r (fun z => X.marked (s z) act A-Y.marked (s z) act A) x (C*M*t) := by
  obtain ⟨C,hC,h⟩ := exp_sub_one_jet (E := E) r
  refine ⟨(2:ℝ)^r*C,by positivity,?_⟩
  intro X Y s act A x t M ht ht' hXY hd hY
  have H := h _ x t ht ht' hd
  have he : (fun z => X.marked (s z) act A-Y.marked (s z) act A) =
      fun z => (Real.exp (markedLog X (s z) A-markedLog Y (s z) A)-1)*Y.marked (s z) act A := by
    funext z
    rw [marked_ratio hXY]
    ring
  rw [he]
  convert H.mul hY using 1
  ring

end SigmaModel.WeightFactor

