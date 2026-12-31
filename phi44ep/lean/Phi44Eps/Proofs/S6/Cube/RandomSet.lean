module

public import Phi44Eps.Statements.S6.Cube
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S6.Cube.Face
import Phi44Eps.Proofs.S6.Cube.RandomSets
import Phi44Eps.Proofs.S6.Cube.Tails
import Phi44Eps.Proofs.S6.Monotone.Reflection

/-!
# The random set in the cube (paper, Lemma 6.9, Step 1, lines 1584–1615)

`𝒮` is the intersection of twelve independent random sets, two for each face. If `y ∉ 𝒮`, then `y` is missing in one of them, and `G̃_𝒮(0,x)` is at most the same number for the other
set of the same face, which is independent.
-/

public section

open Finset
open scoped ENNReal

namespace Phi44Eps.Proofs

open CubeSet

/-- **Step 1 of the proof of Lemma 6.9** (e.bubble.S1, e.bubble.S2). -/
theorem cubeRandomSet : Phi44Eps.CubeRandomSet.Stmt := by
  classical
  intro θ hθ
  obtain ⟨C, hC, hface⟩ := exists_face_set θ hθ
  refine ⟨12 * C, by positivity, fun ε hε hε5 g hg lam hlam R hR hχ hB => ?_⟩
  have hε' : ε ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨hε, hε5⟩
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => neg_pos.2 (hlam h)⟩
  have hJ := TwoPointFold.isInteractionKernel_of_isCutoff hε' lam (Or.inr ⟨R, hR, rfl⟩ : IsCutoff ε (cutKernel ε R))
  refine ⟨(freeStateLimit g (-lam) _ hgb hJ).1, fun n hn => ?_⟩
  choose ℋ h1 h2 using hface ε hε' g lam hgb R hR hχ hB n hn
  have h0 : (0 : Site) ∈ cube n := mem_cube.2 fun k => by simp; omega
  obtain ⟨𝒮, hp, hF⟩ := exists_inter fun k : CubeFace × Bool => ℋ k.1
  have hmono (x : Site) := hF (fun S => cubeTwoPoint ε g lam R n S 0 x) fun U V hUV hV => cubeTwoPoint_mono hε' hgb hR hUV hV 0 x
  have hD (x : Site) (hx : x ∈ cube n) (j : CubeFace) :
      0 ≤ twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n j).reflect x) :=
    (CubeSet.expect_nonneg (ℋ j) fun U hU => cubeTwoPoint_nonneg hε' hgb hR hU 0 x).trans (h1 j x hx)
  have hq (j : CubeFace) (y : Site) (hy : y ∈ cube n) : 0 ≤ (faceDist n j y : ℝ) ^ (-(3 / 2) : ℝ) :=
    Real.rpow_nonneg (by exact_mod_cast zero_le_one.trans (one_le_faceDist hy j)) _
  refine ⟨𝒮, ?_, fun x hx i => ((hmono x).1 (i, true)).trans (h1 i x hx), fun x hx y hy => ?_⟩
  · refine (hp 0 h0).trans ?_
    have h3 (k : CubeFace × Bool) : (ℋ k.1).prob (fun S => (0 : Site) ∉ S) ≤ C * (n : ℝ) ^ (-(3 / 2) : ℝ) := by
      have := h2 k.1 0 h0
      simpa [faceDist] using this
    refine (sum_le_card_nsmul _ _ _ fun k _ => h3 k).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_units_int, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  · have h3 := (hmono x).2 (fun U hU => cubeTwoPoint_nonneg hε' hgb hR hU 0 x) y hy (fun k => (k.1, !k.2)) fun k h => by simpa using congrArg Prod.snd h
    refine le_trans (le_of_eq ?_) (h3.trans ?_)
    · congr!
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h4 : (ℋ j).prob (fun S => y ∉ S) * (ℋ j).expect (fun S => cubeTwoPoint ε g lam R n S 0 x) ≤
        C * (faceDist n j y : ℝ) ^ (-(3 / 2) : ℝ) * (twoPoint (cutLaw ε g lam R 0) x - twoPoint (cutLaw ε g lam R 0) ((facePlane n j).reflect x)) :=
      mul_le_mul (h2 j y hy) (h1 j x hx) (CubeSet.expect_nonneg (ℋ j) fun U hU => cubeTwoPoint_nonneg hε' hgb hR hU 0 x) (mul_nonneg hC.le (hq j y hy))
    simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul]
    have h5 := mul_nonneg (mul_nonneg hC.le (hq j y hy)) (hD x hx j)
    push_cast
    linarith

end Phi44Eps.Proofs
