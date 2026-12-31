module

public import SigmaModel.Statements.Moves.Reflection
public import SigmaModel.Proofs.Moves.ReflectedBoundary.Sum

/-!
# CompactReflectedBoundary (P2:L1226–1239)

Clamp the edge that meets the changed ball. The symmetric single-site
increment decomposition gives the local and centred estimates for every step.
-/

public section

namespace SigmaModel
open Compact CompactBoundary CompactLocalCentres

namespace CompactBoundary

noncomputable section

variable {R n m k W : ℕ} [NeZero R]

private def termValue (G : Config (Site R R) n → ℝ)
    (q : Config (Site R R) n) (p : (Fin 2 → Bool) → Site R R → Site R R) (t : ℝ) : ℝ :=
  G (q ∘ p both) - t * G (q ∘ p (only 0)) - t * G (q ∘ p (only 1)) +
    (2 * t - 1) * G (q ∘ p neither)

private def deltaTerm (G : Config (Site R R) n → ℝ) (q q' : Config (Site R R) n)
    (p : (Fin 2 → Bool) → Site R R → Site R R) (t : ℝ) : ℝ :=
  termValue G q' p t - termValue G q p t

private theorem changeDensity_sum {τ : ℝ} (G : Config (Site R R) n → ℝ)
    (P : BoundaryRead τ R n m k W) (F : Fin 2 → Bool) :
    ∑ z, changeDensity G P F z =
      (G (P.q' ∘ readSite P.A F true) - G (P.q' ∘ readSite P.A F false)) -
      (G (P.q ∘ readSite P.A F true) - G (P.q ∘ readSite P.A F false)) := by
  simp only [changeDensity, Finset.sum_sub_distrib, density_sum, BoundaryRead.step,
    ite_true, Bool.false_eq_true, ite_false, pullStep]

private theorem deltaTerm_step {τ C c agr : ℝ} {s₀ : ℕ}
    {G : Config (Site R R) n → ℝ} (H : EnergyBounds G τ C c agr s₀)
    (P : BoundaryRead τ R n m k W) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M) :
    |deltaTerm G P.q P.q' (fun F => readSite P.A F true) (centerWeight R m) -
      deltaTerm G P.q P.q' (fun F => readSite P.A F false) (centerWeight R m)| ≤
      majorant C agr s₀ *
        ((2 + 2 * (2 * (k + W) + 1) : ℕ)^2 + 2 * (2 + 2 * (2 * (k + W) + 1))) * M := by
  have hsum : ∑ z, changeDensity G P neither z = 0 := by
    simp [density_change_neither H P]
  rw [changeDensity_sum] at hsum
  have he : deltaTerm G P.q P.q' (fun F => readSite P.A F true) (centerWeight R m) -
      deltaTerm G P.q P.q' (fun F => readSite P.A F false) (centerWeight R m) =
      ∑ z, stepDensity G P z := by
    simp only [deltaTerm, termValue, stepDensity, Finset.sum_sub_distrib,
      ← Finset.mul_sum, changeDensity_sum]
    linear_combination (2 * centerWeight R m - 1) * hsum
  rw [he]
  exact stepDensity_bound H P hM hs

private def pathAxis (a x : Site R R) (m k W : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (d : ℕ) (hd : d < W) (hW : W ≤ m) (hR : 2 * m + 1 < R)
    (i : Fin 2) : AxisClamp R m k W where
  a := axis a i
  x := axis x i
  shifted := decide (i ∈ S)
  low := low
  d := if i = j then d else 0
  e := if i = j then d + 1 else 0
  depth := by split <;> omega
  depth' := by split <;> omega
  step := by split <;> omega
  width := hW
  side := hR

private def pathReadAxis (a : Site R R) (m : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (d : ℕ) (F : Fin 2 → Bool) (i : Fin 2) (z : ZMod R) : ZMod R :=
  let h := if i = j then d else 0
  if F i then clampedAxis (axis a i) m (decide (i ∈ S)) low h z
  else clampedHeld (axis a i) m low h

private def pathRead (a : Site R R) (m : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (d : ℕ) (F : Fin 2 → Bool) (z : Site R R) : Site R R :=
  (pathReadAxis a m S j low d F 0 z.1, pathReadAxis a m S j low d F 1 z.2)

omit [NeZero R] in
private theorem axis_pathRead (a : Site R R) (m : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (d : ℕ) (F : Fin 2 → Bool) (z : Site R R) :
    axis (pathRead a m S j low d F z) j = pathReadAxis a m S j low d F j (axis z j) := by
  fin_cases j <;> rfl

private theorem pathRead_eq (a x : Site R R) (m k W : ℕ) (S : Finset (Fin 2))
    (j : Fin 2) (low : Bool) (d : ℕ) (hd : d < W) (hW : W ≤ m)
    (hR : 2 * m + 1 < R) (F : Fin 2 → Bool) (t : Bool) :
    readSite (pathAxis a x m k W S j low d hd hW hR) F t =
      pathRead a m S j low (if t then d + 1 else d) F := by
  funext z
  apply Prod.ext <;>
    cases t <;> rfl

omit [NeZero R] in
private theorem path_zero (a : Site R R) (m : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (G : Config (Site R R) n → ℝ) (q : Config (Site R R) n) (t : ℝ) :
    termValue G q (pathRead a m S j low 0) t = reflectionTerm G q a m t S := by
  have hz (i : Fin 2) (F : Fin 2 → Bool) (z : ZMod R) :
      pathReadAxis a m S j low 0 F i z =
        if F i then reflectedAxis (axis a i) m (decide (i ∈ S)) z
        else held (axis a i) m := by
    simp only [pathReadAxis, ite_self, clampedAxis_zero, clampedHeld_zero]
  simp [termValue, pathRead, reflectionTerm, Function.comp_def, hz, both, neither, only]
  ring

private theorem path_end (a x : Site R R) (m k W : ℕ) (S : Finset (Fin 2))
    (j : Fin 2) (low : Bool) (G : Config (Site R R) n → ℝ)
    (q q' : Config (Site R R) n) (t : ℝ)
    (hagree : ∀ z ∉ ball x k, q z = q' z)
    (havoid : ∀ i ≤ m, k <
      (axis a j + (clipIndex low m W i : ℕ) - axis x j).valMinAbs.natAbs) :
    deltaTerm G q q' (pathRead a m S j low W) t = 0 := by
  have he (F : Fin 2 → Bool) :
      q ∘ pathRead a m S j low W F = q' ∘ pathRead a m S j low W F := by
    funext z
    apply hagree
    intro hz
    have hb := ball_coord_dist x _ k hz
    have hb' : (axis (pathRead a m S j low W F z) j - axis x j).valMinAbs.natAbs ≤ k := by
      fin_cases j
      · exact hb.1
      · exact hb.2
    rw [axis_pathRead] at hb'
    simp only [pathReadAxis, ite_true] at hb'
    split at hb'
    · exact (not_lt_of_ge hb') (havoid _ (inputIndex_le _ _ _))
    · exact (not_lt_of_ge hb') (havoid _ (by split <;> omega))
  simp only [deltaTerm, termValue, he, sub_self]

private theorem path_step {τ C c agr : ℝ} {s₀ : ℕ}
    {G : Config (Site R R) n → ℝ} (H : EnergyBounds G τ C c agr s₀)
    (a x : Site R R) (m k W : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (d : ℕ) (hd : d < W) (hW : W ≤ m) (hR : 2 * m + 1 < R)
    (q q' : Config (Site R R) n) (hq : q ∈ chart (τ / 8)) (hq' : q' ∈ chart (τ / 8))
    (hagree : ∀ z ∉ ball x k, q z = q' z)
    {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M) :
    |deltaTerm G q q' (pathRead a m S j low (d + 1)) (centerWeight R m) -
      deltaTerm G q q' (pathRead a m S j low d) (centerWeight R m)| ≤
      majorant C agr s₀ *
        ((2 + 2 * (2 * (k + W) + 1) : ℕ)^2 + 2 * (2 + 2 * (2 * (k + W) + 1))) * M := by
  let A := pathAxis a x m k W S j low d hd hW hR
  have hstill : (A 0).e = (A 0).d ∨ (A 1).e = (A 1).d := by
    fin_cases j <;> simp [A, pathAxis]
  let P : BoundaryRead τ R n m k W :=
    ⟨A, hstill, H.τpos, q, q', hq, hq', by simpa [A, pathAxis] using hagree⟩
  have he (t : Bool) : (fun F => readSite P.A F t) =
      pathRead a m S j low (if t then d + 1 else d) := by
    funext F
    exact pathRead_eq a x m k W S j low d hd hW hR F t
  have hb := deltaTerm_step H P hM hs
  rw [he true, he false] at hb
  simpa [P] using hb

private theorem term_boundary {τ C c agr : ℝ} {s₀ : ℕ}
    {G : Config (Site R R) n → ℝ} (H : EnergyBounds G τ C c agr s₀)
    (a x : Site R R) (m k W : ℕ) (S : Finset (Fin 2)) (j : Fin 2)
    (low : Bool) (hW : W ≤ m) (hR : 2 * m + 1 < R)
    (q q' : Config (Site R R) n) (hq : q ∈ chart (τ / 8)) (hq' : q' ∈ chart (τ / 8))
    (hagree : ∀ z ∉ ball x k, q z = q' z)
    (havoid : ∀ i ≤ m, k <
      (axis a j + (clipIndex low m W i : ℕ) - axis x j).valMinAbs.natAbs)
    {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y : Site R R, ∑ z : Site R R, Real.exp (-(agr / 8) * siteDist y z) ≤ M) :
    |reflectionTerm G q' a m (centerWeight R m) S -
      reflectionTerm G q a m (centerWeight R m) S| ≤
      W * (majorant C agr s₀ *
        ((2 + 2 * (2 * (k + W) + 1) : ℕ)^2 + 2 * (2 + 2 * (2 * (k + W) + 1))) * M) := by
  let f d := deltaTerm G q q' (pathRead a m S j low d) (centerWeight R m)
  have h₀ : f 0 = reflectionTerm G q' a m (centerWeight R m) S -
      reflectionTerm G q a m (centerWeight R m) S := by
    simp only [f, deltaTerm, path_zero]
  have hW' : f W = 0 := path_end a x m k W S j low G q q' _ hagree havoid
  rw [← h₀, ← abs_neg, ← sub_zero (-f 0), ← hW']
  rw [show -f 0 - f W = f W - f 0 by rw [hW']; ring]
  rw [← Finset.sum_range_sub f W]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Finset.range W, majorant C agr s₀ *
        ((2 + 2 * (2 * (k + W) + 1) : ℕ)^2 + 2 * (2 + 2 * (2 * (k + W) + 1))) * M := by
      apply Finset.sum_le_sum
      intro d hd
      exact path_step H a x m k W S j low d (Finset.mem_range.mp hd) hW hR
        q q' hq hq' hagree hM hs
    _ = _ := by simp

end

end CompactBoundary

open CompactBoundary in
theorem CompactReflectedBoundary.proof : CompactReflectedBoundary.Stmt := by
  intro n _ C c agr hC hc ha k w s₀
  obtain ⟨M, hM, hsum⟩ := exp_siteDist_sum (a := agr / 8) (by positivity)
  let W := w + 2 * k + 1
  let K := 2 + 2 * (2 * (k + W) + 1)
  let D := W * (majorant C agr s₀ * (K ^ 2 + 2 * K : ℕ) * M)
  have hD : 0 ≤ D := by
    unfold D majorant
    have hM' : 0 ≤ M := by linarith
    positivity
  refine ⟨4 * D + 1, by linarith, ?_⟩
  intro R m _ hm hR τ hτ hτ1 G hG hmatch a x q q' hq hq' hagree hbound
  let H : EnergyBounds G τ C c agr s₀ := ⟨hG, hmatch, hτ, hτ1, hC, ha⟩
  have hW : W ≤ m := by dsimp [W]; omega
  have hside : 2 * m + 1 < R := by omega
  obtain ⟨j, low, havoid⟩ : ∃ (j : Fin 2) (low : Bool), ∀ i ≤ m,
      k < (axis a j + (clipIndex low m W i : ℕ) - axis x j).valMinAbs.natAbs := by
    rcases boundary_clamp a x m k w hm hR hbound with h | h
    · obtain ⟨low, h⟩ := h
      exact ⟨0, low, h⟩
    · obtain ⟨low, h⟩ := h
      exact ⟨1, low, h⟩
  have hterm (S : Finset (Fin 2)) :
      |reflectionTerm G q' a m (centerWeight R m) S -
        reflectionTerm G q a m (centerWeight R m) S| ≤ D := by
    refine (term_boundary H a x m k W S j low hW hside q q' hq hq' hagree havoid
      (by linarith) (hsum R)).trans_eq ?_
    dsimp [D, K]
    push_cast
    ring
  change |reflectedEnergy G q' a m (centerWeight R m) -
    reflectedEnergy G q a m (centerWeight R m)| ≤ _
  unfold reflectedEnergy
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset (Fin 2), D := by
      apply Finset.sum_le_sum
      intro S _
      rw [← mul_sub, abs_mul, abs_pow]
      norm_num
      refine (mul_le_mul_of_nonneg_left (hterm S) (by positivity)).trans ?_
      simpa using mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num) (n := S.card)) hD
    _ ≤ _ := by
      simp [Fintype.card_finset]

end SigmaModel
