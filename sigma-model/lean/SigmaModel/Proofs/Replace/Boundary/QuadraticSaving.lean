module

public import SigmaModel.Proofs.Replace.Boundary.QuadraticAlgebra
public import SigmaModel.Proofs.Replace.Boundary.Routing

/-! CompactReplaceQuadraticSaving, P2:L1411–1424. -/

public section

namespace SigmaModel
open Compact Replace CompactPass Bg.PathGeometry

noncomputable section
namespace ReplaceBoundary

private theorem outside_ends {R : ℕ} [NeZero R] (o : Site R R) (m : ℕ)
    (hm : 1 ≤ m) (e : Bond R) (he : e ∉ insideBonds (ball o m)) :
    e.1 ∉ ball o (m-1) ∧ e.tip ∉ ball o (m-1) := by
  have hstep : siteDist e.1 e.tip ≤ 1 := dist_step_le e
  have hmax := (maxDist_le_dist e.1 e.tip).trans hstep
  have hmax' := (maxDist_le_dist e.tip e.1).trans (by rw [dist_comm])
  have h₁ := ScreenChains.maxDist_triangle o e.1 e.tip
  have h₂ := ScreenChains.maxDist_triangle o e.tip e.1
  simp only [mem_insideBonds, mem_ball_iff] at he ⊢
  omega

private theorem weighted_upper {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (o : Site R R) (m : ℕ) (f : Site R R → Amb 3) :
    (∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff f e‖^2) ≤
      ∑ e : Bond R, ‖diff f e‖^2 := by
  apply Finset.sum_le_sum
  intro e _
  have h : Real.exp (-η*edgeBoxDistance o m e) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  simpa using mul_le_mul_of_nonneg_right h (sq_nonneg ‖diff f e‖)

private theorem weighted_split {R : ℕ} [NeZero R] (η : ℝ) (hη : 0 < η)
    (o : Site R R) (m : ℕ) (hm : 1 ≤ m) (q v : Config (Site R R) 3)
    (h : ∀ y ∉ ball o (m-1), v y = q y) :
    (∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff (Replace.ambient v) e‖^2) ≤
      (∑ e ∈ insideBonds (ball o m), chord v e ^ 2) + exteriorTail η q o m := by
  classical
  let S := insideBonds (ball o m)
  have he : ∑ e ∈ Finset.univ \ S, Real.exp (-η*edgeBoxDistance o m e) *
      ‖diff (Replace.ambient v) e‖^2 = exteriorTail η q o m := by
    unfold exteriorTail
    apply Finset.sum_congr rfl
    intro e he
    have hends := outside_ends o m hm e (Finset.mem_sdiff.mp he).2
    simp [diff, Replace.ambient, h _ hends.1, h _ hends.2, chord, norm_sub_rev]
  rw [← Finset.sum_sdiff (Finset.subset_univ S), he, add_comm]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro e _
  have h₁ : Real.exp (-η*edgeBoxDistance o m e) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have heq : ‖diff (Replace.ambient v) e‖ = chord v e := by
    simp [diff, Replace.ambient, chord, norm_sub_rev]
  rw [heq]
  simpa using mul_le_mul_of_nonneg_right h₁ (sq_nonneg (chord v e))

private theorem cross_bound {R : ℕ} [NeZero R] {c C rate : ℝ}
    {K : Matrix (Site R R) (Site R R) ℝ} (hK : IsQuadratic c C rate K)
    (hc : 0 < c) (hC : 0 < C) (hr : 0 < rate)
    (o : Site R R) (m : ℕ) (z v : Site R R → Amb 3)
    (hz : ∀ x ∉ ball o m, z x = 0) :
    let η := rate/4
    let D := 2/η^2 * (CompactMargins.expMass η)^2
    let t := c/(C*D)
    |pairForm K z v| ≤ c/2 * (∑ e : Bond R, ‖diff z e‖^2) +
      C*D/(2*t) * ∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff v e‖^2 := by
  let η := rate/4
  let D := 2/η^2 * (CompactMargins.expMass η)^2
  let t := c/(C*D)
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < D := by dsimp [D]; positivity [CompactMargins.expMass_pos hη]
  have ht : 0 < t := by dsimp [t]; positivity
  let A := fun f : Site R R → Amb 3 => ∑ x, ∑ y,
    if x ∈ ball o m ∨ y ∈ ball o m then
      Real.exp (-8*η*siteDist x y) * ‖f x - f y‖^2 else 0
  have hA (f : Site R R → Amb 3) : A f ≤ D *
      ∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff f e‖^2 :=
    weighted_pair_routing η hη o m f
  have hpair (x y : Site R R) :
      |K x y * inner ℝ (z x-z y) (v x-v y)| ≤
        C * (if x ∈ ball o m ∨ y ∈ ball o m then
          Real.exp (-8*η*siteDist x y) * (t*‖z x-z y‖^2 + t⁻¹*‖v x-v y‖^2)
          else 0) := by
    split
    · rw [abs_mul]
      have hk := hK.2.2.2 x y
      rw [show -2*rate*siteDist x y = -8*η*siteDist x y by dsimp [η]; ring] at hk
      have hi := abs_real_inner_le_norm (z x-z y) (v x-v y)
      calc
        _ ≤ (C*Real.exp (-8*η*siteDist x y)) * (‖z x-z y‖*‖v x-v y‖) :=
          mul_le_mul hk hi (abs_nonneg _) (by positivity)
        _ ≤ _ := by
          rw [← mul_assoc C (Real.exp _)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hh : 2*‖z x-z y‖*‖v x-v y‖ ≤ t*‖z x-z y‖^2 + t⁻¹*‖v x-v y‖^2 := by
            apply (le_of_mul_le_mul_right _ ht)
            have he : t⁻¹*t = 1 := inv_mul_cancel₀ ht.ne'
            rw [add_mul, mul_assoc t⁻¹, mul_comm (‖v x-v y‖^2) t, ← mul_assoc, he, one_mul]
            nlinarith [sq_nonneg (t*‖z x-z y‖-‖v x-v y‖)]
          nlinarith [mul_nonneg (norm_nonneg (z x-z y)) (norm_nonneg (v x-v y))]
    · rename_i h
      push Not at h
      simp [hz _ h.1, hz _ h.2]
  have hsum : |pairForm K z v| ≤ C/2*(t*A z + t⁻¹*A v) := by
    rw [pairForm_difference hK.1 hK.2.1, abs_div, abs_neg, abs_of_pos (by norm_num : 0 < (2:ℝ))]
    have hs := Finset.abs_sum_le_sum_abs (fun x : Site R R => ∑ y, K x y *
      inner ℝ (z x-z y) (v x-v y)) Finset.univ
    have hh : |∑ x, ∑ y, K x y * inner ℝ (z x-z y) (v x-v y)| ≤
        ∑ x, ∑ y, |K x y * inner ℝ (z x-z y) (v x-v y)| :=
      hs.trans (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    have hh' := hh.trans (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpair x y)
    have he : (∑ x : Site R R, ∑ y : Site R R, C *
        (if x ∈ ball o m ∨ y ∈ ball o m then
          Real.exp (-8*η*siteDist x y) * (t*‖z x-z y‖^2 + t⁻¹*‖v x-v y‖^2)
          else 0)) = C*(t*A z + t⁻¹*A v) := by
      simp only [A, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      split <;> ring
    rw [he] at hh'
    linarith
  refine hsum.trans ?_
  have hz' := (hA z).trans (mul_le_mul_of_nonneg_left (weighted_upper η hη o m z) hD.le)
  have hv := hA v
  have hz'' := mul_le_mul_of_nonneg_left hz' ht.le
  have hv' := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht.le)
  have he : C*t*D = c := by dsimp [t]; field_simp
  change C/2*(t*A z + t⁻¹*A v) ≤ _
  calc
    _ ≤ C/2*(t*(D*∑ e : Bond R, ‖diff z e‖^2) +
        t⁻¹*(D*∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) * ‖diff v e‖^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hz'' hv') (by positivity)
    _ = _ := by
      change C/2 * (t*(D*∑ e : Bond R, ‖diff z e‖^2) +
        t⁻¹*(D*∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e)*‖diff v e‖^2)) =
        c/2*(∑ e : Bond R, ‖diff z e‖^2) +
        C*D/(2*t)*(∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e)*‖diff v e‖^2)
      rw [← he]
      ring

end ReplaceBoundary

theorem CompactReplaceQuadraticSaving.proof : CompactReplaceQuadraticSaving.Stmt := by
  intro c C rate hc hC hr
  let η := rate/4
  let D := 2/η^2 * (CompactMargins.expMass η)^2
  let t := c/(C*D)
  let B₀ := C*D/(2*t)
  let B := c/2 + B₀
  have hη : 0 < η := by dsimp [η]; positivity
  have hD : 0 < D := by dsimp [D]; positivity [CompactMargins.expMass_pos hη]
  have ht : 0 < t := by dsimp [t]; positivity
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  refine ⟨c/4, B, η, by positivity, by dsimp [B]; positivity, hη, ?_⟩
  intro R inst K hK o m hm _ q v h
  let z := Replace.ambient q - Replace.ambient v
  let S := insideBonds (ball o m)
  let Q := ∑ e ∈ S, chord q e ^ 2
  let V := ∑ e ∈ S, chord v e ^ 2
  let Z := ∑ e : Bond R, ‖diff z e‖^2
  have hz (x : Site R R) (hx : x ∉ ball o m) : z x = 0 := by
    have hx' : x ∉ ball o (m-1) := fun he => hx ((mem_ball_iff o x m).mpr
      (((mem_ball_iff o x (m-1)).mp he).trans (by omega)))
    simp [z, Replace.ambient, h x hx']
  have hcross := ReplaceBoundary.cross_bound hK hc hC hr o m z (Replace.ambient v) hz
  have hcoer := pairForm_coercive hK z
  have henergy := spinQuadratic_difference hK.1 q v
  have hsplit := ReplaceBoundary.weighted_split η hη o m (by omega) q v h
  have hvq : Q ≤ 2*Z+2*V := by
    have hd (e : Bond R) : chord q e ≤ ‖diff z e‖ + chord v e := by
      have he : diff (Replace.ambient q) e =
          diff z e + diff (Replace.ambient v) e := by
        simp only [diff, z, Pi.sub_apply]
        abel
      have hq : chord q e = ‖diff (Replace.ambient q) e‖ := by
        simp [chord, diff, Replace.ambient, norm_sub_rev]
      rw [hq, he]
      exact (norm_add_le _ _).trans_eq (by
        simp [diff, Replace.ambient, chord, norm_sub_rev])
    have hsum : Q ≤ ∑ e ∈ S, (2*‖diff z e‖^2 + 2*chord v e ^ 2) := by
      apply Finset.sum_le_sum
      intro e _
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hd e) 2
      change chord q e ^ 2 ≤ _ at hh
      nlinarith [sq_nonneg (‖diff z e‖-chord v e)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hZ : ∑ e ∈ S, ‖diff z e‖^2 ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun e _ _ => sq_nonneg _)
    dsimp [V]
    linarith
  have htail : 0 ≤ exteriorTail η q o m := Finset.sum_nonneg fun e _ => by positivity
  change 2*c*Z ≤ pairForm K z z at hcoer
  change |pairForm K z (Replace.ambient v)| ≤ c/2*Z +
    B₀*∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e)*‖diff (Replace.ambient v) e‖^2
    at hcross
  change (∑ e : Bond R, Real.exp (-η*edgeBoxDistance o m e) *
    ‖diff (Replace.ambient v) e‖^2) ≤ V + exteriorTail η q o m at hsplit
  change spinQuadratic K q - spinQuadratic K v =
    pairForm K z z / 2 + pairForm K z (Replace.ambient v) at henergy
  change c/4*Q - B*V - B*exteriorTail η q o m ≤ _
  dsimp [B]
  nlinarith [neg_le_abs (pairForm K z (Replace.ambient v)),
    mul_le_mul_of_nonneg_left hsplit hB₀.le,
    mul_le_mul_of_nonneg_left hvq (show 0 ≤ c/4 by positivity),
    mul_nonneg (show 0 ≤ c/2 by positivity) htail]

end
end SigmaModel
