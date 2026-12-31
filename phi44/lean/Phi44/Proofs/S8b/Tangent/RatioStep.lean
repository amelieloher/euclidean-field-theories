module

public import Phi44.Proofs.S8b.Shoot.StepApplication
public import Phi44.Proofs.S8b.Tangent.Germ
public import Phi44.Proofs.S8b.Tangent.Quotient
import Mathlib.Tactic.Linarith

/-! Apply the one-step estimates to the same local family and sum the
cancelling errors in paper line 2383. -/

namespace Phi44.Proofs

open Filter Set
open scoped Topology

variable {b Q M : ℕ} [NeZero b] [NeZero Q]

/-- At each step the two adjacent ratios have a common first-order
coefficient. The next-step coordinates are identified by local uniqueness. -/
public theorem tangent_step_ratios {cst : AdmConstants} {s : Stop b cst.θ M}
    {K K' g CM C₂ D l α β : ℝ}
    (hstep : ShootingStepAt b Q cst K 1 K' g CM C₂ D)
    (hl : l ∈ Ioo α β) (hl' : l ∈ Ioo (-1 : ℝ) 1)
    (hu : UniqueFlowCoords b Q M cst.θ g s.sched s.n (Ioo α β))
    {ν r G : ℕ → ℝ → ℝ}
    (hco : IsFlowCoords b Q M cst.θ g s.sched s.n (Ioo α β) ν r G)
    {m : ℕ} (hm : m < s.n)
    (hwin : ∀ l' ∈ Ioo α β, InWindow b m (levelSide Q b M m) cst (s.sched m) K K' g 0
      (flowEnergy b Q M l' g m) (ν m l') (r m l') (G m l'))
    (hz : 0 < zCoord b m (ν m) (r m) l)
    (hder : DerivRemainderLE b m (levelSide Q b M m) cst.ϱ' (ν m l) (s.sched m)
      (bareDeriv b m (fun u => flowEnergy b Q M u g m) l) (K' * G m l * zCoord b m (ν m) (r m) l)) :
    let p := G (m+1) l / G m l - 1
    let q := zCoord b (m+1) (ν (m+1)) (r (m+1)) l / zCoord b m (ν m) (r m) l - 1
    |q - p / 3| ≤ (D + D / 3) * G m l ^ 2 := by
  intro p q
  let a := max α (-1 : ℝ)
  let d := min β 1
  have hh : l ∈ Ioo a d := ⟨max_lt hl.1 hl'.1, lt_min hl.2 hl'.2⟩
  have hsub : Ioo a d ⊆ Ioo α β := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  obtain ⟨v, e, U, _, _, _, hout⟩ :=
    hstep M s m hm 0 a d le_rfl (le_max_right _ _) (hh.1.trans hh.2) (min_le_right _ _)
      (ν m) (r m) (G m) (fun u hu => ⟨by simpa only [one_mul] using (hwin u (hsub hu)).2.2.2.2.1.le,
        hwin u (hsub hu)⟩)
  have heq : ∀ᶠ u in 𝓝 l, (v u,e u,U u) = (ν (m+1) u,r (m+1) u,G (m+1) u) := by
    filter_upwards [Ioo_mem_nhds hh.1 hh.2] with u hu'
    exact (hu (m+1) hm u (hsub hu')).unique (y₁ := (v u,e u,U u))
      (y₂ := (ν (m+1) u,r (m+1) u,G (m+1) u)) (hout u hu').2.1
      (hco (m+1) hm u (hsub hu'))
  have hG : U l = G (m+1) l := congrArg (fun c : ℝ × ℝ × ℝ => c.2.2) heq.self_of_nhds
  have hz' : zCoord b (m+1) v e l = zCoord b (m+1) (ν (m+1)) (r (m+1)) l := by
    have hh : (fun u => v u * e u) =ᶠ[𝓝 l] (fun u => ν (m+1) u * r (m+1) u) := heq.mono fun u hu => congrArg (fun c : ℝ × ℝ × ℝ => c.1 * c.2.1) hu
    unfold zCoord
    rw [hh.deriv_eq]
  let B := betaCoef b m (levelSide Q b M (m+1)) (ν m l) (s.sched m)
  have hw := (hwin l hl).2.2.2.2.1
  have hGstep : |G (m+1) l - (G m l - B * G m l ^ 2)| ≤ D * G m l ^ 3 := by
    have hh := (hout l hh).2.2.2.2.2.2.2.1
    simpa only [hG, zero_mul, add_zero, B] using hh
  have hp : |p + B * G m l| ≤ D * G m l ^ 2 := by
    have he : p + B * G m l = (G (m+1) l - (G m l - B * G m l ^ 2)) / G m l := by
      unfold p
      field_simp [hw.ne']
      ring
    rw [he, abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact hGstep.trans_eq (by ring)
  have hq : |q + B * G m l / 3| ≤ D * G m l ^ 2 := by
    have hh' := ((hout l hh).2.2.2.2.2.2.2.2.2 hz hder).1
    have he : q + B * G m l / 3 = zCoord b (m+1) (ν (m+1)) (r (m+1)) l /
        zCoord b m (ν m) (r m) l - (1 - B * G m l / 3) := by unfold q; ring
    rw [he]
    simpa only [hz', add_zero, B] using hh'
  rw [show q - p / 3 = (q + B * G m l / 3) - (p + B * G m l) / 3 by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  exact (add_le_add hq (div_le_div_of_nonneg_right hp (by norm_num))).trans_eq (by ring)

/-- Use the known coupling ratio bound to control both small increments.
The first-order coefficient can be eliminated before summing. -/
public theorem tangent_quotient_of_cancel {gm z : ℕ → ℝ} {i n : ℕ} {D P B g : ℝ}
    (hi : i ≤ n) (hg : ∀ k ≤ n, 0 < gm k) (hz : ∀ k ≤ n, 0 < z k)
    (hD : 0 ≤ D) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hgm : ∀ k ≤ n, gm k ≤ 2 * g) (hg₁ : 2 * g ≤ 1)
    (hsmall : (P + D) * (2 * g) ≤ 1 / 2)
    (hstep : ∀ k < n,
      let p := gm (k+1) / gm k - 1
      let q := z (k+1) / z k - 1
      |p| ≤ P * gm k ∧ |q - p / 3| ≤ D * gm k ^ 2)
    (hsum : ∑ k ∈ Finset.Icc i n, gm k ^ 2 ≤ B * gm i)
    (hsmall' : (D + 2 * (P + D) ^ 2 + 2 * P ^ 2 / 3) * B * (2 * g) ≤ 1) :
    |z n * gm i ^ (1 / 3 : ℝ) / (z i * gm n ^ (1 / 3 : ℝ)) - 1| ≤
      2 * ((D + 2 * (P + D) ^ 2 + 2 * P ^ 2 / 3) * B) * gm i := by
  have hL : 0 ≤ D + 2 * (P + D) ^ 2 + 2 * P ^ 2 / 3 := by positivity
  have hs : ∑ k ∈ Finset.Ico i n, gm k ^ 2 ≤ B * gm i :=
    (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hk =>
      let ⟨ha,hb⟩ := Finset.mem_Ico.mp hk
      Finset.mem_Icc.mpr ⟨ha,hb.le⟩) (fun k _ _ => sq_nonneg (gm k))).trans hsum
  have hsmall'' := (mul_le_mul_of_nonneg_left (hgm i hi) (mul_nonneg hL hB)).trans hsmall'
  let hb (k : ℕ) := -(gm (k+1) / gm k - 1) / gm k
  refine (tangent_quotient (β := hb) (D := 0) (E := D) (P := P) (Q := P + D)
    hi hg hz ?_ hs (by simpa only [zero_div, add_zero] using hL)
      (by simpa only [zero_div, add_zero] using hsmall'')) |>.trans_eq (by ring)
  intro k _ hkn
  let p := gm (k+1) / gm k - 1
  let q := z (k+1) / z k - 1
  obtain ⟨hp, hq⟩ := hstep k hkn
  have hgk := hg k hkn.le
  have hgk₁ := (hgm k hkn.le).trans hg₁
  have hsq : gm k ^ 2 ≤ gm k := by nlinarith only [mul_nonneg hgk.le (sub_nonneg.mpr hgk₁)]
  have hq' : |q| ≤ (P + D) * gm k := by
    have he := abs_add_le (q - p / 3) (p / 3)
    rw [sub_add_cancel, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at he
    have hz' := add_le_add (hq.trans (mul_le_mul_of_nonneg_left hsq hD))
      (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 3))
    exact he.trans (hz'.trans (by nlinarith only [mul_nonneg hP hgk.le]))
  have hbound := (mul_le_mul_of_nonneg_left (hgm k hkn.le) (add_nonneg hP hD)).trans hsmall
  have hp' : |p| ≤ 1 / 2 := hp.trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) hgk.le).trans hbound)
  have hpB : p + hb k * gm k = 0 := by dsimp [hb, p]; field_simp [hgk.ne']; ring
  have hqB : q + hb k * gm k / 3 = q - p / 3 := by dsimp [hb, p]; field_simp [hgk.ne']; ring
  exact ⟨hp', hq'.trans hbound, hp, hq', by rw [hpB, abs_zero, zero_mul], by rw [hqB]; exact hq⟩

end Phi44.Proofs
