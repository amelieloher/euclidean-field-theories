module

public import SigmaModel.Proofs.Step.Orbit.Composition
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation
public import SigmaModel.Proofs.Bg.Sphere.Shortest.Smooth

/-! The relative rotation used in L1826–L1835. Its action differs from the subtraction
of the anchor by a product of two small jet budgets. -/

public section

namespace SigmaModel.Orbit

open Bg LiftFlatScore Filter Set
open scoped Topology

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem rotation_comp_positive {r : ℕ} {n : ℕ} (e : Sph n)
    {a : D → Sph n} {x : D} {A : ℝ}
    (ha : JetAt r (fun z => (a z : Amb n) - e) x A) :
    ContDiffAt ℝ r (fun z => ((a z : Amb n), (e : Amb n))) x ∧
      ∀ j ≤ r, 0 < j →
        ‖iteratedFDeriv ℝ j (fun z => ((a z : Amb n), (e : Amb n))) x‖ ≤ A := by
  have hs : ContDiffAt ℝ r (fun z => (a z : Amb n)) x := by
    have he : (fun z => (a z : Amb n)) = fun z => ((a z : Amb n) - e) + e := by
      funext z
      abel
    rw [he]
    exact ha.smooth.add contDiffAt_const
  refine ⟨hs.prodMk contDiffAt_const, fun j hj hjp => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast hj
  have hconst : iteratedFDeriv ℝ j (fun _ : D => (e : Amb n)) x = 0 := by
    rw [iteratedFDeriv_const_of_ne (Nat.ne_of_gt hjp), Pi.zero_apply]
  have he : iteratedFDeriv ℝ j (fun z => (a z : Amb n)) x =
      iteratedFDeriv ℝ j (fun z => (a z : Amb n) - e) x := by
    change _ = iteratedFDeriv ℝ j
      ((fun z => (a z : Amb n)) - fun _ => (e : Amb n)) x
    rw [iteratedFDeriv_sub_apply (hs.of_le hj') contDiffAt_const, hconst, sub_zero]
  rw [iteratedFDeriv_prodMk (hs.of_le hj') contDiffAt_const le_rfl]
  apply ContinuousMultilinearMap.opNorm_le_bound ha.nonneg
  intro v
  apply max_le
  · have hb : ‖iteratedFDeriv ℝ j (fun z => (a z : Amb n)) x‖ ≤ A := by
      rw [he]
      exact ha.norm_le j hj
    exact ((iteratedFDeriv ℝ j (fun z => (a z : Amb n)) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hb (by positivity))
  · rw [hconst]
    change ‖(0 : Amb n)‖ ≤ A * ∏ i, ‖v i‖
    rw [norm_zero]
    exact mul_nonneg ha.nonneg (by positivity)

private theorem positive_comp_small {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r j : ℕ} {x : D}
    {f : D → E} {g : E → F} {A B : ℝ}
    (hf : ContDiffAt ℝ r f x) (hg : JetAt r g (f x) B)
    (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (hfd : ∀ k ≤ r, 0 < k → ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hj : j ≤ r) (hjp : 0 < j) :
    ‖iteratedFDeriv ℝ j (g ∘ f) x‖ ≤
      (Fintype.card (OrderedFinpartition j) : ℝ) * B * A := by
  have hcomp := JetAt.comp_order_bound hf hg.smooth (A := fun _ => A) (B := fun _ => B)
    hfd hg.norm_le j hj
  refine hcomp.trans ?_
  have hpos (p : OrderedFinpartition j) : 1 ≤ p.length := by
    by_contra! h
    obtain ⟨i⟩ := Fin.pos_iff_nonempty.mp hjp
    have := ((p.equivSigma).symm i).1.isLt
    omega
  calc
    _ = ∑ p : OrderedFinpartition j, B * A ^ p.length := by simp
    _ ≤ ∑ _ : OrderedFinpartition j, B * A := by
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_of_le_one hA hA1 (hpos p)) hg.nonneg
    _ = _ := by simp [mul_assoc]

private theorem rotation_near_value {n : ℕ} (a e : Sph n) {A : ℝ}
    (hA : A ≤ 1) (ha : ‖(a : Amb n) - e‖ ≤ A) :
    0 ≤ inner ℝ (a : Amb n) (e : Amb n) ∧
      ‖shortestRotation a e - ContinuousLinearMap.id ℝ (Amb n)‖ ≤ A := by
  have hdot : 0 ≤ inner ℝ (a : Amb n) (e : Amb n) := by
    have heq : ‖(a : Amb n) - e‖ ^ 2 =
        2 - 2 * inner ℝ (a : Amb n) (e : Amb n) := by
      rw [norm_sub_sq_real]
      simp
      ring
    nlinarith [norm_nonneg ((a : Amb n) - e)]
  refine ⟨hdot, ?_⟩
  rw [(ShortestRotation.proof n a e (by linarith)).2.2.2.1]
  simpa [Subtype.dist_eq, dist_eq_norm] using ha

/-- Uniform rotation error for a moving unit anchor close to a fixed unit vector. -/
theorem rotation_error_jet (n r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (e : Sph n) (a : D → Sph n) (x : D) (A : ℝ), A ≤ 1 →
      JetAt r (fun z => (a z : Amb n) - e) x A →
      JetAt r (fun z => shortestRotation (a z) e - ContinuousLinearMap.id ℝ (Amb n))
        x (C * A) := by
  let K : Set (Amb n × Amb n) :=
    Metric.closedBall 0 1 ∩ {p | 0 ≤ inner ℝ p.1 p.2}
  let g (p : Amb n × Amb n) := shortestRotation p.1 p.2 -
    ContinuousLinearMap.id ℝ (Amb n)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      (continuous_fst.inner continuous_snd))
  have hg (p : Amb n × Amb n) (hp : p ∈ K) : ContDiffAt ℝ r g p := by
    have hO : IsOpen {p : Amb n × Amb n | -1 < inner ℝ p.1 p.2} :=
      isOpen_lt continuous_const (continuous_fst.inner continuous_snd)
    have hp' : p ∈ {p : Amb n × Amb n | -1 < inner ℝ p.1 p.2} :=
      lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) hp.2
    exact ((ShortestRotationSmooth.proof n).contDiffAt (hO.mem_nhds hp')).of_le
      (by simp) |>.sub contDiffAt_const
  obtain ⟨B, hB, hb⟩ := JetAt.compact hK hg
  let C : ℝ := 1 + ∑ k ∈ Finset.range (r + 1),
    (Fintype.card (OrderedFinpartition k) : ℝ)
  have hC : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨C * B, one_le_mul_of_one_le_of_one_le hC hB, ?_⟩
  intro D _ _ e a x A hA ha
  have hav : ‖(a x : Amb n) - e‖ ≤ A := by
    simpa [norm_iteratedFDeriv_zero] using ha.norm_le 0 (Nat.zero_le r)
  obtain ⟨hdot, hval⟩ := rotation_near_value (a x) e hA hav
  let f : D → Amb n × Amb n := fun z => (a z, e)
  have hfx : f x ∈ K := by
    refine ⟨?_, hdot⟩
    simp [f, Metric.mem_closedBall]
  obtain ⟨hs, hfa⟩ := rotation_comp_positive e ha
  have hga := hb _ hfx
  change JetAt r (g ∘ f) x _
  refine ⟨hga.smooth.comp x hs, fun j hj => ?_⟩
  by_cases hjp : j = 0
  · subst j
    rw [norm_iteratedFDeriv_zero]
    exact hval.trans (le_mul_of_one_le_left ha.nonneg
      (one_le_mul_of_one_le_of_one_le hC hB))
  · have hcomp := positive_comp_small hs hga ha.nonneg hA hfa hj
      (Nat.pos_of_ne_zero hjp)
    have hcard : (Fintype.card (OrderedFinpartition j) : ℝ) ≤ C := by
      dsimp [C]
      have h := Finset.single_le_sum (f := fun k : ℕ =>
        (Fintype.card (OrderedFinpartition k) : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : j < r + 1))
      linarith
    exact hcomp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hB)) ha.nonneg)

/-- Subtracting the moving anchor and then rotating to the fixed pole changes the
difference by the product of the anchor and relative displacement budgets. -/
theorem relative_rotation_error (n r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
      (e : Sph n) (a : D → Sph n) (b : D → Amb n) (x : D) (A B : ℝ), A ≤ 1 →
      JetAt r (fun z => (a z : Amb n) - e) x A →
      JetAt r (fun z => b z - a z) x B →
      JetAt r (fun z => shortestRotation (a z) e (b z) - e - (b z - a z)) x
        (C * A * B) := by
  obtain ⟨C, hC, h⟩ := rotation_error_jet n r
  refine ⟨2 ^ r * C, by positivity, ?_⟩
  intro D _ _ e a b x A B hA ha hb
  have hrot := h e a x A hA ha
  let L := ContinuousLinearMap.id ℝ (Amb n →L[ℝ] Amb n)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hjet := (hrot.bilinear hb L).mono
    (show 2 ^ r * ‖L‖ * (C * A) * B ≤ 2 ^ r * C * A * B by
      calc
        _ ≤ 2 ^ r * 1 * (C * A) * B := by
          gcongr <;> first | exact hb.nonneg | exact hrot.nonneg
        _ = _ := by ring)
  have hav' : ‖(a x : Amb n) - e‖ ≤ A := by
    simpa [norm_iteratedFDeriv_zero] using ha.norm_le 0 (Nat.zero_le r)
  have hav := hav'.trans hA
  have hdot : -1 < inner ℝ (a x : Amb n) (e : Amb n) := by
    have heq : ‖(a x : Amb n) - e‖ ^ 2 =
        2 - 2 * inner ℝ (a x : Amb n) (e : Amb n) := by
      rw [norm_sub_sq_real]
      simp
      ring
    nlinarith [norm_nonneg ((a x : Amb n) - e)]
  have hsa : ContinuousAt (fun z => (a z : Amb n)) x := by
    have he : (fun z => (a z : Amb n)) = fun z => ((a z : Amb n) - e) + e := by
      funext z
      abel
    rw [he]
    exact ha.smooth.continuousAt.add continuousAt_const
  apply hjet.congr
  filter_upwards [continuousAt_const.eventually_lt (hsa.inner continuousAt_const) hdot] with z hz
  have he := (ShortestRotation.proof n (a z) e hz).2.1
  change _ = (shortestRotation (a z : Amb n) (e : Amb n) -
    ContinuousLinearMap.id ℝ (Amb n) : Amb n →L[ℝ] Amb n) (b z - (a z : Amb n))
  rw [_root_.sub_apply, map_sub, he, ContinuousLinearMap.id_apply]

end SigmaModel.Orbit
