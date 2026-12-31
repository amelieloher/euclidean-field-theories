module

public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.DifferenceBounds
public import SigmaModel.Proofs.Bg.Lattice.GreenBounds.EdgeKernel

/-!
# Summability and the fourth-power edge comparison

These are the first parts of `GreenEnergyAsymptotics.Stmt`. The
two-difference estimate and the period error give L2586–L2589.
-/

public section

open scoped BigOperators Matrix

namespace SigmaModel.Bg.GreenBounds

/-- The plane edge kernel corresponding to a row of the torus edge covariance. -/
@[expose] noncomputable def planeEdge (i : Fin 2) (f : Lattice × Fin 2) : ℝ :=
  greenDiff [(i, false), (f.2, true)] planeGreen f.1

private theorem summable_radius_prod {m : ℕ} (hm : 4 ≤ m) :
    Summable (fun f : Lattice × Fin 2 => 1 / (1 + latticeRadius f.1) ^ m) := by
  have h : Summable (fun _ : Fin 2 => (1 : ℝ)) := Summable.of_finite
  simpa only [mul_one] using
    (summable_inverse_radius hm).mul_of_nonneg h (fun x => by
      have := latticeRadius_nonneg x
      positivity) (fun _ => zero_le_one)

theorem planeEdge_fourth_summable (i : Fin 2) :
    Summable (fun f => planeEdge i f ^ 4) := by
  obtain ⟨C, hC, hc⟩ := GreenDifferenceBounds.proof.2 2 (by decide)
  have h := (summable_radius_prod (m := 8) (by decide)).mul_left (C ^ 4)
  refine h.of_nonneg_of_le (fun _ => by positivity) fun f => ?_
  have hb := (hc [(i, false), (f.2, true)] rfl).1 f.1
  have ht := pow_le_pow_left₀ (abs_nonneg _) hb 4
  change |planeEdge i f| ^ 4 ≤ _ at ht
  rwa [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ planeEdge i f ^ 4), div_pow,
    ← pow_mul, div_eq_mul_one_div] at ht

theorem planeEnergy_square_summable :
    Summable (fun x => greenEnergy id planeGreen x ^ 2) := by
  obtain ⟨C, hC, hc⟩ := GreenDifferenceBounds.proof.2 1 (by decide)
  have h := (summable_inverse_radius (m := 4) (by decide)).mul_left ((4 * C ^ 2) ^ 2)
  refine h.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
  have hP : 0 ≤ greenEnergy id planeGreen x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb : greenEnergy id planeGreen x ≤ 4 * C ^ 2 / (1 + latticeRadius x) ^ 2 := by
    calc
      _ ≤ ∑ u : Fin 2 × Bool, (C / (1 + latticeRadius x)) ^ 2 := by
        apply Finset.sum_le_sum
        intro u _
        have ht := (hc [u] rfl).1 x
        rw [pow_one] at ht
        simpa only [greenEnergy, id_eq, greenDiff, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) ht 2
      _ = _ := by simp [Finset.sum_const, div_pow, mul_div_assoc]
  have ht := pow_le_pow_left₀ hP hb 2
  rwa [div_pow, ← pow_mul, div_eq_mul_one_div] at ht

theorem centeredSite_reduce_of_radius_lt (s : ℕ) [NeZero s] (z : Lattice)
    (hz : latticeRadius z < (s : ℝ) / 2) :
    centeredSite (reduceSite s s z) = z := by
  have h (i : Fin 2) : ((z i : ℤ) : ZMod s).valMinAbs = z i := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, ?_⟩
    have hb := (abs_lt.mp ((abs_coord_le_latticeRadius z i).trans_lt hz))
    constructor
    · exact_mod_cast (show -(s : ℝ) < (z i : ℝ) * 2 by linarith [hb.1])
    · exact_mod_cast (show (z i : ℝ) * 2 ≤ (s : ℝ) by linarith [hb.2])
  ext i
  fin_cases i
  · exact h 0
  · exact h 1

private theorem edge_fourth_diff_bound {a b M E : ℝ} (hM : 0 ≤ M)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hd : |a - b| ≤ E) :
    |a ^ 4 - b ^ 4| ≤ 4 * M ^ 3 * E := by
  have h₁ : |a + b| ≤ 2 * M := (abs_add_le ..).trans (by linarith)
  have h₂ : |a ^ 2 + b ^ 2| ≤ 2 * M ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have ha₂ := pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at ha₂ hb₂
    linarith only [ha₂, hb₂]
  rw [show a ^ 4 - b ^ 4 = (a + b) * (a ^ 2 + b ^ 2) * (a - b) by ring, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity))
    hd (abs_nonneg _) (by positivity)).trans_eq (by ring)

private def centeredEdges (s : ℕ) [NeZero s] (e : Site s s) :
    (Site s s × Fin 2) ↪ (Lattice × Fin 2) where
  toFun f := (centeredSite (f.1 - e), f.2)
  inj' := by
    intro f g h
    have h₁ := congrArg (fun z : Lattice × Fin 2 => reduceSite s s z.1) h
    have h₂ := congrArg Prod.snd h
    change reduceSite s s (centeredSite (f.1 - e)) =
      reduceSite s s (centeredSite (g.1 - e)) at h₁
    rw [reduce_centeredSite, reduce_centeredSite] at h₁
    exact Prod.ext (sub_left_injective h₁) h₂

private theorem centeredEdges_large_of_not_mem (s : ℕ) [NeZero s] (e : Site s s)
    (f : Lattice × Fin 2) (hf : f ∉ Finset.univ.map (centeredEdges s e)) :
    (s : ℝ) / 2 ≤ latticeRadius f.1 := by
  classical
  by_contra! hn
  apply hf
  refine Finset.mem_map.mpr ⟨(reduceSite s s f.1 + e, f.2), Finset.mem_univ _, ?_⟩
  exact Prod.ext (by
    change centeredSite (reduceSite s s f.1 + e - e) = f.1
    rw [add_sub_cancel_right, centeredSite_reduce_of_radius_lt s f.1 hn]) rfl

/-- Uniform fourth-power comparison for a fixed row of the edge covariance. -/
theorem edge_fourth_power_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ) [NeZero s], 3 ≤ s →
      let D := siteGradient s s
      let G : Matrix (Site s s) (Site s s) ℝ := fun x y => torusGreen (y - x)
      ∀ e, |(∑ f, (D * G * Dᵀ) e f ^ 4) - ∑' f, planeEdge e.2 f ^ 4| ≤ C / (s : ℝ) ^ 2 := by
  classical
  obtain ⟨B, hB, hb⟩ := GreenDifferenceBounds.proof.2 2 (by decide)
  let W (f : Lattice × Fin 2) : ℝ := 1 / (1 + latticeRadius f.1) ^ 6
  have hW : Summable W := summable_radius_prod (by decide)
  have hw (f : Lattice × Fin 2) : 0 ≤ W f := by
    have := latticeRadius_nonneg f.1
    dsimp [W]
    positivity
  have hw₀ : 0 ≤ ∑' f, W f := tsum_nonneg hw
  let C := 8 * B ^ 4 * (1 + ∑' f, W f)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro s _ hs D G e
  let E := centeredEdges s e.1
  let S : Finset (Lattice × Fin 2) := Finset.univ.map E
  let P (f : Lattice × Fin 2) : ℝ := planeEdge e.2 f ^ 4
  let T (f : Site s s × Fin 2) : ℝ := (D * G * Dᵀ) e f ^ 4
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
  let c := 4 * B ^ 4 / (s : ℝ) ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hi (f : Site s s × Fin 2) : |T f - P (E f)| ≤ c * W (E f) := by
    let z := centeredSite (f.1 - e.1)
    let us := [(e.2, false), (f.2, true)]
    let gs := fun y => torusGreen (reduceSite s s y)
    have hz := reduce_centeredSite s (f.1 - e.1)
    have hed := edgeCovariance_diff s e f z hz
    change |(D * G * Dᵀ) e f ^ 4 - P (E f)| ≤ _
    change (D * G * Dᵀ) e f = greenDiff us gs z at hed
    rw [hed]
    change |greenDiff us gs z ^ 4 - greenDiff us planeGreen z ^ 4| ≤
      c * (1 / (1 + latticeRadius z) ^ 6)
    have hbase := (hb us rfl).1 z
    have hh := (hb us rfl).2 s hs (f.1 - e.1)
    have hR := latticeRadius_nonneg z
    have herr := hh.2
    change |greenDiff us (fun y => gs y - planeGreen y) z| ≤ _ at herr
    rw [greenDiff_sub] at herr
    refine (edge_fourth_diff_bound (by positivity) hh.1 hbase herr).trans_eq ?_
    dsimp [c]
    rw [div_pow, ← pow_mul]
    ring
  have hFinite : |(∑ f, T f) - ∑ f ∈ S, P f| ≤ c * (∑' f, W f) := by
    dsimp only [S]
    rw [Finset.sum_map, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun f _ => hi f).trans ?_)
    rw [← Finset.mul_sum, ← Finset.sum_map]
    exact mul_le_mul_of_nonneg_left (hW.sum_le_tsum _ fun f _ => hw f) hc
  have hTail (f : {f : Lattice × Fin 2 // f ∉ S}) : P f.1 ≤ c * W f.1 := by
    have hR := latticeRadius_nonneg f.1.1
    have hl := centeredEdges_large_of_not_mem s e.1 f.1 f.property
    have hh := (hb [(e.2, false), (f.1.2, true)] rfl).1 f.1.1
    have hp : P f.1 ≤ B ^ 4 / (1 + latticeRadius f.1.1) ^ 8 := by
      change |planeEdge e.2 f.1| ≤ _ at hh
      simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ planeEdge e.2 f.1 ^ 4 by positivity),
        div_pow, ← pow_mul] using pow_le_pow_left₀ (abs_nonneg _) hh 4
    refine hp.trans ?_
    dsimp only [c, W]
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : (s : ℝ) ^ 2 ≤ 4 * (1 + latticeRadius f.1.1) ^ 2 := by
      have ht := pow_le_pow_left₀ hs₀.le
        (show (s : ℝ) ≤ 2 * (1 + latticeRadius f.1.1) by linarith only [hl]) 2
      simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using ht
    calc
      _ = (B ^ 4 * (1 + latticeRadius f.1.1) ^ 6) * (s : ℝ) ^ 2 := by ring
      _ ≤ (B ^ 4 * (1 + latticeRadius f.1.1) ^ 6) *
          (4 * (1 + latticeRadius f.1.1) ^ 2) := mul_le_mul_of_nonneg_left hcast (by positivity)
      _ = _ := by ring
  have hP : Summable P := planeEdge_fourth_summable e.2
  have hRest : |(∑ f ∈ S, P f) - ∑' f, P f| ≤ c * (∑' f, W f) := by
    rw [← hP.sum_add_tsum_subtype_compl S, sub_add_cancel_left, abs_neg]
    rw [abs_of_nonneg (tsum_nonneg (fun f => by dsimp [P]; positivity))]
    refine (Summable.tsum_le_tsum hTail (hP.subtype _) ((hW.subtype _).mul_left c)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (Summable.tsum_subtype_le W (fun f => f ∉ S) hw hW) hc
  change |(∑ f, T f) - ∑' f, P f| ≤ _
  have hsum :
      |(∑ f, T f) - ∑' f, P f| ≤ |(∑ f, T f) - ∑ f ∈ S, P f| +
        |(∑ f ∈ S, P f) - ∑' f, P f| := abs_sub_le _ _ _
  refine hsum.trans ((add_le_add hFinite hRest).trans ?_)
  dsimp [c, C]
  simp only [div_eq_mul_inv]
  have h := mul_nonneg (pow_nonneg hB.le 4)
    (inv_nonneg.mpr (sq_nonneg (s : ℝ)))
  nlinarith only [h]

end SigmaModel.Bg.GreenBounds
