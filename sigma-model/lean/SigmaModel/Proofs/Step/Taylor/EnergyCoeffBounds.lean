module

public import SigmaModel.Proofs.Step.Taylor.EnergyPair
public import SigmaModel.Proofs.Step.Taylor.PairTail
public import SigmaModel.Proofs.Step.Taylor.PolyGather

/-! Exponential coefficient bounds for the energy pair terms (L2081–L2086). -/

public section

namespace SigmaModel.ModelTaylorAux

open Classical ChangeBoundsProof LocNear

private theorem endWeight_bounds (Y : Lattice) (e : EdgeOf Lattice) :
    0 ≤ coarseEndWeight Periods.plane e Y ∧ coarseEndWeight Periods.plane e Y ≤ 1 := by
  unfold coarseEndWeight
  split_ifs <;> norm_num

private theorem star_card_le {n : ℕ} (R : Restoration ℝ n) (Y : Lattice) :
    (R.star Y).card ≤ 4 := by
  rw [star_eq]
  have h : Finset.univ.biUnion (fun i : Fin 2 => {(Y, i), (Y - unitStep i, i)}) =
      Finset.univ.image (fun p : Fin 2 × Bool =>
        if p.2 then (Y, p.1) else (Y - unitStep p.1, p.1)) := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact ⟨(i, true), by simp⟩
      · exact ⟨(i, false), by simp⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b <;> exact ⟨i, by simp⟩
  rw [h]
  exact Finset.card_image_le.trans (by simp)

@[expose] noncomputable def rootEntry {n : ℕ} (R : Restoration ℝ n)
    (e f : EdgeOf Lattice) : ℝ :=
  R.geom.edge R.lvl (toPlane (f.1 - e.1)) e.2 f.2

/-- The exponential coefficient bound implies an absolute finite sum bound at each incident
bond. -/
theorem energyCoeff_sum_le {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {c K : ℝ} (hc : 0 ≤ c) (_hK : 0 ≤ K) (hc₀ : 0 ≤ R.geom.c₀) (hc₁ : R.geom.c₀ ≤ 1)
    (hkernel : KernelLe (fun e f => Periods.plane.dist e.1 f.1) c (rootEntry R) K K)
    (S : Finset (EdgeOf Lattice)) :
    ∑ e ∈ R.star Y, ∑ f ∈ S, ∑ h ∈ S, |energyPairCoeff R Y e f h| ≤ 2 * (1 + K ^ 2) := by
  have hrow (e : EdgeOf Lattice) : ∑ f ∈ S, |rootEntry R e f| ≤ K := by
    calc
      _ ≤ ∑ f ∈ S, Real.exp (c * Periods.plane.dist e.1 f.1) * |rootEntry R e f| := by
        apply Finset.sum_le_sum
        intro f _
        exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
          (mul_nonneg hc (Tools.dist_nonneg _ _ _)))
      _ ≤ ∑' f, Real.exp (c * Periods.plane.dist e.1 f.1) * |rootEntry R e f| := by
        exact (by simpa only [Real.norm_eq_abs] using (hkernel.1 e).1 :
          Summable fun f => Real.exp (c * Periods.plane.dist e.1 f.1) *
            |rootEntry R e f|).sum_le_tsum
            S (fun _ _ => by positivity)
      _ ≤ K := by simpa only [Real.norm_eq_abs] using (hkernel.1 e).2
  have H (e : EdgeOf Lattice) :
      ∑ f ∈ S, ∑ h ∈ S, |energyPairCoeff R Y e f h| ≤ (1 + K ^ 2) / 2 := by
    have hw := endWeight_bounds Y e
    calc
      _ ≤ ∑ f ∈ S, ∑ h ∈ S, (1 / 2 : ℝ) *
          ((if f = e ∧ h = e then R.geom.c₀ else 0) + |rootEntry R e f| * |rootEntry R e h|) := by
        apply Finset.sum_le_sum
        intro f _
        apply Finset.sum_le_sum
        intro h _
        rw [energyPairCoeff, abs_mul, abs_of_nonneg (div_nonneg hw.1 (by norm_num) : 0 ≤
          coarseEndWeight Periods.plane e Y / 2)]
        apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (div_nonneg hw.1 (by norm_num))).trans
        have h₀ : 0 ≤ (if f = e ∧ h = e then R.geom.c₀ else 0) := by split <;> positivity
        rw [abs_of_nonneg h₀, abs_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hw.2]) (by positivity)
      _ = (1 / 2 : ℝ) * ((∑ f ∈ S, ∑ h ∈ S,
          (if f = e ∧ h = e then R.geom.c₀ else 0)) +
          (∑ f ∈ S, |rootEntry R e f|) ^ 2) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, pow_two]
      _ ≤ _ := by
        have hdiag : (∑ f ∈ S, ∑ h ∈ S,
            (if f = e ∧ h = e then R.geom.c₀ else 0)) ≤ 1 := by
          by_cases he : e ∈ S <;> simp [ite_and, he, hc₁]
        have hs := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hrow e) 2
        linarith
  calc
    _ ≤ ∑ _ ∈ R.star Y, (1 + K ^ 2) / 2 := Finset.sum_le_sum fun e _ => H e
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((R.star Y).card : ℝ) ≤ 4 := by exact_mod_cast star_card_le R Y
      nlinarith [mul_le_mul_of_nonneg_right hcard (show 0 ≤ (1 + K ^ 2) / 2 by positivity)]

private theorem incident_distance {n : ℕ} (R : Restoration ℝ n)
    {Y : Lattice} {e : EdgeOf Lattice} (he : e ∈ R.star Y) :
    Periods.plane.dist Y e.1 ≤ 1 := by
  rcases (star_mem R Y e).mp he with h | h
  · rw [h, FormalContraction.plane_dist_eq, sub_self]
    simp [euclNorm]
  · rw [← h, Tools.dist_symm, FormalContraction.plane_dist_eq]
    change euclNorm (e.1 + unitStep e.2 - e.1) ≤ 1
    rw [add_sub_cancel_left, FormalContraction.norm_units]

/-- An omitted energy graph must have a long pair of root displacements. -/
theorem squareGraph_outside_dist {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    (e f h : EdgeOf Lattice) (he : e ∈ R.star Y) (M : ℕ) (hM : 96 ≤ (M : ℝ))
    (hout : ¬ R.squareGraph Y f h ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y)) :
    (M : ℝ) / 32 ≤ Periods.plane.dist e.1 f.1 + Periods.plane.dist e.1 h.1 := by
  let r : Fin 2 → Site 0 0 × Site 0 0 :=
    ![(toPlane (f.1 - Y), toPlane (f.1 + unitStep f.2 - Y)),
      (toPlane (h.1 - Y), toPlane (h.1 + unitStep h.2 - Y))]
  have hlen := graph_outside_length R Y r M (by linarith) hout
  have hs (x : Lattice) : √(sqNorm (toPlane x)) = euclNorm x := by rfl
  have htip (a : EdgeOf Lattice) :
      Periods.plane.dist Y (a.1 + unitStep a.2) ≤ Periods.plane.dist Y a.1 + 1 := by
    have h := Tools.dist_triangle Periods.plane Y a.1 (a.1 + unitStep a.2)
    have ht : Periods.plane.dist a.1 (a.1 + unitStep a.2) = 1 := by
      rw [FormalContraction.plane_dist_eq, add_sub_cancel_left, FormalContraction.norm_units]
    rwa [ht] at h
  have hf := Tools.dist_triangle Periods.plane Y e.1 f.1
  have hh := Tools.dist_triangle Periods.plane Y e.1 h.1
  have hD := incident_distance R he
  have hLf := htip f
  have hLh := htip h
  simp only [polyLength, Fin.sum_univ_two, r, Matrix.cons_val_zero,
    Matrix.cons_val_one, hs, ← FormalContraction.plane_dist_eq] at hlen
  linarith

private theorem energy_row_tail_le {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {c K : ℝ} (hc : 0 ≤ c)
    (hkernel : KernelLe (fun e f => Periods.plane.dist e.1 f.1) c (rootEntry R) K K)
    (S : Finset (EdgeOf Lattice)) (M : ℕ) (hM : 96 ≤ (M : ℝ))
    (e : EdgeOf Lattice) (he : e ∈ R.star Y) :
    (∑ f ∈ S, ∑ h ∈ S,
      if R.squareGraph Y f h ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y) then 0
      else |energyPairCoeff R Y e f h|) ≤
      (1 / 2 : ℝ) * (K ^ 2 * Real.exp (-c * ((M : ℝ) / 32))) := by
  let drop : EdgeOf Lattice × EdgeOf Lattice → Prop :=
    fun p => ¬ R.squareGraph Y p.1 p.2 ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y)
  have hd (p : EdgeOf Lattice × EdgeOf Lattice) (hp : drop p) :
      (M : ℝ) / 32 ≤ Periods.plane.dist e.1 p.1.1 + Periods.plane.dist e.1 p.2.1 :=
    squareGraph_outside_dist R Y e p.1 p.2 he M hM hp
  obtain ⟨hS, hbound⟩ := weighted_pair_tail (rootEntry R e)
    (fun f => Periods.plane.dist e.1 f.1) hc
    (by simpa only [Real.norm_eq_abs] using (hkernel.1 e).1)
    (by simpa only [Real.norm_eq_abs] using (hkernel.1 e).2) drop hd
  calc
    _ ≤ ∑ f ∈ S, ∑ h ∈ S, (1 / 2 : ℝ) *
        (if drop (f,h) then |rootEntry R e f * rootEntry R e h| else 0) := by
      apply Finset.sum_le_sum
      intro f _
      apply Finset.sum_le_sum
      intro h _
      by_cases hh : drop (f,h)
      · have hz : ¬ (f = e ∧ h = e) := by
          intro H
          have hdist := hd (f,h) hh
          obtain ⟨rfl, rfl⟩ := H
          simp [FormalContraction.plane_dist_eq, euclNorm] at hdist
          linarith
        have hw := endWeight_bounds Y e
        have hh' : ¬ R.squareGraph Y f h ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y) := hh
        have hw₀ : 0 ≤ coarseEndWeight Periods.plane e Y / 2 := div_nonneg hw.1 (by norm_num)
        simp only [hh', ite_false, drop, not_false_eq_true, ite_true, energyPairCoeff,
          hz, zero_add, rootEntry, abs_mul, abs_of_nonneg hw₀]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [hw.2]
      · simp [drop] at hh
        simp [hh, drop]
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      let f (p : EdgeOf Lattice × EdgeOf Lattice) :=
        if drop p then |rootEntry R e p.1 * rootEntry R e p.2| else 0
      have hfun : f = (fun p => @ite ℝ (drop p) (Classical.propDecidable _) 
          |rootEntry R e p.1 * rootEntry R e p.2| 0) := by
        funext p
        by_cases hp : drop p <;> simp [f, hp]
      have hf : Summable f := hfun.symm ▸ hS
      have hf₀ (p) : 0 ≤ f p := by dsimp [f]; split <;> positivity
      exact (finite_pair_le_tsum S f hf hf₀).trans (hfun.symm ▸ hbound)

/-- The part of the energy with graphs outside the ball has an exponentially small
absolute coefficient sum, uniformly on every finite set of bond pairs. -/
theorem energyCoeff_tail_le {n : ℕ} (R : Restoration ℝ n) (Y : Lattice)
    {c K : ℝ} (hc : 0 ≤ c) (_hK : 0 ≤ K)
    (hkernel : KernelLe (fun e f => Periods.plane.dist e.1 f.1) c (rootEntry R) K K)
    (S : Finset (EdgeOf Lattice)) (M : ℕ) (hM : 96 ≤ (M : ℝ)) :
    (∑ e ∈ R.star Y, ∑ f ∈ S, ∑ h ∈ S,
      if R.squareGraph Y f h ⊆ Periods.plane.bondsIn (Periods.plane.ball M Y) then 0
      else |energyPairCoeff R Y e f h|) ≤ 2 * K ^ 2 * Real.exp (-c * ((M : ℝ) / 32)) := by
  calc
    _ ≤ ∑ _ ∈ R.star Y, (1 / 2 : ℝ) * (K ^ 2 * Real.exp (-c * ((M : ℝ) / 32))) :=
      Finset.sum_le_sum fun e he => energy_row_tail_le R Y hc hkernel S M hM e he
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((R.star Y).card : ℝ) ≤ 4 := by exact_mod_cast star_card_le R Y
      calc
        _ ≤ 4 * ((1 / 2 : ℝ) * (K ^ 2 * Real.exp (-c * ((M : ℝ) / 32)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = _ := by ring

end SigmaModel.ModelTaylorAux



