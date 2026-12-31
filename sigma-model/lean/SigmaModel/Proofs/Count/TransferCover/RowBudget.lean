module

public import SigmaModel.Proofs.Count.TransferCover.AffineChange
public import SigmaModel.Proofs.Count.TransferCover.SlopeDifference

/-! Absolute anchor-row budgets for the restoration mask changes
(L7005–L7027). -/

public section

namespace SigmaModel.CountTransferCover

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

abbrev PlaneKey := Finset Lattice × Finset (EdgeOf Lattice)

/-- Absolute summability and bounds of the component rows of one
restoration. -/
structure RestorationRows (R : Restoration 𝕜 n) (B : ℝ) : Prop where
  val : ∀ Y, (Summable fun k : PlaneKey => ‖R.testValue (R.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testValue (R.raw Y k.1 k.2)‖) ≤ B
  slope : ∀ μ Y, (Summable fun k : PlaneKey => ‖R.testSlope μ Y (R.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testSlope μ Y (R.raw Y k.1 k.2)‖) ≤ B
  energy : ∀ Y V, (Summable fun k : PlaneKey => ‖R.energyRaw Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey, ‖R.energyRaw Y k.1 k.2 V‖) ≤ B
  energySlope : ∀ μ Y, (Summable fun k : PlaneKey =>
    ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2)‖) ≤ B
  energyChange : ∀ Y V, (Summable fun P => ‖R.energyChange Y P V‖) ∧
    (∑' P, ‖R.energyChange Y P V‖) ≤ B
  poly : ∀ Y V, (Summable fun k : PlaneKey => ‖R.polyRaw R.strength Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey, ‖R.polyRaw R.strength Y k.1 k.2 V‖) ≤ B
  shift : ‖R.shift‖ ≤ B

/-- Absolute differences of the same component rows for two restorations. -/
structure RestorationRowDifferences (R S : Restoration 𝕜 n) (t : ℝ) : Prop where
  val : ∀ Y, (Summable fun k : PlaneKey =>
    ‖R.testValue (R.raw Y k.1 k.2) - S.testValue (S.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testValue (R.raw Y k.1 k.2) - S.testValue (S.raw Y k.1 k.2)‖) ≤ t
  slope : ∀ μ Y, (Summable fun k : PlaneKey =>
    ‖R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey,
      ‖R.testSlope μ Y (R.raw Y k.1 k.2) - S.testSlope μ Y (S.raw Y k.1 k.2)‖) ≤ t
  energy : ∀ Y V, (Summable fun k : PlaneKey =>
    ‖R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey, ‖R.energyRaw Y k.1 k.2 V - S.energyRaw Y k.1 k.2 V‖) ≤ t
  energySlope : ∀ μ Y, (Summable fun k : PlaneKey =>
    ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2) - S.testSlope μ Y (S.energyRaw Y k.1 k.2)‖) ∧
    (∑' k : PlaneKey, ‖R.testSlope μ Y (R.energyRaw Y k.1 k.2) -
      S.testSlope μ Y (S.energyRaw Y k.1 k.2)‖) ≤ t
  energyChange : ∀ Y V, (Summable fun P =>
      ‖R.energyChange Y P V - S.energyChange Y P V‖) ∧
    (∑' P, ‖R.energyChange Y P V - S.energyChange Y P V‖) ≤ t
  poly : ∀ Y V, (Summable fun k : PlaneKey =>
    ‖R.polyRaw R.strength Y k.1 k.2 V - S.polyRaw S.strength Y k.1 k.2 V‖) ∧
    (∑' k : PlaneKey,
      ‖R.polyRaw R.strength Y k.1 k.2 V - S.polyRaw S.strength Y k.1 k.2 V‖) ≤ t
  shift : ‖R.shift - S.shift‖ ≤ t

theorem RestorationRows.slopeRest_summable {R : Restoration 𝕜 n} {B : ℝ}
    (h : RestorationRows R B) (μ : Fin 2) (Y : Lattice) :
    Summable fun k : PlaneKey => ‖R.slopeRest μ Y k.1 k.2‖ := by
  have ha := (h.slope μ Y).1
  have hb := (h.energySlope μ Y).1.mul_left ‖R.shift‖
  refine (ha.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  unfold Restoration.slopeRest
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _))

/-- The counterterm row is absolutely summable on every configuration. -/
theorem RestorationRows.counter_summable {R : Restoration 𝕜 n} {B : ℝ}
    (h : RestorationRows R B) (Y : Lattice) (V : Config Lattice n) :
    Summable fun k : PlaneKey => ‖R.counter Y k.1 k.2 V‖ := by
  let f (k : PlaneKey) := ‖R.testValue (R.raw Y k.1 k.2)‖
  let g (k : PlaneKey) := 2 * ∑ μ, ‖R.slopeRest μ Y k.1 k.2‖
  let c (k : PlaneKey) := ‖R.shift‖ * ‖R.energyRaw Y k.1 k.2 V‖
  let d (k : PlaneKey) := ‖R.polyRaw R.strength Y k.1 k.2 V‖
  have hg : Summable g := (summable_sum (fun μ (_ : μ ∈ Finset.univ) =>
    h.slopeRest_summable μ Y)).mul_left 2
  have hc : Summable c := (h.energy Y V).1.mul_left _
  have hf : Summable f := (h.val Y).1
  have hd : Summable d := (h.poly Y V).1
  refine (((hf.add hg).add hc).add hd).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  have hg' : ‖∑ μ, R.slopeRest μ Y k.1 k.2 * (axisSquare μ Y V : 𝕜)‖ ≤ g k := by
    refine (norm_sum_le _ _).trans ?_
    unfold g
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro μ _
    have haxis : ‖(axisSquare μ Y V : 𝕜)‖ ≤ 2 := by
      rw [RCLike.norm_ofReal, abs_of_nonneg (axisSquare_le_two μ Y V).1]
      exact (axisSquare_le_two μ Y V).2
    calc
      _ ≤ ‖R.slopeRest μ Y k.1 k.2‖ * ‖(axisSquare μ Y V : 𝕜)‖ := norm_mul_le _ _
      _ ≤ ‖R.slopeRest μ Y k.1 k.2‖ * 2 :=
        mul_le_mul_of_nonneg_left haxis (norm_nonneg _)
      _ = _ := mul_comm _ _
  unfold Restoration.counter
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hg')) (norm_mul_le _ _))) le_rfl)

/-- The affine component of the mask-change row is absolutely summable. -/
theorem RestorationRows.affineChange_summable {R : Restoration 𝕜 n} {B : ℝ}
    (h : RestorationRows R B) (Y : Lattice) (V : Config Lattice n) :
    Summable fun k : PlaneKey => ‖R.affineChangeContribution Y k.1 k.2 V‖ := by
  have hf := (h.val Y).1
  have hg := (summable_sum (fun μ (_ : μ ∈ Finset.univ) =>
    h.slopeRest_summable μ Y)).mul_left (2 : ℝ)
  exact (hf.add hg).of_nonneg_of_le (fun _ => norm_nonneg _) fun k =>
    R.affineChangeContribution_abs_le Y k.1 k.2 V

/-- Absolute summability of the full mask-change row before folding. -/
theorem RestorationRows.restChange_summable {R : Restoration 𝕜 n} {B : ℝ}
    (h : RestorationRows R B) (Y : Lattice) (V : Config Lattice n) :
    Summable fun P => ‖R.restChange Y P V‖ := by
  let f := fun k : PlaneKey => ‖R.affineChangeContribution Y k.1 k.2 V‖
  have hf : Summable f := h.affineChange_summable Y V
  have ha : Summable fun P => ∑' E, f (P, E) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hf |>.2
  have hb := (h.energyChange Y V).1.mul_left ‖R.shift‖
  refine (ha.add hb).of_nonneg_of_le (fun _ => norm_nonneg _) fun P => ?_
  unfold Restoration.restChange
  change ‖(∑' E, R.affineChangeContribution Y P E V) + R.shift * R.energyChange Y P V‖ ≤ _
  exact (norm_add_le _ _).trans
    (add_le_add (norm_tsum_le_tsum_norm (hf.prod_factor P)) (norm_mul_le _ _))

theorem RestorationRowDifferences.slopeRest_budget {R S : Restoration 𝕜 n} {B t : ℝ}
    (hR : RestorationRows R B) (hS : RestorationRows S B)
    (h : RestorationRowDifferences R S t) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (μ : Fin 2) (Y : Lattice) :
    (Summable fun k : PlaneKey => ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖) ∧
      (∑' k : PlaneKey, ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖) ≤
        (1 + 2 * B) * t := by
  obtain ⟨ha, hab⟩ := h.slope μ Y
  obtain ⟨hb, hbb⟩ := hR.energySlope μ Y
  obtain ⟨hc, hcb⟩ := h.energySlope μ Y
  obtain ⟨hs, hsum⟩ := R.slopeRest_sub_sum_le S μ Y ha hb hc
  refine ⟨hs, hsum.trans ?_⟩
  have h1 := mul_le_mul h.shift hbb (tsum_nonneg fun _ => norm_nonneg _) ht
  have h2 := mul_le_mul hS.shift hcb (tsum_nonneg fun _ => norm_nonneg _) hB
  linarith [hab, h1, h2]

/-- The complete plane counterterm difference has a uniform absolute row
bound in terms of the component budgets. -/
theorem RestorationRowDifferences.counter_budget {R S : Restoration 𝕜 n} {B t : ℝ}
    (hR : RestorationRows R B) (hS : RestorationRows S B)
    (h : RestorationRowDifferences R S t) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (Y : Lattice) (V : Config Lattice n) :
    (Summable fun k : PlaneKey => ‖R.counter Y k.1 k.2 V - S.counter Y k.1 k.2 V‖) ∧
      (∑' k : PlaneKey, ‖R.counter Y k.1 k.2 V - S.counter Y k.1 k.2 V‖) ≤
        (6 + 10 * B) * t := by
  have hs (μ : Fin 2) := h.slopeRest_budget hR hS hB ht μ Y
  obtain ⟨ha, hab⟩ := h.val Y
  obtain ⟨hc, hcb⟩ := hR.energy Y V
  obtain ⟨hd, hdb⟩ := h.energy Y V
  obtain ⟨hf, hfb⟩ := h.poly Y V
  obtain ⟨hh, hsum⟩ := R.counter_sub_sum_le S Y V ha (fun μ => (hs μ).1) hc hd hf
  have hsb : (∑ μ : Fin 2, ∑' k : PlaneKey,
      ‖R.slopeRest μ Y k.1 k.2 - S.slopeRest μ Y k.1 k.2‖) ≤
        2 * ((1 + 2 * B) * t) := by
    refine (Finset.sum_le_sum (fun μ _ => (hs μ).2)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have h1 := mul_le_mul h.shift hcb (tsum_nonneg fun _ => norm_nonneg _) ht
  have h2 := mul_le_mul hS.shift hdb (tsum_nonneg fun _ => norm_nonneg _) hB
  exact ⟨hh, hsum.trans (by linarith)⟩

/-- The complete plane mask-change difference has a uniform absolute row
bound in terms of the same component budgets. -/
theorem RestorationRowDifferences.restChange_budget {R S : Restoration 𝕜 n} {B t : ℝ}
    (hR : RestorationRows R B) (hS : RestorationRows S B)
    (h : RestorationRowDifferences R S t) (hB : 0 ≤ B) (ht : 0 ≤ t)
    (hsym : R.sym = S.sym) (hu : R.u = S.u)
    (Y : Lattice) (V : Config Lattice n) :
    (Summable fun P => ‖R.restChange Y P V - S.restChange Y P V‖) ∧
      (∑' P, ‖R.restChange Y P V - S.restChange Y P V‖) ≤
        (6 + 10 * B) * t := by
  let f (k : PlaneKey) := ‖R.affineChangeContribution Y k.1 k.2 V -
    S.affineChangeContribution Y k.1 k.2 V‖
  let a (k : PlaneKey) := ‖R.testValue (R.raw Y k.1 k.2) -
    S.testValue (S.raw Y k.1 k.2)‖
  let b (μ : Fin 2) (k : PlaneKey) := ‖R.slopeRest μ Y k.1 k.2 -
    S.slopeRest μ Y k.1 k.2‖
  obtain ⟨ha, hab⟩ := h.val Y
  have hs (μ : Fin 2) := h.slopeRest_budget hR hS hB ht μ Y
  have hb : Summable (fun k => ∑ μ, b μ k) :=
    summable_sum (fun μ _ => (hs μ).1)
  have hdom (k : PlaneKey) : f k ≤ a k + 2 * ∑ μ, b μ k :=
    R.affineChangeContribution_sub_le S hsym hu Y k.1 k.2 V
  have hf : Summable f := (ha.add (hb.mul_left 2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hdom
  have hsb : (∑ μ : Fin 2, ∑' k, b μ k) ≤ 2 * ((1 + 2 * B) * t) := by
    refine (Finset.sum_le_sum (fun μ _ => (hs μ).2)).trans_eq ?_
    simp [Finset.sum_const, nsmul_eq_mul]
  have hfb : (∑' k, f k) ≤ (5 + 8 * B) * t := by
    refine (hf.tsum_le_tsum hdom (ha.add (hb.mul_left 2))).trans ?_
    rw [ha.tsum_add (hb.mul_left 2), hb.tsum_mul_left,
      Summable.tsum_finsetSum (fun μ _ => (hs μ).1)]
    linarith
  obtain ⟨hE, hEb⟩ := hR.energyChange Y V
  obtain ⟨hE', _⟩ := hS.energyChange Y V
  obtain ⟨hD, hDb⟩ := h.energyChange Y V
  obtain ⟨hh, hsum⟩ := R.restChange_sub_sum_le S Y V
    (hR.affineChange_summable Y V) (hS.affineChange_summable Y V) hE hE'
  have h1 := mul_le_mul h.shift hEb (tsum_nonneg fun _ => norm_nonneg _) ht
  have h2 := mul_le_mul hS.shift hDb (tsum_nonneg fun _ => norm_nonneg _) hB
  exact ⟨hh, hsum.trans (by linarith)⟩

end SigmaModel.CountTransferCover

