module

public import SigmaModel.Proofs.Drift.MapFolding.SlotRate
public import SigmaModel.Proofs.Drift.VertexFamilies.Local
public import SigmaModel.Proofs.Drift.MapFolding.CoarseTensor

/-!
# Coarse exponential majorants of the anchored action families

L2343–2347 and L2435. The coarse rate is fixed before the fine rate:
the tensor vertices spend the fine rate on distances measured in units
of the block side. Local chart and area vertices are finite.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.DriftVertices SigmaModel.DriftMapFold.CoarseTensor

namespace SigmaModel.DriftMapFold

@[expose] noncomputable def coarseVertexWeight {d n : ℕ} (g : StepGrid) (r : ℝ)
    (J : Fin n → DriftVertexSlot d) : ℝ :=
  Real.exp (r * ∑ i, euclNorm (coarseSlotOffset g (J i)))

theorem coarse_weight_one_le {d n : ℕ} {g : StepGrid} {r : ℝ} (hr : 0 ≤ r)
    (J : Fin n → DriftVertexSlot d) : 1 ≤ coarseVertexWeight g r J :=
  Real.one_le_exp (mul_nonneg hr (Finset.sum_nonneg fun _ _ => ObsTorus.euclNorm_nonneg _))

theorem tensor_coarse_weighted {g : StepGrid} (hg : g.IsLawful)
    {d n : ℕ} {r h B : ℝ} (hr : 0 ≤ r) (hh : r / g.side * (n : ℝ) < h)
    (hB : 0 ≤ B) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : DriftTensor d Lattice (n + 1),
      driftTensorNorm (fun x y => euclNorm (y - x)) h T ≤ ENNReal.ofReal B →
      let b := pushCoefficients (coarseTensorSlots (g := g)) (coarseTensorCoeff T a)
      Summable (fun J => |b J| * coarseVertexWeight g r J) ∧
      (∑' J, |b J| * coarseVertexWeight g r J) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := coarse_tensor_weighted_fine (g := g) (d := d) (n := n)
    (div_nonneg hr (Nat.cast_nonneg g.side)) hh hB a
  let M := Real.exp (2 * r * (↑(n + 1) : ℝ))
  have hM : 0 ≤ M := (Real.exp_pos _).le
  refine ⟨M * C, mul_nonneg hM hC, fun T hT => ?_⟩
  obtain ⟨hs, hsum⟩ := hbound T hT
  let f (p : CoarseTensorIndex g d n) :=
    |coarseTensorCoeff T a p| * coarseVertexWeight g r (coarseTensorSlots p)
  let v (p : CoarseTensorIndex g d n) :=
    |coarseTensorCoeff T a p| * vertexWeight (r / g.side) (coarseTensorSlots p)
  have hle (p : CoarseTensorIndex g d n) : f p ≤ M * v p := by
    unfold f v
    have h := coarse_slot_weight_le_fine hg (coarseTensorSlots p) (fun i => by rfl) hr
    have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (coarseTensorCoeff T a p))
    change |coarseTensorCoeff T a p| * coarseVertexWeight g r (coarseTensorSlots p) ≤
      |coarseTensorCoeff T a p| * (M * vertexWeight (r / g.side) (coarseTensorSlots p)) at h'
    rw [mul_left_comm] at h'
    exact h'
  have hf : Summable f := (hs.mul_left M).of_nonneg_of_le
    (fun p => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hle
  obtain ⟨hb, hb'⟩ := push_weighted (coarseTensorSlots (g := g)) (coarseTensorCoeff T a)
    (coarseVertexWeight g r) (coarse_weight_one_le hr) hf
  refine ⟨hb, hb'.trans ?_⟩
  refine (hf.tsum_le_tsum hle (hs.mul_left M)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum hM

theorem coarse_slot_weight_le_local {d n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    (J : Fin n → DriftVertexSlot d) {r : ℝ} (hr : 0 ≤ r) :
    coarseVertexWeight g r J ≤ Real.exp (2 * r * n) * vertexWeight r J := by
  have hs : (1 : ℝ) ≤ g.side := by exact_mod_cast hg.side_pos
  have h (i : Fin n) : euclNorm (coarseSlotOffset g (J i)) ≤
      euclNorm (driftVertexOffset (J i)) + 2 := by
    cases hi : J i with
    | inl x =>
      simp only [coarseSlotOffset, Sum.elim_inl, driftVertexOffset]
      refine (index_norm_le hg x.1).trans (add_le_add_left ?_ _)
      exact div_le_self (ObsTorus.euclNorm_nonneg _) hs
    | inr x =>
      simp only [coarseSlotOffset, Sum.elim_inr, driftVertexOffset]
      linarith
  unfold coarseVertexWeight vertexWeight
  rw [← Real.exp_add, Real.exp_le_exp]
  have hb := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => h i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hb
  nlinarith only [mul_le_mul_of_nonneg_left hb hr]

theorem local_coarse_weighted {d n : ℕ} {g : StepGrid} (hg : g.IsLawful)
    {r B : ℝ} (hr : 0 ≤ r) {b : (Fin n → DriftVertexSlot d) → ℝ}
    (hb : WeightedBound r B b) :
    Summable (fun J => |b J| * coarseVertexWeight g r J) ∧
      (∑' J, |b J| * coarseVertexWeight g r J) ≤ Real.exp (2 * r * n) * B := by
  let M := Real.exp (2 * r * n)
  have hb' (J : Fin n → DriftVertexSlot d) :
      |b J| * coarseVertexWeight g r J ≤ M * (|b J| * vertexWeight r J) := by
    have h := mul_le_mul_of_nonneg_left (coarse_slot_weight_le_local hg J hr) (abs_nonneg (b J))
    rw [mul_left_comm] at h
    exact h
  have hs := (hb.1.mul_left M).of_nonneg_of_le
    (fun J => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) hb'
  refine ⟨hs, (hs.tsum_le_tsum hb' (hb.1.mul_left M)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb.2 (Real.exp_pos _).le

@[expose] def CoarseVertexBound {d n : ℕ} (g : StepGrid) (r C : ℝ)
    (b : (Fin n → DriftVertexSlot d) → ℝ) : Prop :=
  Summable (fun J => |b J| * coarseVertexWeight g r J) ∧
    (∑' J, |b J| * coarseVertexWeight g r J) ≤ C

theorem coarse_abs_summable {d n : ℕ} {g : StepGrid} {r C : ℝ}
    (hr : 0 ≤ r) {b : (Fin n → DriftVertexSlot d) → ℝ}
    (hb : CoarseVertexBound g r C b) : Summable fun J => |b J| :=
  hb.1.of_nonneg_of_le (fun _ => abs_nonneg _) fun J =>
    le_mul_of_one_le_right (abs_nonneg _) (coarse_weight_one_le hr J)

private theorem coarse_bound_add {d n : ℕ} {g : StepGrid} {r C D : ℝ}
    {b a : (Fin n → DriftVertexSlot d) → ℝ}
    (hb : CoarseVertexBound g r C b) (ha : CoarseVertexBound g r D a) :
    CoarseVertexBound g r (C + D) (fun J => b J + a J) := by
  have h (J : Fin n → DriftVertexSlot d) :
      |b J + a J| * coarseVertexWeight g r J ≤
        |b J| * coarseVertexWeight g r J + |a J| * coarseVertexWeight g r J := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  have hs := (hb.1.add ha.1).of_nonneg_of_le
    (fun J => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) h
  refine ⟨hs, (hs.tsum_le_tsum h (hb.1.add ha.1)).trans ?_⟩
  rw [hb.1.tsum_add ha.1]
  exact add_le_add hb.2 ha.2

/-- The four anchored families at a rate in coarse units that does not shrink
with the fine localization rate. -/
theorem coarse_action_families {g : StepGrid} {A : ℕ → ℝ} (hg : g.IsRegular A)
    (d : ℕ) {r h B : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hside : r / g.side * 5 < h) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : DriftTensors d Lattice,
      IsDriftTensor h T.F → IsDriftTensor h T.G →
      driftTensorNorm (fun x y => euclNorm (y - x)) h T.F ≤ ENNReal.ofReal B →
      driftTensorNorm (fun x y => euclNorm (y - x)) h T.G ≤ ENNReal.ofReal B →
      ∃ b₂ b₄ b₄' b₆, CoarseVertexBound (n := 2) g r C b₂ ∧
        CoarseVertexBound (n := 4) g r C b₄ ∧ CoarseVertexBound (n := 4) g r C b₄' ∧
        CoarseVertexBound (n := 6) g r C b₆ ∧
        ∀ {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y]
          [DecidableEq X] (P : Periods X) (Q : Periods Y), P.IsCoarse g Q →
          ∀ (u : X → Amb d) (v : Y → Amb d),
            driftActionTerms (driftAverageMatrix g P Q) (T.fold P) u v =
              (familySum g P Q b₂ u v + familySum g P Q b₄ u v,
                familySum g P Q b₄' u v + familySum g P Q b₆ u v) := by
  have h₄ : r / g.side * (3 : ℝ) < h := by
    linarith [div_nonneg hr.le (Nat.cast_nonneg g.side)]
  obtain ⟨C₂, hC₂, b₂, hb₂, he₂⟩ := area_two_family hg.lawful d hr.le
  obtain ⟨Ca, hCa, ba, hba, hea⟩ := area_four_family hg.lawful d hr.le
  obtain ⟨C₄, hC₄, b₄, hb₄, he₄⟩ := chart_family hg d 4 hr.le
  obtain ⟨C₆, hC₆, b₆, hb₆, he₆⟩ := chart_family hg d 6 hr.le
  obtain ⟨Ct, hCt, hTt⟩ := tensor_coarse_weighted (d := d) (n := 3)
    hg.lawful hr.le h₄ hB (1 / 24)
  obtain ⟨Cu, hCu, hTu⟩ := tensor_coarse_weighted (d := d) (n := 5)
    hg.lawful hr.le hside hB (1 / 720)
  let M (n : ℕ) := Real.exp (2 * r * n)
  let C := 1 + M 2 * C₂ + M 4 * Ca + M 4 * C₄ + M 6 * C₆ + Ct + Cu
  have hn₂ : 0 ≤ M 2 * C₂ := mul_nonneg (Real.exp_pos _).le hC₂
  have hna : 0 ≤ M 4 * Ca := mul_nonneg (Real.exp_pos _).le hCa
  have hn₄ : 0 ≤ M 4 * C₄ := mul_nonneg (Real.exp_pos _).le hC₄
  have hn₆ : 0 ≤ M 6 * C₆ := mul_nonneg (Real.exp_pos _).le hC₆
  refine ⟨C, by dsimp only [C]; linarith, fun T hF hG hNF hNG => ?_⟩
  let bt := pushCoefficients (coarseTensorSlots (g := g)) (coarseTensorCoeff T.F (1 / 24))
  let bu := pushCoefficients (coarseTensorSlots (g := g)) (coarseTensorCoeff T.G (1 / 720))
  have hb₂' : CoarseVertexBound g r (M 2 * C₂) b₂ := local_coarse_weighted hg.lawful hr.le hb₂
  have hba' : CoarseVertexBound g r (M 4 * Ca) ba := local_coarse_weighted hg.lawful hr.le hba
  have hb₄' : CoarseVertexBound g r (M 4 * C₄) b₄ := local_coarse_weighted hg.lawful hr.le hb₄
  have hb₆' : CoarseVertexBound g r (M 6 * C₆) b₆ := local_coarse_weighted hg.lawful hr.le hb₆
  have hbt : CoarseVertexBound g r Ct bt := hTt T.F hNF
  have hbu : CoarseVertexBound g r Cu bu := hTu T.G hNG
  have hct := coarse_bound_add hbt hb₄'
  have hcu := coarse_bound_add hbu hb₆'
  let extend {n : ℕ} {K : ℝ} {b : (Fin n → DriftVertexSlot d) → ℝ}
      (hb : CoarseVertexBound g r K b) (hle : K ≤ C) : CoarseVertexBound g r C b :=
    ⟨hb.1, hb.2.trans hle⟩
  refine ⟨b₂, bt + b₄, ba, bu + b₆, extend hb₂' (by dsimp only [C]; linarith),
    extend hct (by dsimp only [C]; linarith), extend hba' (by dsimp only [C]; linarith),
    extend hcu (by dsimp only [C]; linarith), ?_⟩
  intro X Y _ _ _ _ _ P Q hPQ u v
  obtain ⟨_, _, hwt⟩ := coarse_tensor_weighted_fine (g := g) (d := d) (n := 3) le_rfl
    (by simpa using hh : (0 : ℝ) * (3 : ℝ) < h) hB (1 / 24)
  obtain ⟨_, _, hwu⟩ := coarse_tensor_weighted_fine (g := g) (d := d) (n := 5) le_rfl
    (by simpa using hh : (0 : ℝ) * (5 : ℝ) < h) hB (1 / 720)
  have hst : Summable (fun p : CoarseTensorIndex g d 3 => |coarseTensorCoeff T.F (1 / 24) p|) := by
    have hs := (hwt T.F hNF).1
    simpa only [vertexWeight, zero_mul, Real.exp_zero, mul_one] using hs
  have hsu : Summable (fun p : CoarseTensorIndex g d 5 => |coarseTensorCoeff T.G (1 / 720) p|) := by
    have hs := (hwu T.G hNG).1
    simpa only [vertexWeight, zero_mul, Real.exp_zero, mul_one] using hs
  have e₄ := coarse_tensor_family_eval hg.lawful hPQ hh hB T.F hF hNF (1 / 24) hst u v
  have e₆ := coarse_tensor_family_eval hg.lawful hPQ hh hB T.G hG hNG (1 / 720) hsu u v
  change familySum g P Q bt u v = _ at e₄
  change familySum g P Q bu u v = _ at e₆
  change _ = (familySum g P Q b₂ u v + familySum g P Q (fun J => bt J + b₄ J) u v,
    familySum g P Q ba u v + familySum g P Q (fun J => bu J + b₆ J) u v)
  rw [family_add g P Q bt b₄ (coarse_abs_summable hr.le hbt)
      (coarse_abs_summable hr.le hb₄') u v,
    family_add g P Q bu b₆ (coarse_abs_summable hr.le hbu)
      (coarse_abs_summable hr.le hb₆') u v,
    he₂ P Q hPQ u v, hea P Q hPQ u v, he₄ P Q u v, he₆ P Q u v, e₄, e₆]
  unfold driftActionTerms DriftTensors.fold
  apply Prod.ext <;> dsimp <;> ring

end SigmaModel.DriftMapFold
