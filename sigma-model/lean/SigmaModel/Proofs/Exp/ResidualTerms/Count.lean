module

public import SigmaModel.Proofs.Bg.Polymer.Count.Animals
public import SigmaModel.Statements.Exp.Terms

/-!
# Counting connected supports with a chosen starting block (L1621–L1628)

After the support coefficient pays a fixed price per visited block, the count of
connected sets supplies a bound for arbitrary finite site subsums.
-/

public section

namespace SigmaModel.ResidualWalks

open Classical

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

theorem rooted_count (Δ : ℕ) (hΔ : ∀ x, G.degree x ≤ Δ) (R : Finset V)
    (Y : Finset (V × Finset V)) (j : ℕ)
    (hY : ∀ p ∈ Y, p.1 ∈ p.2 ∧ p.2.card = j ∧ ¬ Disjoint p.2 R ∧
      (G.induce (p.2 : Set V)).Connected) :
    Y.card ≤ R.card * Δ ^ (2 * (j - 1)) * j := by
  obtain ⟨A, hA, hcard⟩ := Bg.TourCount.proof G Δ hΔ R j
  have hsub : Y ⊆ A.biUnion (fun P => P.image (fun o => (o, P))) := by
    intro p hp
    obtain ⟨ho, hcard, hR, hconn⟩ := hY p hp
    apply Finset.mem_biUnion.mpr
    exact ⟨p.2, (hA _).mpr ⟨hcard, hR, hconn⟩,
      Finset.mem_image.mpr ⟨p.1, ho, Prod.eta _⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul A _ j fun P hP => ?_).trans
    (Nat.mul_le_mul_right j hcard)
  exact Finset.card_image_le.trans (le_of_eq ((hA P).mp hP).1)

/-- A geometric bound for all labels with the prescribed site in their widened support. -/
theorem rooted_weight_sum (Δ : ℕ) (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ x, G.degree x ≤ Δ)
    (R : Finset V) (Y : Finset (V × Finset V)) (a : V × Finset V → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hY : ∀ p ∈ Y, p.1 ∈ p.2 ∧ ¬ Disjoint p.2 R ∧
      (G.induce (p.2 : Set V)).Connected)
    (ha : ∀ p ∈ Y, a p ≤ B * (4 * (Δ : ℝ) ^ 2)⁻¹ ^ p.2.card) :
    ∑ p ∈ Y, a p ≤ 2 * B * R.card := by
  let J := Y.image (fun p => p.2.card)
  rw [← Finset.sum_fiberwise_of_maps_to (t := J) (g := fun p => p.2.card)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  have hΔp : 0 < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hΔr : 1 ≤ (Δ : ℝ) := by exact_mod_cast hΔ₁
  have hgeom : Summable fun j : ℕ => B * R.card * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  calc
    _ ≤ ∑ j ∈ J, B * R.card * (1 / 2 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j _
      let Z := Y.filter (fun p => p.2.card = j)
      have hz (p : V × Finset V) (hp : p ∈ Z) := Finset.mem_filter.mp hp
      have hZ : Z.card ≤ R.card * Δ ^ (2 * (j - 1)) * j :=
        rooted_count G Δ hΔ R Z j fun p hp =>
          ⟨(hY p (hz p hp).1).1, (hz p hp).2, (hY p (hz p hp).1).2⟩
      have he : (↑Z.card : ℝ) ≤ R.card * (Δ : ℝ) ^ (2 * (j - 1)) * j := by
        exact_mod_cast hZ
      have hc : (Δ : ℝ) ^ (2 * (j - 1)) ≤ (Δ : ℝ) ^ (2 * j) :=
        pow_le_pow_right₀ hΔr (by omega)
      have hj : (j : ℝ) ≤ (2 : ℝ) ^ j := by
        exact_mod_cast j.lt_two_pow_self.le
      calc
        _ ≤ ∑ p ∈ Z, B * (4 * (Δ : ℝ) ^ 2)⁻¹ ^ j := by
          apply Finset.sum_le_sum
          intro p hp
          rw [← (hz p hp).2]
          exact ha p (hz p hp).1
        _ = Z.card * (B * (4 * (Δ : ℝ) ^ 2)⁻¹ ^ j) := by simp
        _ ≤ (R.card * (Δ : ℝ) ^ (2 * j) * (2 : ℝ) ^ j) *
            (B * (4 * (Δ : ℝ) ^ 2)⁻¹ ^ j) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hj
            (Nat.cast_nonneg _) (by positivity))
        _ = _ := by
          rw [pow_mul, inv_pow, mul_pow]
          have hne : (Δ : ℝ) ^ 2 ^ j ≠ 0 := by positivity
          field_simp
          rw [mul_assoc (↑R.card * B), ← mul_pow]
          norm_num
          ring
    _ ≤ ∑' j : ℕ, B * R.card * (1 / 2 : ℝ) ^ j :=
      Summable.sum_le_tsum _ (fun j _ => by positivity) hgeom
    _ = _ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring

end SigmaModel.ResidualWalks
