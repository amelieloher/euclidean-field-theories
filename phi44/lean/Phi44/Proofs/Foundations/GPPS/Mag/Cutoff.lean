module

public import Phi44.Proofs.Foundations.GPPS.Mag.Gap
import all Phi44.Proofs.Foundations.GPPS.Mag.Truncation
import all Phi44.Proofs.Foundations.GPPS.Switch.FiniteMass

/-! # The uniform positive mass after degree truncation -/

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Phi44.Proofs.GPPSMag

open Phi44.GPPS Phi44.Proofs.GPPSLimit Phi44.Proofs.GPPSPerc

@[expose] public noncomputable def combinedDegree (S : Finset Site)
    (n m : Current (Option Site)) : ℕ :=
  ∑ x ∈ S, (degree n (some x) + degree m (some x))

@[expose] public noncomputable def cutoffSum (g lam : ℝ) (ρ : TanglingFamily)
    (U S : Finset Site) (K : Edge (Option Site) → ℝ≥0) (A : Moment Site) (M : ℕ) : ℝ≥0∞ := by
  classical
  exact ∑' n : Current (Option Site), ∑' m : Current (Option Site),
    currentWeight g lam U true K A n * currentWeight g lam U false K 0 m *
      ∑' τ : LocalTanglings U n m A 0, tanglingWeight ρ U n m A 0 τ *
        if combinedDegree S n m ≤ M then badPairing U A (labelTanglings U n m A 0 τ) else 0

private theorem tsum_finset_comm {T X : Type*} (S : Finset T) (F : X → T → ℝ≥0∞) :
    (∑' n, ∑ x ∈ S, F n x) = ∑ x ∈ S, ∑' n, F n x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx, ENNReal.tsum_add, ih]

private theorem degree_total_bounded (he : GPPSCurrentExpansion.Stmt)
    {g lam : ℝ} (hg : 0 < g) {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (S : Finset Site) {A : Moment Site} (hoff : ∀ z ∉ S, A z = 0) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      (∑' n : Current (Option Site), ∑' m : Current (Option Site),
        currentWeight g lam U true K A n * currentWeight g lam U false K 0 m *
          (combinedDegree S n m : ℝ≥0∞)) / mixedNormalizer g lam r ≤ B := by
  classical
  obtain ⟨C, hC, hCbound⟩ := bounded_ratio he hg hγ hν true hoff
  choose Dplus hDp hDb using fun x => sourced_degree_bounded he hg hγ hν true hoff x
  choose Dfree hDf hDfB using fun x => sourced_degree_bounded he hg hγ hν false
    (S := S) (A := 0) (fun _ _ => rfl) x
  refine ⟨∑ x ∈ S, (Dplus x + C * Dfree x), ENNReal.sum_lt_top.mpr fun x _ =>
    ENNReal.add_lt_top.mpr ⟨hDp x, ENNReal.mul_lt_top hC (hDf x)⟩, ?_⟩
  have hp := (eventually_all_finset S).mpr fun x _ => hDb x
  have hf := (eventually_all_finset S).mpr fun x _ => hDfB x
  filter_upwards [hCbound, hp, hf] with r hr hp hf
  intro U K
  let w := currentWeight g lam U true K A
  let v := currentWeight g lam U false K 0
  let Z := currentMass g lam U true K 0
  let W := currentMass g lam U false K 0
  have hZ := (he g hg lam).2.2.1 Site U true K A
  have hW := (he g hg lam).2.2.1 Site U false K 0
  have hInv : (Z * W)⁻¹ = Z⁻¹ * W⁻¹ :=
    ENNReal.mul_inv (Or.inr hW.2.2.2.1.ne) (Or.inl hZ.2.2.2.1.ne)
  have hc : W * W⁻¹ = 1 := ENNReal.mul_inv_cancel hW.2.2.1.ne' hW.2.2.2.1.ne
  change (∑' n, ∑' m, w n * v m * (combinedDegree S n m : ℝ≥0∞)) / (Z * W) ≤ _
  simp only [combinedDegree, Nat.cast_sum, Nat.cast_add, Finset.mul_sum,
    tsum_finset_comm, div_eq_mul_inv, Finset.sum_mul, hInv]
  refine Finset.sum_le_sum fun x hx => ?_
  have hsplit :
      (∑' n : Current (Option Site), ∑' m : Current (Option Site),
        w n * v m * ((degree n (some x) : ℝ≥0∞) + degree m (some x))) =
      (∑' n : Current (Option Site), (degree n (some x) : ℝ≥0∞) * w n) * W +
      currentMass g lam U true K A * (∑' m : Current (Option Site), (degree m (some x) : ℝ≥0∞) * v m) := by
    have e (n m : Current (Option Site)) :
        w n * v m * ((degree n (some x) : ℝ≥0∞) + degree m (some x)) =
          ((degree n (some x) : ℝ≥0∞) * w n) * v m + w n * ((degree m (some x) : ℝ≥0∞) * v m) := by
      rw [mul_add]
      congr 1 <;> ac_rfl
    simp only [e, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rfl
  rw [hsplit, add_mul]
  have hfirst : ((∑' n : Current (Option Site), (degree n (some x) : ℝ≥0∞) * w n) * W) *
      (Z⁻¹ * W⁻¹) = (∑' n : Current (Option Site), (degree n (some x) : ℝ≥0∞) * w n) / Z := by
    rw [div_eq_mul_inv, ← mul_one ((∑' n : Current (Option Site), (degree n (some x) : ℝ≥0∞) *
      w n) * Z⁻¹), ← hc]
    ac_rfl
  have hsecond : (currentMass g lam U true K A *
      (∑' m : Current (Option Site), (degree m (some x) : ℝ≥0∞) * v m)) * (Z⁻¹ * W⁻¹) =
      (currentMass g lam U true K A / Z) *
      ((∑' m : Current (Option Site), (degree m (some x) : ℝ≥0∞) * v m) / W) := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [hfirst, hsecond]
  exact add_le_add (hp x hx) (mul_le_mul' hr (hf x hx))

private theorem cutoff_bound {g lam : ℝ} {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    (U S : Finset Site) (K : Edge (Option Site) → ℝ≥0) (A : Moment Site) (M : ℕ) :
    let T := tangledSum g lam ρ U U true false K A 0 (badPairing U A)
    let D := ∑' n : Current (Option Site), ∑' m : Current (Option Site),
      currentWeight g lam U true K A n * currentWeight g lam U false K 0 m *
        (combinedDegree S n m : ℝ≥0∞)
    T ≤ cutoffSum g lam ρ U S K A M + D / (M + 1 : ℝ≥0∞) := by
  classical
  intro T D
  dsimp only [T, D, tangledSum, cutoffSum]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m => ?_
  by_cases hn : currentWeight g lam U true K A n = 0
  · simp [hn]
  by_cases hm : currentWeight g lam U false K 0 m = 0
  · simp [hm]
  have ht := Phi44.Proofs.GPPS.Switch.sum_tanglingWeight (Finset.Subset.refl U) (fun _ _ => rfl) hρ hn hm
  by_cases hc : combinedDegree S n m ≤ M
  · simp only [hc, ite_true]
    exact le_self_add
  · simp only [hc, ite_false, mul_zero, tsum_zero, zero_add]
    simp only [mul_assoc]
    apply mul_le_mul_right
    apply mul_le_mul_right
    calc
      _ ≤ ∑' τ : LocalTanglings U n m A 0, tanglingWeight ρ U n m A 0 τ := by
        apply ENNReal.tsum_le_tsum
        intro τ
        have htest : badPairing U A (labelTanglings U n m A 0 τ) ≤ 1 := by
          unfold badPairing
          split <;> simp
        exact (mul_le_mul_right htest _).trans_eq (mul_one _)
      _ = 1 := ht
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (ENNReal.le_div_iff_mul_le (by simp) (by simp)).mpr
        rw [one_mul]
        exact_mod_cast (show M + 1 ≤ combinedDegree S n m by omega)

/-- The cutoff in (6.2) applies simultaneously to all sites in the fixed
box containing the walk. It is chosen before the outer volume. -/
public theorem eventual_cutoff_mass (he : GPPSCurrentExpansion.Stmt)
    {g lam : ℝ} (hg : 0 < g) {ρ : TanglingFamily} (hρ : IsTanglingLimit g lam ρ)
    {γ ν : Measure Field}
    (hγ : ConvergesLocallyWithMoments (fun r => specification g lam 0 (box r) (plusBoundary r)) γ)
    (hν : IsFreeState g lam ν) (S : Finset Site) {A : Moment Site} (hoff : ∀ z ∉ S, A z = 0)
    {c : ℝ} (hc : 0 < c)
    (hgap : ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      c < (tangledSum g lam ρ U U true false K A 0 (badPairing U A) /
        mixedNormalizer g lam r).toReal) :
    ∃ M : ℕ, ∀ᶠ r in atTop,
      let U := box r
      let K := latticeCoupling U (plusBoundary r)
      ENNReal.ofReal (c / 2) ≤ cutoffSum g lam ρ U S K A M / mixedNormalizer g lam r := by
  classical
  obtain ⟨B, hB, hbound⟩ := degree_total_bounded he hg hγ hν S hoff
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * B.toReal / c)
  have hsmall : B.toReal / ((M : ℝ) + 1) ≤ c / 2 := by
    have hpos : 0 < (M : ℝ) + 1 := by positivity
    apply (div_le_iff₀ hpos).mpr
    have h := (div_lt_iff₀ hc).mp hM
    nlinarith
  refine ⟨M, ?_⟩
  filter_upwards [hgap, hbound] with r hg' hb
  intro U K
  let Z := mixedNormalizer g lam r
  let X := cutoffSum g lam ρ U S K A M / Z
  let T := tangledSum g lam ρ U U true false K A 0 (badPairing U A)
  have hnorm : Z ≠ 0 := by
    exact mul_ne_zero ((he g hg lam).2.2.1 Site U true K 0).2.2.1.ne'
      ((he g hg lam).2.2.1 Site U false K 0).2.2.1.ne'
  have hf : X < ⊤ := by
    have hl : cutoffSum g lam ρ U S K A M ≤ T := by
      unfold cutoffSum T tangledSum
      refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun m =>
        mul_le_mul_right (ENNReal.tsum_le_tsum fun τ => mul_le_mul_right ?_ _) _
      split
      · exact le_rfl
      · exact zero_le
    apply ENNReal.div_lt_top _ hnorm
    refine (hl.trans_lt ?_).ne
    exact Phi44.Proofs.GPPS.Switch.tangledSum_lt_top he hg (Finset.Subset.refl U) (fun _ _ => rfl)
      hρ _ (C := 1) (fun q => by unfold badPairing; split <;> simp)
  have haux := ENNReal.div_le_div_right (cutoff_bound hρ U S K A M) Z
  rw [ENNReal.add_div] at haux
  have he' : T / Z ≤ X + B / (M + 1 : ℝ≥0∞) := by
    refine haux.trans (add_le_add_right ?_ _)
    simp only [div_eq_mul_inv]
    rw [mul_right_comm _ (↑M + 1 : ℝ≥0∞)⁻¹ Z⁻¹]
    exact mul_le_mul_left hb _
  have hfin : X + B / (M + 1 : ℝ≥0∞) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hf, ENNReal.div_lt_top hB.ne (by simp)⟩
  have hreal := ENNReal.toReal_mono hfin.ne he'
  have hquot : (B / (M + 1 : ℝ≥0∞)).toReal = B.toReal / ((M : ℝ) + 1) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (ENNReal.natCast_ne_top _) ENNReal.one_ne_top,
      ENNReal.toReal_natCast, ENNReal.toReal_one]
  rw [ENNReal.toReal_add hf.ne (ENNReal.div_lt_top hB.ne (by simp)).ne, hquot] at hreal
  change c < (T / Z).toReal at hg'
  change ENNReal.ofReal (c / 2) ≤ X
  rw [← ENNReal.ofReal_toReal hf.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Phi44.Proofs.GPPSMag
