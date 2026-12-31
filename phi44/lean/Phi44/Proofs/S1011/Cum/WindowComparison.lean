module

public import Phi44.Statements.S8a.Coordinates
public import Phi44.Statements.S7.ConsecutiveLevels
public import Phi44.Statements.S7.GaussianReference
public import Phi44.Statements.S8a.Reference
import Phi44.Proofs.S1011.Cum.EnergyDifference
import Phi44.Proofs.S1011.Cum.QuarticScale
import Phi44.Proofs.S1011.Cum.Precision
import Phi44.Proofs.S8a.StepA.Bounds
import Mathlib.Tactic.Linarith

/-!
# Comparing two tuned windows on the common side

The complete local (H3) estimate in Lemma 11.7, paper lines 3692–3702.
-/

public section

open Filter Set
open scoped Matrix Topology ContDiff

namespace Phi44.Proofs.Cum

/-- Two matched window energies have close first and second derivatives.
The input error bounds the coordinate changes and the precision change at
the same stiffness, with the torus sides already identified. -/
theorem matched_window_derivBounds (hExp : EnergyExpansion.Stmt) (hRef : GaussianReference.Stmt)
    (hLong : ConsecutiveLevels.Stmt) (hTot : ReferenceTotals.partRef.Stmt) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ (b : ℕ) [NeZero b], 3 ≤ b → Odd b →
    ∃ c > (0 : ℝ), ∀ (W : ℝ), 0 ≤ W → ∃ K > (0 : ℝ),
    ∀ (N : ℕ) [NeZero N], Even N → ∀ m i : ℕ, 1 ≤ i → m ≤ i →
    ∀ a : AdmConstants, a.ϱ' = ρ → a.θ ∈ Set.Ioc (0 : ℝ) 1 →
    ∀ t L g : ℝ, g ≤ 1 / 2 →
    ∀ (HA HB : TorusField N → ℝ) (ν ν' r r' gA gB : ℝ),
    InWindow b i N a t L W g 0 HA ν r gA →
    InWindow b (i - 1) N a t L W g 0 HB ν' r' gB →
    ∀ E : ℝ, |ν - ν'| + |gA - gB| ≤ E →
    (∀ x y, |(refCov b i N ν' t)⁻¹ x y - (refCov b (i - 1) N ν' t)⁻¹ x y| ≤
      E * Real.exp (-ρ * torusDist x y)) →
    let S := K * (gA ^ 2 + gB ^ 2 + E + ((b : ℝ) ^ m) ^ (-c))
    DerivBound (ρ / 4) 1 (fun x => HA x - HB x) S ∧
    DerivBound (ρ / 4) 2 (fun x => HA x - HB x) S := by
  obtain ⟨c, hc, ρ₀, hρ₀, hQ⟩ := quartic_difference_scale hRef hLong hTot
  obtain ⟨cP, hcP, P, hP, hPrec⟩ := precision_stiffness hRef
  have hr : 0 < min ρ₀ cP := lt_min hρ₀ hcP
  unfold EnergyExpansion.Stmt at hExp
  filter_upwards [hExp, Ioo_mem_nhdsGT hr] with ρ hExp hρ
  intro b _ hb ho
  obtain ⟨U, hU, hExpand⟩ := hExp b hb ho
  obtain ⟨V, hV, hQuartic⟩ := hQ ρ ⟨hρ.1, hρ.2.le.trans (min_le_left _ _)⟩ b hb ho
  refine ⟨c, hc, fun W hW => ?_⟩
  let K := U * W + P + 1 + V
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun N _ hN m i hi hmi a ha hθ t L g hg HA HB ν ν' r r' gA gB hA hB E hE hMat => ?_⟩
  obtain ⟨_, hAadm, hAcoord, hARem, hAg, hAg₂, _, hAr⟩ := hA
  obtain ⟨_, hBadm, hBcoord, hBRem, hBg, hBg₂, _, hBr⟩ := hB
  have hAg₁ : gA ≤ 1 := by linarith only [hAg₂, hg]
  have hBg₁ : gB ≤ 1 := by linarith only [hBg₂, hg]
  rw [ha] at hARem hBRem
  simp only [add_zero] at hAr hBr
  obtain ⟨hCA, hRA, _⟩ := hExpand a.θ hθ W hW N hN i t HA ν r gA hAcoord hAg hAg₁ hARem hAr
  obtain ⟨hCB, hRB, _⟩ := hExpand a.θ hθ W hW N hN (i - 1) t HB ν' r' gB hBcoord hBg hBg₁ hBRem hBr
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨hAcoord.1.1.1, hAcoord.1.1.2.trans hθ.2⟩
  obtain ⟨hQ₁, hQ₂⟩ := hQuartic N hN m i hi hmi t ht hAcoord.1.2.1
    ν ν' hAcoord.2.1 hBcoord.2.1 gA gB hBg.le hBg₁ E hE
  have hE₀ : 0 ≤ E := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hE
  have hMatrix :=
    precision_difference (refCov b i N ν t)⁻¹ (refCov b i N ν' t)⁻¹
      (refCov b (i - 1) N ν' t)⁻¹ (hρ.2.le.trans (min_le_right _ _))
      (mul_nonneg hP.le (abs_nonneg _))
      (hPrec b hb ho N hN i t ht ν hAcoord.2.1 ν' hBcoord.2.1) hMat
  have hMatrix' (x y : TorusSite N) :
      |(refCov b i N ν t)⁻¹ x y - (refCov b (i - 1) N ν' t)⁻¹ x y| ≤
        (P + 1) * E * Real.exp (-ρ * torusDist x y) := by
    refine (hMatrix x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))
    rw [add_mul, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (abs_nonneg (gA - gB))).trans hE) hP.le) le_rfl
  have hρ' : ρ / 4 ≤ ρ := by linarith only [hρ.1]
  obtain ⟨h₁, h₂⟩ := energy_difference_derivBounds HA HB hAadm.2.1.1 hBadm.2.1.1 hCA hCB
    (e₁ := U * W * gA ^ 2) (e₂ := U * W * gB ^ 2) hρ'
    (mul_nonneg (by positivity) hE₀) (by positivity) (by positivity) hMatrix' hQ₁ hQ₂
    (fun k hk => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      exact hRA k (by omega) (by omega))
    (fun k hk => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
      exact hRB k (by omega) (by omega))
  let s := ((b : ℝ) ^ m) ^ (-c)
  have hs : 0 ≤ s := Real.rpow_nonneg (by positivity) _
  have hx : 0 ≤ E + s := add_nonneg hE₀ hs
  have hcoef :
      ((P + 1) * E + V * (E + s)) + (U * W * gA ^ 2 + U * W * gB ^ 2) ≤
        K * (gA ^ 2 + gB ^ 2 + E + s) := by
    have h₀ := mul_nonneg (show 0 ≤ U * W from by positivity) hx
    have h₁ := mul_nonneg (show 0 ≤ P + 1 from by positivity) (add_nonneg (add_nonneg
      (sq_nonneg gA) (sq_nonneg gB)) hs)
    have h₂ := mul_nonneg hV.le (add_nonneg (sq_nonneg gA) (sq_nonneg gB))
    dsimp only [K]
    nlinarith only [h₀, h₁, h₂]
  exact ⟨stepA_derivBound_mono h₁ hcoef (by positivity) le_rfl,
    stepA_derivBound_mono h₂ hcoef (by positivity) le_rfl⟩

end Phi44.Proofs.Cum
