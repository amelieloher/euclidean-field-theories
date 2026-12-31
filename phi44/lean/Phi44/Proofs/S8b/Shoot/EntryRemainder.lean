module

public import Phi44.Proofs.S8b.Shoot.EntryBounds
public import Phi44.Proofs.S8b.Shoot.EntryCoords
public import Phi44.Defs.S8a.Growth
import Phi44.Proofs.S8b.Shoot.SiteAsymptotic
import Phi44.Proofs.Foundations.S7.RefMat.ReferenceInvertible
import Mathlib.Tactic.Linarith

/-! Initial remainder and the smallness estimates for the fitted equation
in Step 1, paper lines 2291–2295. -/

namespace Phi44.Proofs

open MeasureTheory Finset Entry
open scoped Matrix

private theorem shooting_entry_jet_envelope {b N k : ℕ} [NeZero b] [NeZero N]
    {mass g B r : ℝ} (hmass : -1 ≤ mass) (hg : 0 ≤ g) (hB : 0 ≤ B)
    (hk : 3 ≤ k) (hjet : ∀ u, |iteratedDeriv k (singleSitePotential mass g) u| ≤ B * (1 + u ^ 8)) :
    DerivBound r k (firstEnergy N mass g) (B * (1 + (8 : ℕ).factorial)) := by
  intro φ xs
  rw [shooting_entry_jet hmass hg hk]
  let w (x : TorusSite N) := Real.exp |φ x|
  have hw (x : TorusSite N) : 0 ≤ w x := (Real.exp_pos _).le
  have hpoint (x : TorusSite N) : |iteratedDeriv k (singleSitePotential mass g) (φ x)| ≤
      (B * (1 + (8 : ℕ).factorial)) * w x :=
    (hjet (φ x)).trans ((mul_le_mul_of_nonneg_left (shooting_entry_poly_le_exp _) hB).trans_eq (by ring))
  refine (diagonalJet_bound r w _ hw (by positivity) hpoint xs).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold env envGrowth
  apply sum_le_sum
  intro x _
  simp only [Pi.one_apply, one_mul]
  rw [mul_comm (w x)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hh := single_le_sum (f := fun y => Real.exp (-r * torusDist x y + |φ y|))
    (fun _ _ => (Real.exp_pos _).le) (mem_univ x)
  simpa [w, torusDist, cdist] using hh

/-- The averaged Hessian is small for the initial fit when the scalar
mass correction is small. -/
public theorem shooting_entry_fit_hessian (b N : ℕ) [NeZero b] [NeZero N] {r mass g t ε : ℝ}
    (hmass : -1 ≤ mass) (hg : 0 < g) (hg₁ : g ≤ 1) (ht : 0 < t) (hε : 0 ≤ ε)
    (hq : |shootEntryAvg b N t g 2 mass - t| ≤ ε) :
    ∀ x y, |coordB b 0 N t (firstEnergy N mass g) 1 x y| ≤ ε * env r 1 ![x, y] := by
  rw [shooting_entry_coordB b N hmass hg hg₁ ht]
  exact diagonal_entry_bound r 1 _ (fun _ => zero_le_one) hε
    (fun _ => by simpa only [Pi.one_apply, mul_one] using hq)

/-- The fourth derivative required for the initial fit and the two
nonzero contributions to the first energy's remainder. -/
public theorem shooting_entry_remainder (hs : FirstObservationPosterior.site.Stmt)
    (hc : JointCumulant.hasDerivWithinAt_family.Stmt) :
    ∃ C ≥ 0, ∀ (b N : ℕ) [NeZero b] [NeZero N] (ϱ' θ mass g t : ℝ),
      3 ≤ b → Odd b → Even N → θ ≤ 1 / 2 →
      mass ∈ Set.Ioo (-1 : ℝ) 1 → 0 < g → g ≤ 1 → t ∈ Set.Ioc 0 1 →
      1 ≤ t * (N : ℝ) ^ 2 →
      DerivBound ϱ' 4 (firstEnergy N mass g) (C * g) ∧
      (IsCoords b 0 N θ t (firstEnergy N mass g) 1
        (shootEntryAvg b N t g 2 mass - t) (shootEntryAvg b N t g 4 mass / 6) →
        RemainderLE b 0 N ϱ' θ t (firstEnergy N mass g) 1
          (shootEntryAvg b N t g 2 mass - t) (shootEntryAvg b N t g 4 mass / 6) (C * g ^ 2)) := by
  obtain ⟨B, hB, hsite⟩ := shooting_site_field_expansions hs hc
  obtain ⟨D, hD, havg⟩ := shooting_entry_averaged_expansions hs hc
  let L : ℝ := 1 + (8 : ℕ).factorial
  let C := (B + 96) * L + D
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hCp : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCp, ?_⟩
  intro b N _ _ ϱ' θ mass g t hb hodd hN hθ hm hg hg₁ ht hsize
  let E := firstEnergy N mass g
  let θ₀ := (1 + mass / 64)⁻¹
  have hpos := ((referenceMatricesPosDef N).2 b 0 1 t zero_lt_one ht.1).2
  have hθ₀ : 0 < θ₀ := inv_pos.mpr (by linarith only [hm.1])
  have hθ₀₂ : θ₀ ≤ 2 := (inv_le_iff_one_le_mul₀ (by linarith only [hm.1] : 0 < 1 + mass / 64)).2
    (by linarith only [hm.1])
  have hg₂ : g ^ 2 ≤ g := by nlinarith only [mul_nonneg hg.le (sub_nonneg.mpr hg₁)]
  have h4 (u : ℝ) : |iteratedDeriv 4 (singleSitePotential mass g) u| ≤ (B + 96) * g * (1 + u ^ 8) := by
    have hh := (hsite hm.1.le hg hg₁ (u := u)).2.1
    have hh' : 6 * g * θ₀ ^ 4 ≤ 96 * g := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ₀.le hθ₀₂ 4)
        (show 0 ≤ 6 * g by positivity)
      nlinarith only [hh]
    have he := abs_add_le (iteratedDeriv 4 (singleSitePotential mass g) u - 6 * g * θ₀ ^ 4)
      (6 * g * θ₀ ^ 4)
    rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ 6 * g * θ₀ ^ 4)] at he
    refine he.trans ((add_le_add hh hh').trans ?_)
    have hX : 0 ≤ u ^ 8 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₂ hB)
      (show 0 ≤ 1 + u ^ 8 by positivity), mul_nonneg hg.le hX]
  have h4' := shooting_entry_jet_envelope (b := b) hm.1.le hg.le
    (show 0 ≤ (B + 96) * g by positivity) (k := 4) (by decide) h4 (N := N) (r := ϱ')
  have h8 : DerivBound ϱ' 8 E (B * g ^ 2 * L) :=
    shooting_entry_jet_envelope (b := b) hm.1.le hg.le (by positivity) (by decide)
      (fun u => (hsite hm.1.le hg hg₁ (u := u)).2.2.2)
  have hcB : B * L ≤ C := by dsimp [C]; nlinarith only [hL, hD]
  have hcD : D ≤ C := le_add_of_nonneg_left (mul_nonneg (by positivity) hL)
  have he6 := (havg b N mass g t hm hg hg₁ ht hsize hpos).2.2.1
  refine ⟨fun φ xs => (h4' φ xs).trans ?_, fun hco => ?_⟩
  · have hh : (B + 96) * g * L ≤ C * g := by
      dsimp [C]
      nlinarith only [mul_nonneg hg.le hD]
    exact mul_le_mul_of_nonneg_right hh (by
      unfold envGrowth
      simp only [Pi.one_apply, one_mul]
      exact sum_nonneg fun _ _ => by positivity)
  obtain ⟨hF₂, hF₄⟩ := shooting_entry_defects_zero b N hm.1.le hg hg₁ ht.1
  refine ⟨⟨hb, hodd, hN, hθ, hco⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hF₂]
    simp only [Matrix.zero_apply, abs_zero, mul_zero, sum_const_zero]
    positivity
  · intro xs
    rw [hF₄, abs_zero]
    unfold env
    simp only [Pi.one_apply, one_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  · intro xs
    rw [shooting_entry_avgJet hm.1.le hg hg₁ hpos (by decide), mul_sum]
    apply (diagonalJet_bound ϱ' 1 (fun _ => shootEntryAvg b N t g 6 mass)
      (fun _ => zero_le_one) (show 0 ≤ C * g ^ 2 by positivity) (fun _ => ?_) xs)
    simpa only [Pi.one_apply, mul_one, shootEntryAvg] using he6.trans (mul_le_mul_of_nonneg_right hcD (sq_nonneg _))
  · intro φ xs
    refine (h8 φ xs).trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [mul_right_comm B]
      exact mul_le_mul_of_nonneg_right hcB (sq_nonneg _)
    · unfold envGrowth
      simp only [Pi.one_apply, one_mul]
      exact sum_nonneg fun _ _ => by positivity

end Phi44.Proofs
