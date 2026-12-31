module

public import SigmaModel.Statements.Gap.RareParts
import SigmaModel.Proofs.Gap.PairFactor.Separation
import SigmaModel.Proofs.Gap.StripDensity.Proof
import SigmaModel.Proofs.Gap.Annulus.Geometry
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `GapPairFactor`, P2:L5982–5984, L5995–5999, L6012–6015

One pair of rings of width `κ ≥ A₂ log r`. The geometry of the eight strips and corners is
`GapRingSystem`, taken as a hypothesis. The factorised density is `GapStripDensity` with one piece
for each strip: the corner term is at most `C' Λ κ`, the eight strips cost `8 C' κ`, and
`e^{-c'κ}` absorbs their length. The interaction of the layers between the rings with all other
sites is bounded by the number of sites of these layers times `e^{-cκ/2}`.
-/

namespace SigmaModel.GapPairFactor

open Gap GapAnnulus

variable {w : ℕ}

/-- A piece longer than the strip is the whole strip. -/
private theorem piece_eq_self (R : Rectangle w) (axis : Bool) {l i : ℕ} (hi : i = 0)
    (hl : R.axisLength (!axis) ≤ l) : R.piece axis l 0 i = R := by
  subst hi
  cases axis <;>
    simp only [Rectangle.axisLength, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ite_true, ite_false] at hl <;>
    simp [Rectangle.piece, Rectangle.slice, Rectangle.axisLength, Prod.mk_zero_zero, hl]

/-- Layers of radius up to `r` lie in the annulus. -/
private theorem ring_subset_annulus (D : Rectangle w) [NeZero w] {s b r : ℕ}
    (hr : s + b - 1 ≤ r) : D.ring s b ⊆ (D.expand r).sites \ D.sites := by
  intro x hx
  rw [Rectangle.ring, Finset.mem_sdiff] at hx
  exact Finset.mem_sdiff.mpr
    ⟨expand_sites_mono D hr hx.1, fun h => hx.2 (sites_subset_expand D (s - 1) h)⟩

/-- A power of `e^{-log r}` from a logarithmic width. -/
private theorem exp_neg_mul_le {a p A₂ r κ : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (hp : p ≤ a * A₂)
    (hκ : A₂ * Real.log r ≤ κ) : Real.exp (-a * κ) ≤ r ^ (-p) := by
  have hr0 : (0 : ℝ) < r := by linarith
  rw [Real.rpow_def_of_pos hr0]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hκ ha.le
  have h₂ := mul_le_mul_of_nonneg_right hp (Real.log_nonneg hr)
  linarith

/-- The layers have at most `((A+2) r^α)²` sites. -/
private theorem card_ring_le (D : Rectangle w) {s b r : ℕ} [NeZero w] {A α : ℝ} (hα : 1 ≤ α)
    (hr : 1 ≤ r) (hsb : s + b - 1 ≤ r) (hlen : (D.longest : ℝ) ≤ A * (r : ℝ) ^ α) :
    ((D.ring s b).card : ℝ) ≤ ((A + 2) * (r : ℝ) ^ α) ^ 2 := by
  have hsub : D.ring s b ⊆ (D.expand r).sites :=
    Finset.sdiff_subset.trans (expand_sites_mono D hsb)
  have hcard : (D.ring s b).card ≤ (D.longest + 2 * r) * (D.longest + 2 * r) := by
    refine (Finset.card_le_card hsub).trans ((card_sites_le _).trans ?_)
    exact Nat.mul_le_mul (Nat.add_le_add_right (le_max_left _ _) _)
      (Nat.add_le_add_right (le_max_right _ _) _)
  have hrα : (r : ℝ) ≤ (r : ℝ) ^ α :=
    Real.self_le_rpow_of_one_le (by exact_mod_cast hr) hα
  have hL : (D.longest : ℝ) + 2 * r ≤ (A + 2) * (r : ℝ) ^ α := by linarith
  refine (show ((D.ring s b).card : ℝ) ≤ ((D.longest : ℝ) + 2 * r) ^ 2 by
    rw [sq]; exact_mod_cast hcard).trans ?_
  exact pow_le_pow_left₀ (by positivity) hL 2

end SigmaModel.GapPairFactor

public section

namespace SigmaModel

open Gap GapPairFactor

/-- One pair of rings, P2:L5982–5984, L5995–5999, L6012–6015, from the geometry of the strips. -/
theorem GapPairFactor.proof_of (rings : GapRingSystem.Stmt) : GapPairFactor.Stmt := by
  intro C c A α hC hc hA hα
  obtain ⟨Λ, -, rings⟩ := rings
  obtain ⟨C', c', hC', hc', density⟩ := GapStripDensity.proof C c hC hc
  set a : ℝ := min (c / 2) (1 / 2) with ha_def
  have ha : 0 < a := lt_min (half_pos hc) (by norm_num)
  have ha₁ : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hac : 2 * a ≤ c := by linarith [min_le_left (c / 2) (1 / 2 : ℝ)]
  set A₂ : ℝ := max 1 (max ((2 * α + 1) / a) (α / c')) with hA₂_def
  set M : ℝ := C * (A + 2) ^ 2 * (4 / a) ^ 2 with hM
  refine ⟨C' * (Λ + 8 + 8 * (A + 2)), A₂, max 1 ⌈M⌉₊, by positivity, le_max_left _ _, ?_⟩
  intro X _ v hw3 hinc D r κ s t hr hD hw hlen hκA hκ1 hκr h1 h2 h3 R V U U₀ Yall I O
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hr0 : (0 : ℝ) < r := by linarith
  have hMr : M ≤ r :=
    (Nat.le_ceil M).trans (by exact_mod_cast (le_max_right _ _).trans hr)
  have hs : 1 ≤ s := by omega
  have hst : s + κ ≤ t := by omega
  have htr : t + κ ≤ r := by omega
  have haA : 2 * α + 1 ≤ a * A₂ := by
    rw [← div_le_iff₀' ha]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hcA : α ≤ c' * A₂ := by
    rw [← div_le_iff₀' hc']
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨hsys, hsites, hbd, hlength⟩ :=
    rings v.w hw3 D r κ κ s t hD hw hκ1 le_rfl hκr h1 h2 h3
  have hL (σ : Fin 8) : (R σ).axisLength (!ringAxis σ) ≤ v.w := by
    have h : (R σ).longest ≤ v.w := (hsys.valid σ).1.2.2
    unfold Rectangle.longest at h
    unfold Rectangle.axisLength
    split <;> omega
  have hsys₀ : StripSystem ∅ κ κ R ringAxis V :=
    ⟨hsys.valid, hsys.corner, hsys.apart, Finset.disjoint_empty_left _⟩
  obtain ⟨⟨-, -, hYU, hU₀, -⟩, hz⟩ :=
    density X v hw3 hinc κ κ 8 R ringAxis V hκ1 le_rfl hsys₀ (v.w + 1) 0 1 (by omega)
      (fun σ => by have := hL σ; omega)
  have hpiece (p : Fin 8 × Fin 1) :
      (R p.1).piece (ringAxis p.1) (v.w + 1) 0 p.2 = R p.1 :=
    piece_eq_self _ _ (by omega) (by have := hL p.1; omega)
  simp only [hpiece] at hU₀ hz
  have hYall : Yall = D.ring s κ ∪ D.ring t κ := hsites
  have hI : I ⊆ (D.expand r).sites \ D.sites :=
    ring_subset_annulus D (by omega)
  have hY : Yall ⊆ (D.expand r).sites \ D.sites := by
    rw [hYall]
    exact Finset.union_subset (ring_subset_annulus D (by omega))
      (ring_subset_annulus D (by omega))
  have hIY : Disjoint I Yall := by
    rw [hYall, Finset.disjoint_left]
    intro x hx hx'
    simp only [I, Rectangle.ring, Finset.mem_sdiff, Finset.mem_union,
      show s + κ + (t - s - κ) - 1 = t - 1 by omega] at hx hx'
    rcases hx' with h | h
    · exact hx.2 h.1
    · exact h.2 hx.1
  refine ⟨hYU, fun σ => hU₀ (σ, 0), hIY, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x, Finset.disjoint_left.mp hsys.free hx⟩
  · refine Finset.sdiff_subset_sdiff subset_rfl (Finset.union_subset hI hY)
  · have hsep : ∀ x ∈ I, ∀ y ∈ O, κ < siteDist x y := by
      intro x hx y hy
      have hy' : y ∉ I ∪ Yall := (Finset.mem_sdiff.mp hy).2
      rw [hYall, Finset.mem_union, Finset.mem_union, not_or, not_or] at hy'
      exact lt_siteDist_of_mem_between D hs hst hx hy'.1 hy'.2.1 hy'.2.2
    refine (interaction_le_of_separated hC.le ha ha₁ hac I O κ hsep).trans ?_
    have hcard : (I.card : ℝ) ≤ ((A + 2) * (r : ℝ) ^ α) ^ 2 :=
      card_ring_le D hα hr1 (by omega) hlen
    have hexp : Real.exp (-a * κ) ≤ (r : ℝ) ^ (-(2 * α + 1)) :=
      exp_neg_mul_le ha hrR haA hκA
    have hpow : ((r : ℝ) ^ α) ^ 2 * (r : ℝ) ^ (-(2 * α + 1)) = (r : ℝ)⁻¹ := by
      rw [← Real.rpow_mul_natCast hr0.le, ← Real.rpow_add hr0, ← Real.rpow_neg_one]
      congr 1
      push_cast
      ring
    calc C * ((I.card : ℝ) * (Real.exp (-a * κ) * (4 / a) ^ 2))
        ≤ C * (((A + 2) * (r : ℝ) ^ α) ^ 2 *
            ((r : ℝ) ^ (-(2 * α + 1)) * (4 / a) ^ 2)) := by
          gcongr
      _ = M * (((r : ℝ) ^ α) ^ 2 * (r : ℝ) ^ (-(2 * α + 1))) := by rw [hM]; ring
      _ = M * (r : ℝ)⁻¹ := by rw [hpow]
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hr0]
        exact hMr
  · intro z
    have h := hz z
    rw [Fintype.prod_prod_type] at h
    simp only [Fin.prod_univ_one] at h
    refine h.trans ?_
    have hκR : (1 : ℝ) ≤ κ := by exact_mod_cast hκ1
    have hbdR : ((boundary V).card : ℝ) ≤ Λ * κ := by exact_mod_cast hbd
    have hsum : ∑ σ, ((R σ).axisLength (!ringAxis σ) : ℝ) ≤ 8 * ((A + 2) * (r : ℝ) ^ α) := by
      have hrα : (r : ℝ) ≤ (r : ℝ) ^ α := Real.self_le_rpow_of_one_le hrR hα
      have hterm (σ : Fin 8) :
          ((R σ).axisLength (!ringAxis σ) : ℝ) ≤ (A + 2) * (r : ℝ) ^ α := by
        have h : ((R σ).axisLength (!ringAxis σ) : ℝ) ≤ D.longest + 2 * r := by
          exact_mod_cast hlength σ
        linarith
      exact (Finset.sum_le_sum fun σ _ => hterm σ).trans_eq (by simp)
    have hdecay : Real.exp (-c' * κ) * ∑ σ, ((R σ).axisLength (!ringAxis σ) : ℝ) ≤
        8 * (A + 2) := by
      refine (mul_le_mul (exp_neg_mul_le hc' hrR hcA hκA) hsum (by positivity)
        (by positivity)).trans_eq ?_
      rw [Real.rpow_neg hr0.le]
      have : (r : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hr0 α).ne'
      field_simp
    have hA2 : 8 * (A + 2) ≤ 8 * (A + 2) * κ := le_mul_of_one_le_right (by linarith) hκR
    rw [mul_assoc C']
    refine mul_le_mul_of_nonneg_left ?_ hC'.le
    push_cast
    linarith

end SigmaModel
