module

public import Phi44Eps.Statements.S19.KernelStatements
public import Phi44Eps.Proofs.S19.Kernels.Setup
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Static
import Phi44Eps.Proofs.S19.Kernels.Moments
import Phi44Eps.Proofs.S19.Kernels.Sums
import Phi44Eps.Proofs.S19.Kernels.Symbol
import Phi44Eps.Proofs.S19.Transport.Block
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.KernelBounds.TimeIntegral
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# What the proof of Lemma 19.7 uses of a block

Paper `paper/phi44eps.tex`, lines 8437–8524. `ChaosFacts C₀ c₀ C B` lists the facts, with constants that are chosen before `δ`, `g_w` and `R_*`: those of Lemma 19.5, the static bound of `V₂` (e.upper.static), its row sum with a
polynomial weight (e.vol.row4) and the sign of `V₂` (Theorem 6.1).
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal

namespace Phi44Eps.Proofs.Chaos

open BlockSymbol

/-- The facts about a block. -/
structure ChaosFacts (C₀ c₀ C : ℝ) (B : UpperBlock) : Prop where
  block : BlockFacts C₀ c₀ B
  eps_le : B.ε ≤ 1 / 10
  one_le_K : 1 ≤ B.K
  K_le : B.K ≤ 1 / 16 * Real.log (1 / B.ε)
  unit : IsUnit B.S.det
  inv_nonneg : ∀ x y, 0 ≤ B.S⁻¹ x y
  inv_moment : ∑ x, B.S⁻¹ x 0 * (1 + torusNorm x / B.R) ^ 20 ≤ C / B.ρ
  mass_low : 1 ≤ C * (B.d * B.r ^ B.α)
  V_nonneg : ∀ x, 0 ≤ B.V₂ x
  V_sum : ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] ≤ (1 + C * B.ε) * (4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε) * (∑ x, B.G 0 0 x) ^ 4
  V_row : ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] * (1 + torusNorm (z - y) / B.r) ≤ C * B.ε * B.r ^ (3 + 2 * B.α)
  sum_three : B.d / B.N ^ 3 * ∑ k, (1 - B.s (B.mom k)) / B.σ k ^ 3 ≤ C * B.r ^ (-3 - B.α) * B.ρ ^ (3 / B.α - 3)

/-- Triples of sites and families `(0,y,z,w)`. -/
private def pinEquiv (X : Type) [Zero X] : X × X × X ≃ PinnedFamily X 4 where
  toFun x := ⟨![0, x.1, x.2.1, x.2.2], fun i hi => by obtain rfl : i = 0 := Fin.ext hi; rfl⟩
  invFun y := (y.1 1, y.1 2, y.1 3)
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (y.2 0 rfl).symm
    all_goals rfl

private def tripleEquiv (X : Type) : X × X × X ≃ (Fin 3 → X) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun y := (y 0, y 1, y 2)
  left_inv _ := rfl
  right_inv y := by funext i; fin_cases i <;> rfl

private theorem weight_le {c a : ℝ} (hc : 0 < c) (ha : 0 ≤ a) : (1 + a) ^ 20 ≤ (1 + 20 / c) ^ 20 * Real.exp (c * a) := by
  have h1 : 1 + a ≤ (1 + 20 / c) * Real.exp (c * a / 20) := by
    have h2 := Real.add_one_le_exp (c * a / 20)
    have h3 : 0 < 20 / c := by positivity
    calc 1 + a ≤ (1 + 20 / c) * (c * a / 20 + 1) := by
          have : 20 / c * (c * a / 20) = a := by field_simp
          have h4 : 0 ≤ c * a / 20 := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (1 + a) ^ 20 ≤ ((1 + 20 / c) * Real.exp (c * a / 20)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

private theorem V_nonneg {B : UpperBlock} (hB : B.IsContractive) (x : Fin 4 → TorusSite B.N) : 0 ≤ B.V₂ x :=
  ((cumulantSigns (TorusSite B.N) B.g (Fin 4) x (by decide) (by decide)).1 (-B.lam) _ hB.ferroParam (Transport.isFerromagnetic hB)).2

private theorem torusNorm_le_diam {N : ℕ} [NeZero N] (x : Fin 4 → TorusSite N) (i j : Fin 4) : torusNorm (x i - x j) ≤ torusDiam x :=
  le_ciSup (f := fun p : Fin 4 × Fin 4 => torusNorm (x p.1 - x p.2)) (Set.finite_range _).bddAbove (i, j)

private theorem inv_moment_le {B : UpperBlock} {c C : ℝ} (hc : 0 < c) (hR : 0 < B.R) (h0 : ∀ x, 0 ≤ B.S⁻¹ x 0) (h : ∑ x, B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R) ≤ C / B.ρ) :
    ∑ x, B.S⁻¹ x 0 * (1 + torusNorm x / B.R) ^ 20 ≤ C * (1 + 20 / c) ^ 20 / B.ρ := by
  calc ∑ x, B.S⁻¹ x 0 * (1 + torusNorm x / B.R) ^ 20 ≤ ∑ x, (1 + 20 / c) ^ 20 * (B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R)) := by
        refine sum_le_sum fun x _ => (mul_le_mul_of_nonneg_left (weight_le hc (div_nonneg (FiniteSet.torusNorm_nonneg x) hR.le)) (h0 x)).trans_eq ?_
        rw [mul_div_assoc]
        ring
    _ ≤ (1 + 20 / c) ^ 20 * (C / B.ρ) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem one_le_mass {B : UpperBlock} {m M : ℝ} (hr : 0 < B.r) (h0 : 0 ≤ B.ε) (h1 : B.ε ≤ 1 / 10) (hm : 0 < m)
    (hΓ : ∀ s ∈ Set.Icc (1 / 5 : ℝ) 1, m ≤ Real.Gamma s ∧ Real.Gamma s ≤ M) : 1 ≤ M * (B.d * B.r ^ B.α) := by
  obtain ⟨g1, g2⟩ := hΓ (1 - alphaExp B.ε / 2) ⟨by unfold alphaExp; linarith, by unfold alphaExp; linarith⟩
  have hg : 0 < Real.Gamma (1 - alphaExp B.ε / 2) := hm.trans_le g1
  have e : B.d * B.r ^ B.α = (Real.Gamma (1 - alphaExp B.ε / 2))⁻¹ := by
    have : B.r ^ alphaExp B.ε ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    rw [UpperBlock.d, UpperBlock.α, cutMass, Real.rpow_neg hr.le]
    field_simp
  rw [e, ← div_eq_mul_inv, one_le_div hg]
  exact g2

private theorem sum_triple (B : UpperBlock) : ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] =
    ∑ x : Fin 3 → TorusSite B.N, signedCumulant (torusCutLaw B.N B.ε B.g B.lam B.r 0) ![0, x 0, x 1, x 2] := by
  rw [← (tripleEquiv (TorusSite B.N)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

private theorem sum_pinned (B : UpperBlock) : ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] * (1 + torusNorm (z - y) / B.r) =
    ∑ x : PinnedFamily (TorusSite B.N) 4, B.V₂ x.1 * (1 + torusNorm (x.1 2 - x.1 1) / B.r) := by
  rw [← (pinEquiv (TorusSite B.N)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

private theorem linear_weight_le {c a u : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hu : a ≤ u) : 1 + a ≤ (1 + 1 / c) * Real.exp (c * u) := by
  have h1 := Real.add_one_le_exp (c * u)
  have h2 : 0 < 1 / c := by positivity
  have h3 : 1 / c * (c * u) = u := by field_simp
  calc 1 + a ≤ (1 + 1 / c) * (c * u + 1) := by nlinarith [mul_nonneg hc.le (ha.trans hu)]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem V_row_le {B : UpperBlock} {c K : ℝ} (hc : 0 < c) (hr : 0 < B.r) (hV : ∀ x, 0 ≤ B.V₂ x)
    (h : ∑ x : PinnedFamily (TorusSite B.N) 4, Real.exp (c * torusDiam x.1 / B.r) * signedCumulant (torusCutLaw B.N B.ε B.g B.lam B.r 0) x.1 ≤ K) :
    ∑ y, ∑ z, ∑ w, B.V₂ ![0, y, z, w] * (1 + torusNorm (z - y) / B.r) ≤ (1 + 1 / c) * K := by
  rw [sum_pinned]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h1 := linear_weight_le hc (div_nonneg (FiniteSet.torusNorm_nonneg (x.1 2 - x.1 1)) hr.le) (div_le_div_of_nonneg_right (torusNorm_le_diam x.1 2 1) hr.le)
  refine (mul_le_mul_of_nonneg_left h1 (hV x.1)).trans_eq ?_
  rw [mul_div_assoc]
  change signedCumulant (torusCutLaw B.N B.ε B.g B.lam B.r 0) x.1 * _ = _
  ring

/-- The facts hold in the setting of Section 19. -/
theorem exists_chaosFacts : ∀ᶠ Cw in atTop, ∀ T : GoodTorusConstants, ∃ C₀ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C > (0 : ℝ),
    ForStaticConstants Cw fun A => ∃ εstar ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo 0 εstar, ForBlocks T A.Rstar ε (ChaosFacts C₀ c₀ C) := by
  have hblock : ForUpperConstants fun T Rstar C c ε => ForBlocks T Rstar ε (BlockFacts C c) :=
    forUpperConstants_of_block (P := fun C c _ B => BlockFacts C c B) fun C₀ c₀ h h' => ⟨C₀, h, c₀, h', fun B hB => hB⟩
  obtain ⟨m, hm, M, hM, hΓ⟩ := KernelBounds.exists_Gamma_bounds
  filter_upwards [hblock, BlockLate.exists_lateFacts, blockBoundsStatic, blockKernelsSums, blockKernelsMoments, goodTorusBounds] with Cw h1 h2 h3 h4 h5 h6 T
  obtain ⟨C₀, hC₀, c₀, hc₀, h1⟩ := h1 T
  obtain ⟨C₂, hC₂, c₂, hc₂, h2⟩ := h2 T
  obtain ⟨C₃, hC₃, -, -, h3⟩ := h3 T
  obtain ⟨C₄, hC₄, -, -, h4⟩ := h4 T
  obtain ⟨C₅, hC₅, c₅, hc₅, h5⟩ := h5 T
  obtain ⟨c₆, C₆, hc₆, hC₆, h6⟩ := h6 T
  set a₅ := C₅ * (1 + 20 / c₅) ^ 20 with ha₅
  set a₆ := (1 + 1 / c₆) * C₆ * (3 + C₂) with ha₆
  have ha₅0 : 0 < a₅ := by positivity
  have ha₆0 : 0 < a₆ := by positivity
  refine ⟨C₀, hC₀, c₀, hc₀, C₃ + C₄ + a₅ + a₆ + M, by positivity, (((((h1.and h2).and h3).and h4).and h5).and h6).mono ?_⟩
  set C := C₃ + C₄ + a₅ + a₆ + M with hC
  rintro A - ⟨⟨⟨⟨⟨⟨ε₁, hε₁, h1⟩, hA, ε₂, hε₂, hε₂1, h2⟩, ε₃, hε₃, h3⟩, ε₄, hε₄, h4⟩, ε₅, hε₅, h5⟩, ε₆, hε₆, h6⟩
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min ε₅ ε₆), ⟨lt_min (lt_min (lt_min hε₁.1 hε₂.1) (lt_min hε₃.1 hε₄.1)) (lt_min hε₅.1 hε₆),
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt hε₁.2))⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ B rfl hB
  simp only [lt_min_iff] at hε
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩ := hε
  have l0 : B.ε ≤ 1 / 10 := l2.le.trans hε₂1
  have F := h1 B.ε ⟨h0, l1⟩ B rfl hB
  have hcon := F.contractive
  obtain ⟨hr, hG⟩ := BlockLate.of_setting hB hA h0 l0
  have hL := h2 B.ε ⟨h0, l2⟩ B.g B.lam B.N B.r hB.late hG
  have hSt := (h3 B.ε ⟨h0, l3⟩ B.g B.lam B.N B.r hB.coupling_lt_top hB.late hG).2.2
  have hSu := (h4 B.ε ⟨h0, l4⟩ B rfl hB).2
  obtain ⟨u1, u2, -, u3⟩ := h5 B.ε ⟨h0, l5⟩ B rfl hB
  have hGo := ((h6 B.ε h0 l6 B.g hB.good.ferroParam.1 B.lam B.N B.r hG).1 B.r ⟨hr, le_rfl⟩).2.2.2.1
  have hr0 := hB.pos
  have hR0 : 0 < B.R := hr0.trans hB.lt
  have hρ := rho_pos F
  have hd := mass_pos F
  have hV := V_nonneg hcon
  have e3 : C₃ ≤ C := by rw [hC]; linarith
  have e4 : C₄ ≤ C := by rw [hC]; linarith
  have e5 : a₅ ≤ C := by rw [hC]; linarith
  have e6 : a₆ ≤ C := by rw [hC]; linarith
  have e7 : M ≤ C := by rw [hC]; linarith
  refine
    { block := F
      eps_le := l0
      one_le_K := hB.one_le
      K_le := hB.le_log
      unit := u1
      inv_nonneg := fun x y => (u2 x y).2
      inv_moment := ?_
      mass_low := ?_
      V_nonneg := hV
      V_sum := ?_
      V_row := ?_
      sum_three := ?_ }
  · exact (inv_moment_le hc₅ hR0 (fun x => (u2 x 0).2) u3).trans (div_le_div_of_nonneg_right e5 hρ.le)
  · exact (one_le_mass hr0 h0.le l0 hm hΓ).trans (mul_le_mul_of_nonneg_right e7 (mul_pos hd (Real.rpow_pos_of_pos hr0 _)).le)
  · rw [sum_triple]
    refine hSt.trans ?_
    have h7 : 1 + C₃ * B.ε ≤ 1 + C * B.ε := by linarith [mul_le_mul_of_nonneg_right e3 h0.le]
    have h8 : 0 ≤ (4 * Real.pi ^ 2 / 3) * B.ε * B.r ^ (-B.ε) * (∑ x, B.G 0 0 x) ^ 4 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) h0.le) (Real.rpow_nonneg hr0.le _)) (Even.pow_nonneg (by decide) _)
    have h9 := mul_le_mul_of_nonneg_right h7 h8
    simp only [← mul_assoc] at h9 ⊢
    exact h9
  · refine (V_row_le hc₆ hr0 hV hGo).trans ?_
    have hgr := BlockStatic.coupling_le hC₂ h0 (by linarith) hL.coupling_le
    have hp : 0 < B.r ^ (3 + 2 * alphaExp B.ε) := Real.rpow_pos_of_pos hr0 _
    calc _ ≤ (1 + 1 / c₆) * (C₆ * ((3 + C₂) * B.ε) * B.r ^ (3 + 2 * alphaExp B.ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr hC₆.le) hp.le) (by positivity)
      _ = a₆ * B.ε * B.r ^ (3 + 2 * alphaExp B.ε) := by rw [ha₆]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e6 h0.le) hp.le
  · exact hSu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e4 (Real.rpow_nonneg hr0.le _)) (Real.rpow_nonneg hρ.le _))

end Phi44Eps.Proofs.Chaos
