module

public import Phi44Eps.Statements.S10.FixedPoint
public import Phi44Eps.Proofs.S20.Weights.Setting
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S20.Kernels.Lower
import Phi44Eps.Proofs.S20.Kernels.Levels
import Phi44Eps.Proofs.S20.Kernels.Weight
import Phi44Eps.Proofs.S20.Weights.ThetaFree
import Phi44Eps.Proofs.S8.CouplingSize.Late
import Phi44Eps.Proofs.S8.CriticalMass.Main

/-!
# What Lemma 20.11 uses at the levels of a block

Paper `paper/phi44eps.tex`, lines 8656, 8785, 9088–9115. `Late` collects, for the levels `0 ≤ s ≤ t ≤ K-1` of a block: the bounds of the weak region for the critical field (e.flow.weakshape), `1 ≤ y_r ≤ 1 + Cε` (Theorem A),
`|g_r - g_*| ≤ C ε²` (e.thm.Alate and the data of the fixed point), (e.vol.row4), (e.lower.Thetazero) and Lemma 20.5. `forLowerBlocks_of_late` gives the order of the constants of the section.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal

namespace Phi44Eps.Proofs.LongWave

open MovingWeights

/-- The properties of the levels `0 ≤ s ≤ t ≤ K-1` of a block. `c`, `C` are the constants of `Facts`, `c₁` is a rate and `D ≥ 1` a constant and an exponent of `Ξ`. -/
structure Late (S : StaticConstants) (G : GoodTorusConstants) (c C c₁ D : ℝ) (B : LowerBlock) (R : ℝ) : Prop extends Facts S G c C B R where
  Cw_nonneg : 0 ≤ S.Cw
  one_le_D : 1 ≤ D
  c₁_pos : 0 < c₁
  two_le : 2 ≤ B.Ξ
  eps_le : B.ε ≤ 1 / 10
  critical : IsFerroParam B.g (-criticalMass B.ε B.g)
  chi : ∀ t ∈ Set.Icc 0 B.last, cutSusceptibility B.ε B.g (criticalMass B.ε B.g) (B.len t) < ⊤
  weak : ∀ t ∈ Set.Icc 0 B.last, WeakBounds S.Cw B.ε B.g (criticalMass B.ε B.g) (B.len t)
  mass : ∀ t ∈ Set.Icc 0 B.last, 1 ≤ B.d t * cutChi B.ε B.g (criticalMass B.ε B.g) (B.len t) ∧ B.d t * cutChi B.ε B.g (criticalMass B.ε B.g) (B.len t) ≤ 1 + D * B.ε
  star : 0 < B.gStar ∧ B.gStar ≤ D * B.ε
  near : ∀ t ∈ Set.Icc 0 B.last, |runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) - B.gStar| ≤ D * B.ε ^ 2
  free : ∀ t ∈ Set.Icc 0 B.last, ∀ x y : TorusSite B.N, |(B.mat (B.symHeat t) * B.thetaFree t) x y| ≤ D * B.ε * B.len t ^ (-3 : ℝ) / (1 + torusNorm (x - y) / B.len t) ^ 100
  cumulant : ∀ t ∈ Set.Icc 0 B.last,
    ∑ x : PinnedFamily (TorusSite B.N) 4, Real.exp (c₁ * torusDiam x.1 / B.len t) * signedCumulant (torusCutLaw B.N B.ε B.g B.lam (B.len t) 0) x.1 ≤ D * B.ε * B.len t ^ (3 + 2 * B.α)
  kernels : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ B.last →
    (∀ x, |B.op (B.symKer s t) x| + |B.op (B.symCov s t) x| + B.len s * B.gradAt (B.op (B.symCov s t)) x ≤
      B.Ξ ^ D * Real.exp (-(2 * (t - s))) * B.len s ^ (-3 : ℝ) / (1 + torusNorm x / B.len s) ^ 100) ∧
    (∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ D * Real.exp (-(B.α * (t - s))) ∧ B.mat (B.symKer s t) = B.mat (B.symHeat s) * Matrix.circulant q) ∧
    (∃ q : B.Fld, ∑ x, |q x| ≤ B.Ξ ^ D ∧ B.mat (B.symCov s t) = B.mat (B.symHeat s) * Matrix.circulant q) ∧
    ∑ x, B.op (B.symKer s t) x = 0

theorem eventually_late (h : FixedPointData.Stmt) : ForLowerConstants fun S G => 1 ≤ S.Rstar ∧ ∃ c C c₁ D : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ D ∧ ∀ cΞ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₁ : ℝ, 0 < ε₁ ∧
    ∀ (B : LowerBlock) (R : ℝ), B.cΞ = cΞ → B.Setting S G ε₁ R → Late S G c C c₁ D B R := by
  obtain ⟨ε₀, C₀, hε₀, h⟩ := h
  obtain ⟨C₁, hC₁, hker⟩ := lowerKernels 100 2
  have hπ : 0 < 2 * Real.pi ^ 2 / 9 := by positivity
  filter_upwards [eventually_facts, goodTorusBounds, lateCoupling, criticalMassFlowCritical, thetaFreeBound, eventually_ge_atTop 0] with Cw f1 f2 ⟨C₂, f3⟩ ⟨C₃, f4⟩ f5 hCw G
  obtain ⟨c₁, C₄, hc₁, hC₄, f2⟩ := f2 G
  refine ((((f1 G).and f2).and (f3.and f4)).and (f5 G)).mono ?_
  rintro S rfl ⟨⟨⟨⟨hS, c, C, ε₁, hc, hC, hε₁, f1⟩, ε₂, hε₂, f2⟩, ⟨ε₃, hε₃, f3⟩, ε₄, hε₄, f4⟩, C₅, hC₅, f5⟩
  set a : ℝ := 2 * Real.pi ^ 2 / 9 with ha
  have a0 := abs_nonneg C₀
  have a2 := abs_nonneg C₂
  have a3 := abs_nonneg C₃
  set D : ℝ := 1 + C₁ + C₄ * C + C₅ + |C₃| * C + (a + |C₀|) + (|C₀| + |C₂|) with hD
  have hp1 : 0 ≤ C₄ * C := by positivity
  have hp2 : 0 ≤ |C₃| * C := by positivity
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  refine ⟨hS, c, C, c₁, D, hc, hC, hD1, fun cΞ hcΞ => ?_⟩
  obtain ⟨ε₅, hε₅, f5⟩ := f5 cΞ hcΞ
  obtain ⟨ε₆, hε₆, hker⟩ := hker cΞ hcΞ
  refine ⟨min (min (min ε₀ ε₁) (min ε₂ ε₃)) (min (min ε₄ ε₅) (min ε₆ (min (1 / 10) (2 ^ (-cΞ⁻¹) : ℝ)))), by positivity, fun B R hBc hB => ?_⟩
  have hlt := hB.ε_lt
  simp only [lt_min_iff] at hlt
  obtain ⟨⟨⟨l0, l1⟩, l2, l3⟩, ⟨l4, l5⟩, l6, l7, l8⟩ := hlt
  have ms (ε' : ℝ) (h' : B.ε < ε') : B.Setting S G ε' R := ⟨hB.ε_pos, h', hB.g_lt_top, hB.good, hB.late, hB.le_R⟩
  have hF := f1 B R (ms _ l1)
  have h0 := hB.ε_pos
  have hg := hB.good.ferroParam.1
  have hsub {t : ℝ} (ht : t ∈ Set.Icc 0 B.last) : t ∈ Set.Icc (-1) B.last := ⟨by linarith [ht.1], ht.2⟩
  have hε2 : B.ε ^ 2 ≤ B.ε := by nlinarith
  have hΞ : 2 ≤ B.Ξ := two_le_Ξ (hBc ▸ hcΞ) h0 (hBc ▸ l8.le)
  have hexp (E : ℝ) (hE : E ≤ D) : B.Ξ ^ E ≤ B.Ξ ^ D := Real.rpow_le_rpow_of_exponent_le (by linarith) hE
  obtain ⟨-, g2, g3, -⟩ := h B.ε h0 l0
  obtain ⟨-, w1, w2, w3, -⟩ := f4 B.ε h0.le l4 B.g hg
  have hstar : B.gStar ≤ (a + |C₀|) * B.ε := by
    have h1 := (abs_le.1 g2).2
    have h2 : C₀ * B.ε ^ 2 ≤ |C₀| * B.ε := mul_le_mul (le_abs_self _) hε2 (sq_nonneg _) a0
    unfold LowerBlock.gStar
    linarith
  exact
    { toFacts := hF
      Cw_nonneg := hCw
      one_le_D := hD1
      c₁_pos := hc₁
      two_le := hΞ
      eps_le := l7.le
      critical := w1
      chi := fun t ht => (w2 (B.len t) (hF.Rstar_le t (hsub ht))).chi_lt_top
      weak := fun t ht => (w2 (B.len t) (hF.Rstar_le t (hsub ht))).bounds
      mass := fun t ht => by
        obtain ⟨m1, m2⟩ := w3 (B.len t) (hF.Rstar_le t (hsub ht))
        refine ⟨m1, m2.trans ?_⟩
        have h1 := hF.coupling_le t (hsub ht)
        have h2 := (hF.coupling_pos t (hsub ht)).le
        have h3 : C₃ * runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) ≤ |C₃| * (C * B.ε) := mul_le_mul (le_abs_self _) h1 h2 a3
        have h4 : |C₃| * C * B.ε ≤ D * B.ε := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) h0.le
        linarith
      star := ⟨g3, hstar.trans (mul_le_mul_of_nonneg_right (by rw [hD]; linarith) h0.le)⟩
      near := fun t ht => by
        have h1 := ((f3 B.ε h0 l3 B.g hg).2 (B.len t) ((lateLengthWith_mono B.g (by norm_num) (by linarith) h0 (by linarith)).trans
          (hB.late.trans (LowerKernel.len_anti hF.r_pos ht.2)))).2
        have h2 : C₀ * B.ε ^ 2 + C₂ * B.ε ^ 2 ≤ D * B.ε ^ 2 := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by rw [hD]; linarith [le_abs_self C₀, le_abs_self C₂]) (sq_nonneg _)
        have h3 := abs_le.1 h1
        have h4 := abs_le.1 g2
        unfold LowerBlock.gStar
        exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
      free := fun t ht x y => by
        refine (f5 B R hBc (ms _ l5) t (hsub ht) x y).trans ?_
        have h1 : 0 ≤ B.len t ^ (-3 : ℝ) := Real.rpow_nonneg (B.len_pos hF.r_pos t).le _
        have h2 : 0 ≤ (1 + torusNorm (x - y) / B.len t) ^ 100 := (pow_pos (LowerKernel.wt_pos (B.len_pos hF.r_pos t) (x - y)) 100).le
        have h3 : C₅ ≤ D := by rw [hD]; linarith
        gcongr
      cumulant := fun t ht => by
        obtain ⟨-, -, -, h1, -⟩ := (f2 B.ε h0 l2 B.g hg B.lam B.N R hB.good).1 (B.len t) (hF.mem (hsub ht))
        refine h1.trans ?_
        have h2 := hF.coupling_le t (hsub ht)
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (B.len_pos hF.r_pos t).le _)
        calc C₄ * runningCoupling B.ε B.g (criticalMass B.ε B.g) (B.len t) ≤ C₄ * (C * B.ε) := mul_le_mul_of_nonneg_left h2 hC₄.le
          _ = C₄ * C * B.ε := by ring
          _ ≤ D * B.ε := mul_le_mul_of_nonneg_right (by rw [hD]; linarith) h0.le
      kernels := fun s t hs hst ht => by
        have h1 : 1 ≤ B.len B.last := hF.one_le B.last ⟨by linarith, le_rfl⟩
        have h2 : B.r₀ ≤ B.N := by simpa using hF.le_side (t := 0) ⟨by norm_num, by linarith⟩
        obtain ⟨-, -, k3, ⟨q, k4, k5⟩, ⟨q', k6, k7⟩, k8, -⟩ := hker B hBc h0 l6 h1 h2 s t hs hst ht
        have h3 := hexp C₁ (by rw [hD]; linarith)
        refine ⟨fun x => (k3 x).trans ?_, ⟨q, k4.trans ?_, k5⟩, ⟨q', k6.trans h3, k7⟩, k8.2.2.2.1⟩
        · have h4 : 0 ≤ B.len s ^ (-3 : ℝ) := Real.rpow_nonneg (B.len_pos hF.r_pos s).le _
          have h5 : 0 ≤ (1 + torusNorm x / B.len s) ^ 100 := (pow_pos (LowerKernel.wt_pos (B.len_pos hF.r_pos s) x) 100).le
          push_cast
          gcongr
        · gcongr }

/-- A statement that holds for all blocks with `Late` has the form `ForLowerConstants … ForLowerBlocks …`. -/
theorem forLowerBlocks_of_late (hfix : FixedPointData.Stmt) {P : ℝ → LowerBlock → Prop}
    (h : ∀ (S : StaticConstants) (G : GoodTorusConstants) (c C c₁ D : ℝ), 1 ≤ S.Rstar → 0 < c → 0 < C → 1 ≤ D → ∃ C' : ℝ, 0 < C' ∧
      ∀ (B : LowerBlock) (R : ℝ), Late S G c C c₁ D B R → P C' B) : ForLowerConstants fun S G => ForLowerBlocks S G P := by
  refine (eventually_late hfix).mono fun Cw hCw G => (hCw G).mono fun S _ ⟨hS, c, C, c₁, D, hc, hC, hD, hF⟩ => ?_
  obtain ⟨C', hC', h⟩ := h S G c C c₁ D hS hc hC hD
  refine ⟨C', hC', fun cΞ hcΞ => ?_⟩
  obtain ⟨ε₁, hε₁, hF⟩ := hF cΞ hcΞ
  exact ⟨ε₁, hε₁, fun B R hBc hB => h B R (hF B R hBc hB)⟩

end Phi44Eps.Proofs.LongWave
