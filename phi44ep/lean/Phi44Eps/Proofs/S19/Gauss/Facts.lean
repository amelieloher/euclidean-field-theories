module

public import Phi44Eps.Statements.S19.TransportStatements
import Phi44Eps.Proofs.Foundations.ObservationEnergy.Window
import Phi44Eps.Proofs.S15.GoodBounds.Main
import Phi44Eps.Proofs.S19.BlockBounds.Facts
import Phi44Eps.Proofs.S19.BlockBounds.Row
import Phi44Eps.Proofs.S19.BlockBounds.Size
import Phi44Eps.Proofs.S19.BlockBounds.Static
import Phi44Eps.Proofs.S19.BlockBounds.Weights
import Phi44Eps.Proofs.S19.Kernels.Moments
import Phi44Eps.Proofs.S19.Kernels.Sigma
import Phi44Eps.Proofs.S5.CumulantSigns.Proof
import Phi44Eps.Proofs.S5.FiniteSet.Periodic

/-!
# What the proof of Lemma 19.6 uses of a block

Paper `paper/phi44eps.tex`, lines 8176–8312. `BlockBds C c B` collects e.upper.rho, e.upper.row, e.upper.size, e.upper.mass, the first bound of Definition 15.2(ii) and (e.vol.row4) for the block `B`, with two
constants. `forUpperConstants_of_bds` puts them into the order of the constants of Section 19.
-/

public section

open Finset MeasureTheory Filter
open scoped ENNReal Matrix

namespace Phi44Eps.Proofs.GaussReduction

/-- The bounds for a block that are used in the proof of Lemma 19.6. -/
structure BlockBds (C c : ℝ) (B : UpperBlock) : Prop where
  one_le_C : 1 ≤ C
  c_pos : 0 < c
  contractive : B.IsContractive
  eps_pos : 0 < B.ε
  eps_le : B.ε ≤ 1
  /-- (e.upper.rho): `ρ ≥ ε^{1/10}`. -/
  eps_le_rho : B.ε ≤ B.ρ ^ 10
  mass_le : (1 - B.ρ) * B.y ≤ 1 - B.ρ / 2
  Q_row : ∀ k f : B.Fld, sqNorm (B.Q k *ᵥ f) ≤ C * B.ε ^ 2 * ∑ y, B.wr k y ^ 16 * f y ^ 2
  Q_sub : ∀ k f : B.Fld, sqNorm ((B.Q k - B.Q₂ k) *ᵥ f) ≤ C * B.ε ^ 4 * ∑ y, B.wr k y ^ 32 * f y ^ 2
  size_integrable : ∀ (h : B.Fld) (x : TorusSite B.N), Integrable (fun k => B.wr k x ^ 40) (B.obs h)
  size_le : ∀ (h : B.Fld) (x : TorusSite B.N), ∫ k, B.wr k x ^ 40 ∂B.obs h ≤ C * B.w h x ^ 40
  inv_nonneg : ∀ x y, 0 ≤ B.S⁻¹ x y
  isUnit_S : IsUnit B.S.det
  D_moment : ∑ x, B.D x 0 / B.d * Real.exp (c * torusNorm x / B.R) ≤ C
  S_moment : ∑ x, B.S⁻¹ x 0 * Real.exp (c * torusNorm x / B.R) ≤ C / B.ρ
  source : ∀ (k : B.Fld) (x : TorusSite B.N), ∑ y, (1 + torusNorm (x - y) / B.r) * |B.G 0 x y - B.G k x y| ≤ C * B.ε / B.d * B.wr k x ^ 8
  row_four : B.d * B.r ^ (-(3 + B.α)) * ∑ x : PinnedFamily (TorusSite B.N) 4, Real.exp (c * torusDiam x.1 / B.r) * B.V₂ x.1 ≤ C * B.ε

private theorem exp_mono_rate {N : ℕ} {c c' R : ℝ} (hR : 0 < R) (hc : c ≤ c') (x : TorusSite N) : Real.exp (c * torusNorm x / R) ≤ Real.exp (c' * torusNorm x / R) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (FiniteSet.torusNorm_nonneg x)) hR.le)

/-- `ρ^{10} = e^{-10αK} ≥ ε`. -/
private theorem eps_le_rho_pow {T : GoodTorusConstants} {Rstar : ℝ} {B : UpperBlock} (hB : B.Setting T Rstar) (h0 : 0 < B.ε) (h1 : B.ε ≤ 1 / 10) : B.ε ≤ B.ρ ^ 10 := by
  have hR : 0 < B.R := hB.pos.trans hB.lt
  have hα : B.α ≤ 8 / 5 := by change alphaExp B.ε ≤ _; unfold alphaExp; linarith
  have hΓ : Real.Gamma (1 - alphaExp B.ε / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by unfold alphaExp; linarith)).ne'
  rw [UpperBlock.rho_eq hB.pos hR hΓ, ← Real.exp_nat_mul]
  have h2 : Real.log (1 / B.ε) = -Real.log B.ε := by rw [one_div, Real.log_inv]
  have h3 := hB.le_log
  rw [h2] at h3
  have h4 : 0 ≤ B.K := zero_le_one.trans hB.one_le
  have h5 : B.α * B.K ≤ 8 / 5 * B.K := mul_le_mul_of_nonneg_right hα h4
  calc B.ε = Real.exp (Real.log B.ε) := (Real.exp_log h0).symm
    _ ≤ _ := Real.exp_le_exp.2 (by push_cast; linarith)

/-- The number `d_r r^{-(3+α)} r^{3+2α} = d_r r^α`. -/
private theorem mass_power {d r a : ℝ} (hr : 0 < r) : d * r ^ (-(3 + a)) * r ^ (3 + 2 * a) = d * r ^ a := by
  rw [mul_assoc, ← Real.rpow_add hr]
  congr 2
  ring

/-- A statement of Section 19 follows from these bounds. -/
theorem forUpperConstants_of_bds {P : (C ε : ℝ) → UpperBlock → Prop} (H : ∀ C₀ c₀ : ℝ, 1 ≤ C₀ → 0 < c₀ → ∃ C > (0 : ℝ), ∀ B : UpperBlock, BlockBds C₀ c₀ B → P C B.ε B) :
    ForUpperConstants fun T Rstar C _ ε => ForBlocks T Rstar ε (P C ε) := by
  filter_upwards [BlockLate.exists_lateFacts, blockBoundsRow, blockBoundsSize, blockKernelsMoments, blockKernelsSymbols, goodTorusBounds] with Cw h1 h2 h3 h4 h5 h6 T
  obtain ⟨C₁, hC₁, c₁, hc₁, h1⟩ := h1 T
  obtain ⟨C₂, hC₂, c₂, -, h2⟩ := h2 T
  obtain ⟨C₃, hC₃, c₃, -, h3⟩ := h3 T
  obtain ⟨C₄, hC₄, c₄, hc₄, h4⟩ := h4 T
  obtain ⟨C₅, -, c₅, -, h5⟩ := h5 T
  obtain ⟨c₆, C₆, hc₆, hC₆, h6⟩ := h6 T
  have hT := T.Ck_pos 1
  set A := (3 + C₁) * C₁ with hA
  have hA0 : 0 < A := by positivity
  set C₀ := 1 + C₂ + C₃ + C₄ + T.Ck 1 * A + C₆ * A with hC₀
  have p1 : 0 < T.Ck 1 * A := mul_pos hT hA0
  have p2 : 0 < C₆ * A := mul_pos hC₆ hA0
  set c₀ := min c₄ c₆ with hc₀
  obtain ⟨C, hC, H⟩ := H C₀ c₀ (by rw [hC₀]; linarith) (lt_min hc₄ hc₆)
  refine ⟨C, hC, 1, one_pos, (((((h1.and h2).and h3).and h4).and h5).and h6).mono ?_⟩
  rintro S - ⟨⟨⟨⟨⟨⟨hS, ε₁, hε₁, hε₁1, h1⟩, ε₂, hε₂, h2⟩, ε₃, hε₃, h3⟩, ε₄, hε₄, h4⟩, ε₅, hε₅, h5⟩, ε₆, hε₆, h6⟩
  refine ⟨min ε₁ (min ε₂ (min ε₃ (min ε₄ (min ε₅ ε₆)))), ⟨lt_min hε₁.1 (lt_min hε₂.1 (lt_min hε₃.1 (lt_min hε₄.1 (lt_min hε₅.1 hε₆)))), (min_le_left _ _).trans_lt hε₁.2⟩, ?_⟩
  rintro ε ⟨h0, hε⟩ B rfl hB
  simp only [lt_min_iff] at hε
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hε
  have hε10 : B.ε ≤ 1 / 10 := l1.le.trans hε₁1
  obtain ⟨hr, hG⟩ := BlockLate.of_setting hB hS h0 hε10
  have F := h1 B.ε ⟨h0, l1⟩ B.g B.lam B.N B.r hB.late hG
  have h2 := h2 B.ε ⟨h0, l2⟩ B rfl hB
  have h3 := h3 B.ε ⟨h0, l3⟩ B rfl hB
  obtain ⟨m1, m2, m3, m4⟩ := h4 B.ε ⟨h0, l4⟩ B rfl hB
  obtain ⟨-, -, -, s1, -, s2⟩ := h5 B.ε ⟨h0, l5⟩ B rfl hB
  have hmem : B.r ∈ Set.Icc S.Rstar B.r := ⟨hr, le_rfl⟩
  obtain ⟨g0, -, -, g1, -⟩ := (h6 B.ε h0 l6 B.g hG.ferroParam.1 B.lam B.N B.r hG).1 B.r hmem
  have hR : 0 < B.R := hB.pos.trans hB.lt
  have hd : 0 < B.d := F.mass_pos
  have hρ0 : 0 < B.ρ := div_pos (BlockLate.LateFacts.mass_pos (h1 B.ε ⟨h0, l1⟩ B.g B.lam B.N B.R (hB.late.trans hB.lt.le) hB.good)) hd
  have hy : (1 - B.ρ) * B.y ≤ 1 - B.ρ / 2 := by linarith
  have hgr := BlockStatic.coupling_le hC₁ h0 (by linarith) F.coupling_le
  set gr := runningCoupling B.ε B.g (criticalMass B.ε B.g) B.r with hgrdef
  have hp : 0 < B.r ^ B.α := Real.rpow_pos_of_pos hB.pos _
  have hdp : B.d * B.r ^ B.α ≤ C₁ := F.mass_mul_le
  have hgA : gr * (B.d * B.r ^ B.α) ≤ A * B.ε := by
    calc gr * (B.d * B.r ^ B.α) ≤ (3 + C₁) * B.ε * C₁ := mul_le_mul hgr hdp (mul_pos hd hp).le (by positivity)
      _ = _ := by rw [hA]; ring
  have hwr (k : B.Fld) (x : TorusSite B.N) : 0 ≤ B.wr k x := BlockWeights.amp_nonneg hB.pos k x
  have hw (h : B.Fld) (x : TorusSite B.N) : 0 ≤ B.w h x := BlockWeights.amp_nonneg hR h x
  have hsum (k f : B.Fld) (m : ℕ) : 0 ≤ ∑ y, B.wr k y ^ m * f y ^ 2 := sum_nonneg fun y _ => mul_nonneg (pow_nonneg (hwr k y) m) (sq_nonneg _)
  refine H B
    { one_le_C := by rw [hC₀]; linarith
      c_pos := lt_min hc₄ hc₆
      contractive := { nonneg := h0.le, le := by linarith, ferroParam := hB.good.ferroParam, pos := hB.pos, lt := hB.lt, mass_lt := by linarith }
      eps_pos := h0
      eps_le := by linarith
      eps_le_rho := eps_le_rho_pow hB h0 hε10
      mass_le := hy
      Q_row := fun k f => (((h2 k).2 f).1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) (by positivity)) (hsum k f 16))
      Q_sub := fun k f => (((h2 k).2 f).2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) (by positivity)) (hsum k f 32))
      size_integrable := fun h x => (h3 h x).1
      size_le := fun h x => ?_
      inv_nonneg := fun x y => (m2 x y).2
      isUnit_S := m1
      D_moment := ?_
      S_moment := ?_
      source := fun k x => ?_
      row_four := ?_ }
  · have a0 : 0 ≤ torusSourceAmplitude B.N B.ε B.R x h := BlockWeights.amplitude_nonneg hR h x
    have a1 : (B.r / B.R) ^ ((3 - B.α) / 2) ≤ 1 := Real.rpow_le_one (div_nonneg hB.pos.le hR.le) ((div_le_one hR).2 hB.lt.le) (by change 0 ≤ (3 - alphaExp B.ε) / 2; unfold alphaExp; linarith)
    have a2 : 0 ≤ (B.r / B.R) ^ ((3 - B.α) / 2) := Real.rpow_nonneg (div_nonneg hB.pos.le hR.le) _
    refine (h3 h x).2.trans (mul_le_mul (by rw [hC₀]; linarith) (pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg a2 a0)) (add_le_add_right (mul_le_of_le_one_left a0 a1) 1) 40) (pow_nonneg (add_nonneg zero_le_one (mul_nonneg a2 a0)) 40) (by rw [hC₀]; linarith))
  · exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (exp_mono_rate hR (min_le_left _ _) x) (div_nonneg (m2 x 0).1 hd.le)).trans (m3.trans (by rw [hC₀]; linarith))
  · exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (exp_mono_rate hR (min_le_left _ _) x) (m2 x 0).2).trans (m4.trans (div_le_div_of_nonneg_right (by rw [hC₀]; linarith) hρ0.le))
  · have b1 := hG.source_first B.r hmem k x 1
    simp only [pow_one] at b1
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (hwr k x) 8))
    rw [le_div_iff₀ hd]
    calc T.Ck 1 * gr * B.r ^ alphaExp B.ε * B.d = T.Ck 1 * (gr * (B.d * B.r ^ B.α)) := by rw [UpperBlock.α]; ring
      _ ≤ T.Ck 1 * (A * B.ε) := mul_le_mul_of_nonneg_left hgA hT.le
      _ = T.Ck 1 * A * B.ε := by ring
      _ ≤ C₀ * B.ε := mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) h0.le
  · have q0 : 0 < B.d * B.r ^ (-(3 + B.α)) := mul_pos hd (Real.rpow_pos_of_pos hB.pos _)
    have q1 (x : PinnedFamily (TorusSite B.N) 4) : Real.exp (c₀ * torusDiam x.1 / B.r) * B.V₂ x.1 ≤ Real.exp (c₆ * torusDiam x.1 / B.r) * B.V₂ x.1 := by
      have hV : 0 ≤ B.V₂ x.1 :=
        ((cumulantSigns (TorusSite B.N) B.g (Fin 4) x.1 (by simp only [Fintype.card_fin]; decide) (by simp)).1 (-B.lam) _ hG.ferroParam
          (ObsEnergy.isFerromagnetic_torusMatrix_cut ⟨h0.le, by linarith⟩ B.lam hB.pos)).2
      have hD : 0 ≤ torusDiam x.1 := Real.iSup_nonneg fun p => FiniteSet.torusNorm_nonneg _
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hD) hB.pos.le)) hV
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => q1 x).trans g1) q0.le).trans ?_
    calc B.d * B.r ^ (-(3 + B.α)) * (C₆ * gr * B.r ^ (3 + 2 * alphaExp B.ε)) = C₆ * (gr * (B.d * B.r ^ (-(3 + B.α)) * B.r ^ (3 + 2 * B.α))) := by rw [UpperBlock.α]; ring
      _ = C₆ * (gr * (B.d * B.r ^ B.α)) := by rw [mass_power hB.pos]
      _ ≤ C₆ * (A * B.ε) := mul_le_mul_of_nonneg_left hgA hC₆.le
      _ = C₆ * A * B.ε := by ring
      _ ≤ C₀ * B.ε := mul_le_mul_of_nonneg_right (by rw [hC₀]; linarith) h0.le

end Phi44Eps.Proofs.GaussReduction
