module

public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.AnalyticBox
public import SigmaModel.Proofs.Drift.Schur.Input
public import SigmaModel.Proofs.Drift.Schur.SchurSymbols
public import SigmaModel.Proofs.Drift.Schur.WaveAmplitude

/-!
# Analyticity and the lower bound of the pole-cleared denominator

The principal amplitude stays positive on the real cube, and the nonprincipal
denominators stay nonzero on a fixed strip, as in L2321–L2326.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem ordinaryAlias_differentiable (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (l : Lattice) :
    Differentiable ℂ (fun p => Bg.aliasMomentum (ordinaryGrid φ L).mat p l) := by
  apply differentiable_pi.mpr
  intro i
  simp_rw [ordinaryAlias_apply φ hL]
  fun_prop

private theorem latticeWave_differentiable (x : Lattice) :
    Differentiable ℂ (fun p => Bg.latticeWave p x) := by
  unfold Bg.latticeWave
  fun_prop

theorem aliasPlus_differentiable (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (l : Lattice) :
    Differentiable ℂ (fun p => aliasPlus (ordinaryGrid φ L) p l) := by
  unfold aliasPlus Bg.blockAmplitude
  apply Differentiable.fun_sum
  intro k _
  exact (differentiable_const _).mul
    ((latticeWave_differentiable k.val).comp (ordinaryAlias_differentiable φ hL l))

theorem aliasMinus_differentiable (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (l : Lattice) :
    Differentiable ℂ (fun p => aliasMinus (ordinaryGrid φ L) p l) := by
  unfold aliasMinus Bg.blockAmplitude
  apply Differentiable.fun_sum
  intro k _
  exact (differentiable_const _).mul
    ((latticeWave_differentiable k.val).comp (ordinaryAlias_differentiable φ hL l).neg)

theorem aliasWave_differentiable (φ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (l x : Lattice) :
    Differentiable ℂ (fun p => Bg.latticeWave (Bg.aliasMomentum (ordinaryGrid φ L).mat p l) x) :=
  (latticeWave_differentiable x).comp (ordinaryAlias_differentiable φ hL l)

theorem aliasDispersion_differentiable {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {κ : Lattice → ℝ} {h r b : ℝ} (hb : b / (L : ℝ) ≤ h)
    (hd : DifferentiableOn ℂ (waveSymbol κ) (Bg.momentumStrip h)) (l : Lattice) :
    DifferentiableOn ℂ (fun p => aliasDispersion (ordinaryGrid φ L) κ p l) (aliasBox r b) := by
  unfold aliasDispersion
  apply DifferentiableOn.mul (differentiableOn_const _)
  refine hd.comp (ordinaryAlias_differentiable φ hL l).differentiableOn ?_
  intro p hp i
  change |(Bg.aliasMomentum (ordinaryGrid φ L).mat p l i).im| < h
  rw [ordinaryAlias_apply φ (L := L) hL]
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  have he : (((p i + momentumPeriod l i) / (L : ℂ)).im) = (p i).im / L := by
    simp [momentumPeriod, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.mul_im]
  rw [he, abs_div, abs_of_pos hLr]
  exact ((div_lt_div_iff_of_pos_right hLr).mpr (hp.2 i)).trans_le hb

theorem aliasDenominator_differentiable {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {κ : Lattice → ℝ} {r b : ℝ}
    (hd : ∀ l, DifferentiableOn ℂ (fun p => aliasDispersion (ordinaryGrid φ L) κ p l)
      (aliasBox r b))
    (hd₀ : ∀ l ∈ (ordinaryGrid φ L).block.erase 0, ∀ p ∈ aliasBox r b,
      aliasDispersion (ordinaryGrid φ L) κ p l ≠ 0) :
    DifferentiableOn ℂ (aliasDenominator (ordinaryGrid φ L) κ) (aliasBox r b) := by
  unfold aliasDenominator schurDenominator
  have hw (l : Lattice) : DifferentiableOn ℂ
      (fun p => aliasPlus (ordinaryGrid φ L) p l * aliasMinus (ordinaryGrid φ L) p l)
        (aliasBox r b) :=
    (aliasPlus_differentiable φ hL l).differentiableOn.mul
      (aliasMinus_differentiable φ hL l).differentiableOn
  apply (hw 0).add
  apply (hd 0).mul
  apply (differentiableOn_const _).add
  apply DifferentiableOn.fun_sum
  intro l hl
  simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def, aliasDenominator] using
    (hw l).mul ((hd l).inv (hd₀ l hl))

private theorem ordinaryAlias_real {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℝ) (l : Lattice) :
    realMomentum (fun i => (Bg.aliasMomentum (ordinaryGrid φ L).mat (realMomentum p) l i).re) =
      Bg.aliasMomentum (ordinaryGrid φ L).mat (realMomentum p) l := by
  funext i
  apply Complex.ext
  · simp [realMomentum]
  · rw [ordinaryAlias_apply φ (L := L) hL]
    simp [realMomentum, momentumPeriod, Complex.mul_im, ← Complex.ofReal_natCast,
      Complex.div_ofReal_im]

private theorem realDispersionNonneg {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {κ : Lattice → ℝ} (hs : Summable (fun x => |κ x|)) (he : ∀ x, κ (-x) = κ x)
    (hell : ∀ q : Fin 2 → ℝ, (∀ i, |q i| ≤ Real.pi) → 0 ≤ formSymbol κ q)
    (p : Fin 2 → ℝ) (l : Lattice) :
    ∃ d : ℝ, 0 ≤ d ∧ aliasDispersion (ordinaryGrid φ L) κ (realMomentum p) l = (d : ℂ) := by
  let g := ordinaryGrid φ L
  let k := Bg.aliasMomentum g.mat (realMomentum p) l
  obtain ⟨z, n, hz, hk⟩ := momentum_center k
  have hi (i : Fin 2) : (z i).im = 0 := by
    have hki := congrFun (ordinaryAlias_real (φ := φ) hL p l) i
    have him : (k i).im = 0 := by
      have h := congrArg Complex.im hki
      simpa only [realMomentum, Complex.ofReal_im] using h.symm
    rw [hk, Pi.add_apply, Complex.add_im] at him
    simpa [momentumPeriod, Complex.mul_im] using him
  let q i := (z i).re
  have hq : realMomentum q = z := funext fun i => Complex.ext rfl (hi i).symm
  refine ⟨(g.block.card : ℝ) * formSymbol κ q, mul_nonneg (by positivity) (hell q hz), ?_⟩
  change (g.block.card : ℂ) * waveSymbol κ k = _
  rw [hk, waveSymbol_periodic_shift, ← hq, waveSymbol_real he hs, Complex.ofReal_mul,
    Complex.ofReal_natCast]

private theorem realAmplitudeWeight {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    (p : Fin 2 → ℝ) (l : Lattice) :
    aliasPlus (ordinaryGrid φ L) (realMomentum p) l *
      aliasMinus (ordinaryGrid φ L) (realMomentum p) l =
      ((‖aliasPlus (ordinaryGrid φ L) (realMomentum p) l‖ ^ 2 : ℝ) : ℂ) := by
  let g := ordinaryGrid φ L
  have he : aliasMinus g (realMomentum p) l = (starRingEnd ℂ) (aliasPlus g (realMomentum p) l) := by
    unfold aliasMinus aliasPlus Bg.blockAmplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    rw [← ordinaryAlias_real (φ := φ) hL p l]
    simp only [wave_real_conj]
  rw [he, Complex.mul_conj', Complex.ofReal_pow]

theorem aliasDenominator_real_lower {φ : ℝ → ℝ} {L : ℕ} {A : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) {κ : Lattice → ℝ}
    (hs : Summable (fun x => |κ x|)) (he : ∀ x, κ (-x) = κ x)
    (hell : ∀ q : Fin 2 → ℝ, (∀ i, |q i| ≤ Real.pi) → 0 ≤ formSymbol κ q)
    (p : Fin 2 → ℝ) (hp : ∀ i, |p i| < 7 / 2) :
    (1 / 16 : ℝ) ≤ ‖aliasDenominator (ordinaryGrid φ L) κ (realMomentum p)‖ := by
  let g := ordinaryGrid φ L
  let P := realMomentum p
  have hL := hg.lawful.side_pos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  let q i := p i / L
  have hq : ∀ i, (L : ℝ) * |q i| ≤ 4 := fun i => by
    dsimp [q]
    rw [abs_div, abs_of_pos hLr, mul_comm (L : ℝ), div_mul_cancel₀ _ hLr.ne']
    exact (hp i).le.trans (by norm_num)
  have hqk : Bg.aliasMomentum g.mat P 0 = realMomentum q := by
    funext i
    change Bg.aliasMomentum (ordinaryGrid φ L).mat P 0 i = _
    rw [ordinaryAlias_apply φ (L := L) hL]
    simp [P, q, realMomentum, momentumPeriod, Complex.ofReal_div]
  have hA : (1 / 4 : ℝ) ≤ ‖aliasPlus g P 0‖ := by
    rw [aliasPlus, hqk]
    exact principalAmplitudeLower hg q hq
  have hsq := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 4 : ℝ)) hA 2
  obtain ⟨d₀, hd₀, hd₀'⟩ := realDispersionNonneg (φ := φ) (L := L) hL hs he hell p 0
  have hterm (l : Lattice) (_ : l ∈ g.block.erase 0) :
      0 ≤ ((aliasPlus g P l * aliasMinus g P l) / aliasDispersion g κ P l).re := by
    obtain ⟨d, hd, hd'⟩ := realDispersionNonneg (φ := φ) (L := L) hL hs he hell p l
    change 0 ≤ ((aliasPlus (ordinaryGrid φ L) (realMomentum p) l *
      aliasMinus (ordinaryGrid φ L) (realMomentum p) l) /
        aliasDispersion (ordinaryGrid φ L) κ (realMomentum p) l).re
    rw [hd', realAmplitudeWeight (φ := φ) (L := L) hL, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg (sq_nonneg _) hd
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold aliasDenominator schurDenominator
  rw [realAmplitudeWeight (φ := φ) (L := L) hL, hd₀']
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
    Complex.re_sum, zero_mul, sub_zero]
  have hsum := Finset.sum_nonneg hterm
  have hrem := mul_nonneg hd₀ (add_nonneg zero_le_one hsum)
  linarith only [hsq, hrem]

theorem aliasDenominator_upper {g : StepGrid} {κ : Lattice → ℝ} {p : Fin 2 → ℂ}
    {U P β : ℝ} (hU : 0 ≤ U) (hP : 0 ≤ P) (hβ : 0 < β) (hzero : 0 ∈ g.block)
    (hplus : (∑ l : g.block, ‖aliasPlus g p l‖) ≤ U)
    (hminus : (∑ l : g.block, ‖aliasMinus g p l‖) ≤ U)
    (hd : ‖aliasDispersion g κ p 0‖ ≤ P)
    (hd₀ : ∀ l ∈ g.block.erase 0, β ≤ ‖aliasDispersion g κ p l‖) :
    ‖aliasDenominator g κ p‖ ≤ U ^ 2 + P * (1 + U ^ 2 / β) := by
  have hplus' (l : Lattice) (hl : l ∈ g.block) : ‖aliasPlus g p l‖ ≤ U :=
    (Finset.single_le_sum (fun x _ => norm_nonneg (aliasPlus g p x.val))
      (Finset.mem_univ (⟨l, hl⟩ : g.block))).trans hplus
  have hminus' (l : Lattice) (hl : l ∈ g.block) : ‖aliasMinus g p l‖ ≤ U :=
    (Finset.single_le_sum (fun x _ => norm_nonneg (aliasMinus g p x.val))
      (Finset.mem_univ (⟨l, hl⟩ : g.block))).trans hminus
  have h0 : ‖aliasPlus g p 0 * aliasMinus g p 0‖ ≤ U ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hplus' 0 hzero) (hminus' 0 hzero) (norm_nonneg _) hU
  let a := g.block.erase 0
  have hsum : ‖∑ l ∈ a, (aliasPlus g p l * aliasMinus g p l) /
          aliasDispersion g κ p l‖ ≤ U ^ 2 / β := by
    calc
      _ ≤ ∑ l ∈ a, (U / β) * ‖aliasMinus g p l‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
        rw [norm_div, norm_mul, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
          (hplus' l (Finset.mem_of_mem_erase hl)) (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left hU hβ (hd₀ l hl))) (norm_nonneg _)
      _ ≤ U / β * ∑ l ∈ g.block, ‖aliasMinus g p l‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => norm_nonneg _))
          (div_nonneg hU hβ.le)
      _ ≤ U ^ 2 / β := by
        rw [← Finset.sum_coe_sort g.block (fun l => ‖aliasMinus g p l‖)]
        exact (mul_le_mul_of_nonneg_left hminus (div_nonneg hU hβ.le)).trans_eq (by ring)
  unfold aliasDenominator schurDenominator
  refine (norm_add_le _ _).trans (add_le_add h0 ?_)
  rw [norm_mul]
  exact mul_le_mul hd ((norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl hsum))
    (norm_nonneg _) hP

theorem predictionAlias_differentiable {φ : ℝ → ℝ} {L : ℕ} (hL : 0 < L)
    {κ : Lattice → ℝ} {r b : ℝ}
    (hd : ∀ l, DifferentiableOn ℂ (fun p => aliasDispersion (ordinaryGrid φ L) κ p l)
      (aliasBox r b))
    (hd₀ : ∀ l ∈ (ordinaryGrid φ L).block.erase 0, ∀ p ∈ aliasBox r b,
      aliasDispersion (ordinaryGrid φ L) κ p l ≠ 0)
    (hD : DifferentiableOn ℂ (aliasDenominator (ordinaryGrid φ L) κ) (aliasBox r b))
    (hD₀ : ∀ p ∈ aliasBox r b, aliasDenominator (ordinaryGrid φ L) κ p ≠ 0)
    (x : Lattice) : DifferentiableOn ℂ (predictionAlias (ordinaryGrid φ L) κ x) (aliasBox r b) := by
  unfold predictionAlias
  apply DifferentiableOn.fun_sum
  intro l hl
  apply DifferentiableOn.mul _ (aliasWave_differentiable φ hL l x).differentiableOn
  by_cases he : l = 0
  · subst l
    simp only [schurTrial, ite_true]
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def, aliasDenominator] using
      (aliasMinus_differentiable φ hL 0).differentiableOn.mul (hD.inv hD₀)
  · simp only [schurTrial, ite_eq_right he]
    simpa only [div_eq_mul_inv, Pi.mul_def, Pi.inv_def, aliasDenominator] using
      ((hd 0).mul (hD.inv hD₀)).mul ((aliasMinus_differentiable φ hL l).differentiableOn.mul
        ((hd l).inv (hd₀ l (Finset.mem_erase.mpr ⟨he, hl⟩))))

end SigmaModel.DriftSchur

