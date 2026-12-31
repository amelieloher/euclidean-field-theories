module

public import SigmaModel.Proofs.Drift.Schur.SchurDifference
public import SigmaModel.Proofs.Drift.Schur.AnalyticBox
public import SigmaModel.Proofs.Drift.Schur.Input

/-!
# Strip norm comparison for two coarse kernels

The order of vanishing supplied by the input strip norm feeds into the
pole-cleared difference bound L2310–L2332.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel.DriftSchur

open FreeStep

theorem coarseStripComparison {φ : ℝ → ℝ} {L : ℕ} (hg : (ordinaryGrid φ L).IsLawful)
    {κ κ' S S' : Lattice → ℝ} {h c b U P β m N : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hcb : c ≤ b) (hb : b ≤ 1)
    (hside : (L : ℝ)⁻¹ ≤ h / 4)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hβ : 0 < β) (hm : 0 < m) (hN : 0 ≤ N)
    (hκ : Summable (fun x => |κ x| * Real.exp (h * latticeSize x)))
    (hκ' : Summable (fun x => |κ' x| * Real.exp (h * latticeSize x)))
    (hT : ∀ x, κ (quarterTurn x) = κ x) (hT' : ∀ x, κ' (quarterTurn x) = κ' x)
    (hz : (∑' x, κ x) = 0) (hz' : (∑' x, κ' x) = 0)
    (h₂ : Summable (fun x => |κ x| * latticeSize x ^ 2))
    (h₂' : Summable (fun x => |κ' x| * latticeSize x ^ 2))
    (hS : Summable (fun x => |S x| * Real.exp (c * latticeSize x)))
    (hS' : Summable (fun x => |S' x| * Real.exp (c * latticeSize x)))
    (he : ∀ x, S (-x) = S x) (he' : ∀ x, S' (-x) = S' x)
    (hne : ∀ {f : Lattice → ℝ} {B : ℝ}, 0 ≤ B →
      Summable (fun x => |f x| * Real.exp (h * latticeSize x)) →
      (∀ x, f (quarterTurn x) = f x) → (∑' x, f x) = 0 →
      driftStripNorm f h ≤ ENNReal.ofReal B →
      ∀ p ∈ Bg.momentumStrip h,
        ‖driftStripSymbol f p‖ ≤ N * B * ‖p‖ ^ 2 ∧
          (driftAffine f = 0 → ‖driftStripSymbol f p‖ ≤ N * B * ‖p‖ ^ 4))
    (hA : ∀ p ∈ aliasBox (7 / 2) b,
      let g := ordinaryGrid φ L
      let w l := aliasPlus g p l * aliasMinus g p l
      ‖w 0‖ ≤ U ^ 2 ∧ (∑ l ∈ g.block.erase 0, ‖w l‖) ≤ U ^ 2)
    (hbox : ∀ p ∈ aliasBox (7 / 2) b,
      let g := ordinaryGrid φ L
      ‖aliasDispersion g κ p 0‖ ≤ P ∧ ‖aliasDispersion g κ' p 0‖ ≤ P ∧
      m ≤ ‖aliasDenominator g κ p‖ ∧ m ≤ ‖aliasDenominator g κ' p‖ ∧
      ∀ l ∈ g.block.erase 0, let q := aliasCenter φ hg.side_pos p l
        let s := (L : ℝ) * ‖fun i => (q i).re‖
        1 ≤ s ∧ (∀ i, |(q i).im| ≤ b / L) ∧
        β * s ^ 2 ≤ ‖aliasDispersion g κ p l‖ ∧ β * s ^ 2 ≤ ‖aliasDispersion g κ' p l‖)
    (hId : Set.EqOn (waveSymbol S) (coarseAlias (ordinaryGrid φ L) κ) (aliasBox (7 / 2) b))
    (hId' : Set.EqOn (waveSymbol S') (coarseAlias (ordinaryGrid φ L) κ') (aliasBox (7 / 2) b)) :
    let D := ((625 * U ^ 2 + P ^ 2 * (16 / β ^ 2) * U ^ 2) / m ^ 2) * N
    driftStripNorm (S - S') c ≤ ENNReal.ofReal D * driftStripNorm (κ - κ') h ∧
      (driftAffine κ = driftAffine κ' →
        driftStripNorm (S - S') c ≤ ENNReal.ofReal (D / (L : ℝ) ^ 2) *
          driftStripNorm (κ - κ') h) := by
  intro D
  have hL : 0 < (L : ℝ) := by exact_mod_cast hg.side_pos
  have ht : ∀ x, (κ - κ') (quarterTurn x) = (κ - κ') x := by
    intro x
    simp only [Pi.sub_apply, hT, hT']
  have hEven := even_of_turn ht
  have hκs := weighted_sub hκ hκ'
  let B := (driftStripNorm (κ - κ') h).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hB' : ENNReal.ofReal B = driftStripNorm (κ - κ') h :=
    ENNReal.ofReal_toReal (stripNorm_finite hh hκs hEven)
  have habs {f : Lattice → ℝ}
      (hf : Summable (fun x => |f x| * Real.exp (h * latticeSize x))) : Summable (fun x => |f x|) :=
    hf.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  have hzero : (∑' x, (κ - κ') x) = 0 := by
    have hs : Summable κ := Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs hκ)
    have hs' : Summable κ' := Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs hκ')
    simp only [Pi.sub_apply, hs.tsum_sub hs', hz, hz', sub_zero]
  obtain ⟨_, _, I, _⟩ := stripKernel hh hκ (even_of_turn hT)
  obtain ⟨_, _, I', _⟩ := stripKernel hh hκ' (even_of_turn hT')
  obtain ⟨_, _, O, _⟩ := stripKernel hc hS he
  obtain ⟨_, _, O', _⟩ := stripKernel hc hS' he'
  have hN' := hne hB hκs ht hzero hB'.ge
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have bound (j : ℕ) (hj : j ≤ 2)
      (hV : ∀ q ∈ Bg.momentumStrip h,
        ‖driftStripSymbol (κ - κ') q‖ ≤ (N * B) * ‖q‖ ^ (j + 2)) :
      driftStripNorm (S - S') c ≤ ENNReal.ofReal (D / (L : ℝ) ^ j) *
        driftStripNorm (κ - κ') h := by
    rw [← hB', ← ENNReal.ofReal_mul (by positivity : 0 ≤ D / (L : ℝ) ^ j)]
    unfold driftStripNorm
    refine iSup₂_le fun p hp => ENNReal.ofReal_le_ofReal ?_
    rw [stripSymbol_sub hc hS hS' he he' hp, ← O p hp, ← O' p hp]
    obtain ⟨q, n, hq, hpq⟩ := momentum_center p
    have him : ∀ i, |(q i).im| < b := by
      rw [hpq] at hp
      intro i
      have hi := hp i
      simp only [Pi.add_apply, Complex.add_im, momentumPeriod, Complex.mul_im,
        Complex.ofReal_im, Complex.intCast_im, zero_mul, mul_zero, add_zero] at hi
      exact hi.trans_le hcb
    have hqb : q ∈ aliasBox (7 / 2) b := ⟨fun i =>
      (hq i).trans_lt (by linarith [Real.pi_lt_d2]), him⟩
    have hnorm (z : Fin 2 → ℂ) (hz : z ∈ Bg.momentumStrip h) :
        ‖waveSymbol κ z - waveSymbol κ' z‖ ≤ N * B * ‖z‖ ^ (j + 2) := by
      rw [I z hz, I' z hz, ← stripSymbol_sub hh hκ hκ' (even_of_turn hT) (even_of_turn hT') hz]
      exact hV z hz
    have hzs {z : Fin 2 → ℂ} (hi : ∀ i, |(z i).im| ≤ b / L) :
        z ∈ Bg.momentumStrip h := fun i => (hi i).trans_lt (by
          have h := div_le_div_of_nonneg_right hb hL.le
          rw [one_div] at h
          linarith only [h, hside, hh])
    have hprincipal : Bg.aliasMomentum (ordinaryGrid φ L).mat q 0 ∈ Bg.momentumStrip h := by
      apply hzs
      intro i
      rw [ordinaryAlias_apply φ (L := L) hg.side_pos, show momentumPeriod (0 : Lattice) i = 0 by
        simp [momentumPeriod], add_zero, ← Complex.ofReal_natCast, Complex.div_ofReal_im,
        abs_div, abs_of_pos hL]
      exact div_le_div_of_nonneg_right (him i).le hL.le
    obtain ⟨hW, hWs⟩ := hA q hqb
    obtain ⟨hd, hd', hD₀, hD₀', hlow⟩ := hbox q hqb
    rw [hpq, waveSymbol_periodic_shift, waveSymbol_periodic_shift, hId hqb, hId' hqb]
    have hdif := schurDifference_box hg hm hP hU hβ (mul_nonneg hN hB) (fun i =>
      (hq i).trans (by linarith [Real.pi_lt_d2])) (fun i => (him i).le.trans hb) hj
      hW hWs hd hd' hD₀ hD₀' (fun l hl => by
        obtain ⟨hfreq, hiv, hd, hd'⟩ := hlow l hl
        have hiv' (i : Fin 2) : |(aliasCenter φ hg.side_pos q l i).im| ≤ (L : ℝ)⁻¹ := by
          rw [inv_eq_one_div]
          exact (hiv i).trans (div_le_div_of_nonneg_right hb hL.le)
        exact ⟨hfreq, hiv', hd, hd'⟩)
      (hnorm _ hprincipal) (fun l hl => hnorm _ (hzs (hlow l hl).2.1))
    refine hdif.trans_eq ?_
    dsimp [D]
    ring
  constructor
  · simpa only [pow_zero, div_one] using bound 0 (by norm_num) (fun p hp => (hN' p hp).1)
  · intro hEq
    refine bound 2 le_rfl fun p hp => (hN' p hp).2 ?_
    rw [affine_sub h₂ h₂', hEq, sub_self]

end SigmaModel.DriftSchur
