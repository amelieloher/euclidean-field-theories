module

public import SigmaModel.Proofs.Drift.Schur.AliasDispersion
public import SigmaModel.Proofs.Drift.Schur.AliasGeometry
public import SigmaModel.Proofs.Drift.Schur.AnalyticBox
public import SigmaModel.Proofs.Drift.Schur.SchurSymbols
public import SigmaModel.Proofs.Bg.Kernels.Fourier.BlockFourier

/-!
# Uniform ordinary-grid dispersion estimates

On the scale of the coarse momentum, the principal dispersion is bounded and
the off-principal dispersions are bounded below by the square of the centred
alias frequency, as used in L2317–L2332.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftSchur

open FreeStep

private theorem norm_imPart_le (p : Fin 2 → ℂ) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ i, |(p i).im| ≤ b) :
    ‖(fun i => ((p i).im : ℂ) * Complex.I : Fin 2 → ℂ)‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun i => ?_
  simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using hp i

private theorem decompose_momentum (z : Fin 2 → ℂ) :
    z = realMomentum (fun i => (z i).re) + fun i => ((z i).im : ℂ) * Complex.I := by
  funext i
  apply Complex.ext <;> simp [realMomentum]

private theorem centredAlias_frequency_lower {φ : ℝ → ℝ} {L : ℕ}
    (hg : (ordinaryGrid φ L).IsLawful) (p : Fin 2 → ℂ) (hpr : ∀ i, |(p i).re| < 4)
    {l : Lattice} (hl : l ∈ (ordinaryGrid φ L).block.erase 0)
    {q : Fin 2 → ℂ} {n : Lattice}
    (he : ∀ i, (L : ℝ) * (q i).re =
      (p i).re + 2 * Real.pi * ((l i - (L : ℤ) * n i : ℤ) : ℝ)) :
    1 ≤ (L : ℝ) * ‖fun i => (q i).re‖ := by
  let g := ordinaryGrid φ L
  have hz : (0 : Lattice) ∈ g.block := (ObsGrid.ordinary_mem_block φ hg.side_pos 0).mpr
    fun i => by
      change (0 : ℤ) ≤ 0 ∧ (0 : ℤ) < L
      exact ⟨le_rfl, by exact_mod_cast hg.side_pos⟩
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hl
  have hneq : l - g.mat *ᵥ n ≠ 0 := by
    intro h
    have hl' := sub_eq_zero.mp h
    have hbd := ordinaryBlockDigits φ hg
    have heq : ((⟨l, hmem⟩ : g.block), (0 : Lattice)) = (⟨0, hz⟩, n) := by
      apply hbd.injective
      change g.mat *ᵥ 0 + l = g.mat *ᵥ n + 0
      simpa using hl'
    exact hne (congrArg (fun z : g.block × Lattice => z.1.val) heq)
  obtain ⟨i, hi⟩ : ∃ i, (l - g.mat *ᵥ n) i ≠ 0 := by
    by_contra! h
    exact hneq (funext h)
  have hi' : |(((l - g.mat *ᵥ n) i : ℤ) : ℝ)| ≥ 1 := by
    have hpos := abs_pos.mpr hi
    have h1 : (1 : ℤ) ≤ |(l - g.mat *ᵥ n) i| := by omega
    exact_mod_cast h1
  have hi'' : |((l i - (L : ℤ) * n i : ℤ) : ℝ)| ≥ 1 := by
    simpa only [g, Pi.sub_apply, ordinaryMat_apply] using hi'
  have hL : (0 : ℝ) < L := by exact_mod_cast hg.side_pos
  have hbound : 2 * Real.pi ≤ (L : ℝ) * |(q i).re| + |(p i).re| := by
    have hh : 2 * Real.pi * |((l i - (L : ℤ) * n i : ℤ) : ℝ)| ≤
        (L : ℝ) * |(q i).re| + |(p i).re| := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, show
        2 * Real.pi * ((l i - (L : ℤ) * n i : ℤ) : ℝ) =
          (L : ℝ) * (q i).re - (p i).re by linarith only [he i]]
      exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_pos hL])
    exact (le_mul_of_one_le_right Real.two_pi_pos.le hi'').trans hh
  have hnorm := mul_le_mul_of_nonneg_left
    (norm_le_pi_norm (fun j => (q j).re) i) hL.le
  rw [Real.norm_eq_abs] at hnorm
  linarith only [hbound, hnorm, hpr i, Real.pi_gt_three]

theorem ordinaryDispersionBounds (F : FormClass) :
    ∃ h₀ b P β : ℝ, 0 < h₀ ∧ 0 < b ∧ b ≤ 1 ∧ 0 < P ∧ 0 < β ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        ∃ ε : ℝ, 0 < ε ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
          ∀ {φ : ℝ → ℝ} (hg : (ordinaryGrid φ L).IsLawful) {κ : Lattice → ℝ},
            IsDriftScalar F h ε κ → ∀ p ∈ aliasBox 4 b,
            let g := ordinaryGrid φ L
            ‖aliasDispersion g κ p 0‖ ≤ P ∧
            ∀ l ∈ g.block.erase 0, let q := aliasCenter φ hg.side_pos p l
              ∃ n : Lattice, Bg.aliasMomentum g.mat p l = q + momentumPeriod n ∧
              (∀ i, |(q i).re| ≤ Real.pi) ∧
              (∀ i, |(q i).im| ≤ b / L) ∧
              1 ≤ (L : ℝ) * ‖fun i => (q i).re‖ ∧
              β * ((L : ℝ) * ‖fun i => (q i).re‖) ^ 2 ≤ ‖aliasDispersion g κ p l‖ := by
  obtain ⟨B, hB, hmom⟩ := inputMomentBound F 2
  let a := F.lower / 2
  let A := max 1 (F.upper + a)
  let β := a * (4 / Real.pi ^ 2) / 2
  let b := min 1 (β / (2 * (B + 1)))
  let P := 16 * (2 * A + 2 * B)
  have ha : 0 < a := half_pos F.lower_pos
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hb : 0 < b := lt_min zero_lt_one (by positivity)
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hb₂ : 2 * B * b ≤ β := by
    calc
      _ ≤ 2 * B * (β / (2 * (B + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = β * (B / (B + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right hβ.le
        ((div_le_iff₀ (by positivity : 0 < B + 1)).mpr (by linarith))
  refine ⟨F.rate, b, P, β, F.rate_pos, hb, hb₁, by dsimp [P]; positivity, hβ, ?_⟩
  intro h hh hhr
  obtain ⟨ε₁, he₁, hEll⟩ := inputElliptic F hh
  obtain ⟨ε₂, he₂, hMom⟩ := hmom h hh hhr
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / h)
  refine ⟨min ε₁ ε₂, lt_min he₁ he₂, max N 2, ?_⟩
  intro L hL φ hg κ hκ p hp g
  have hmove {ε ε' : ℝ} (hle : ε ≤ ε') (hk : IsDriftScalar F h ε κ) :
      IsDriftScalar F h ε' κ := by
    obtain ⟨hs, hz, ht, κ₀, h₀, hsum, hclose⟩ := hk
    exact ⟨hs, hz, ht, κ₀, h₀, hsum, hclose.trans (ENNReal.ofReal_le_ofReal hle)⟩
  obtain ⟨hm, hsum⟩ := hMom κ (hmove (min_le_right _ _) hκ)
  have hle (q : Fin 2 → ℝ) (hq : ∀ i, |q i| ≤ Real.pi) :=
    hEll κ (hmove (min_le_left _ _) hκ) q hq
  obtain ⟨hs, _, ht, _⟩ := hκ
  have hs' : Summable (fun x => |κ x|) := hs.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)))
  obtain ⟨_, _, hwave, _⟩ := stripKernel hh hs (even_of_turn fun x => (ht x).1)
  have hLr : (0 : ℝ) < L := by exact_mod_cast hg.side_pos
  have hL₂ : (2 : ℝ) ≤ L := by exact_mod_cast (le_max_right N 2).trans hL
  have hrate : (L : ℝ)⁻¹ ≤ h / 4 := by
    have h : 4 / h ≤ (L : ℝ) := hN.le.trans (by exact_mod_cast (le_max_left N 2).trans hL)
    rw [div_le_iff₀ hh] at h
    rw [inv_eq_one_div, div_le_iff₀ hLr]
    nlinarith only [h]
  have hcard : (g.block.card : ℂ) = (L : ℂ) ^ 2 := by
    rw [ordinaryBlock_card hg]
    push_cast
    rfl
  have hdisp (l : Lattice) (z : Fin 2 → ℂ) (n : Lattice)
      (he : Bg.aliasMomentum g.mat p l = z + momentumPeriod n)
      (hz : ∀ i, |(z i).im| ≤ b / L) :
      ‖aliasDispersion g κ p l‖ = (L : ℝ) ^ 2 * ‖driftStripSymbol κ z‖ := by
    have hpz : z ∈ Bg.momentumStrip h := fun i =>
      (hz i).trans_lt ((div_le_div_of_nonneg_right hb₁ hLr.le).trans_lt (by
        rw [one_div]
        linarith only [hrate, hh]))
    rw [aliasDispersion, he, waveSymbol_periodic_shift, hwave z hpz, norm_mul, hcard, norm_pow,
      Complex.norm_natCast]
  constructor
  · let z (i : Fin 2) := p i / (L : ℂ)
    let q (i : Fin 2) := (z i).re
    let v (i : Fin 2) := ((z i).im : ℂ) * Complex.I
    have hz : ∀ i, |(z i).im| ≤ b / L := by
      intro i
      rw [show (z i).im = (p i).im / L by simp [z, ← Complex.ofReal_natCast,
        Complex.div_ofReal_im], abs_div, abs_of_pos hLr]
      exact div_le_div_of_nonneg_right (hp.2 i).le hLr.le
    have hq (i : Fin 2) : |q i| ≤ 4 / L := by
      rw [show q i = (p i).re / L by simp [q, z, ← Complex.ofReal_natCast,
        Complex.div_ofReal_re], abs_div, abs_of_pos hLr]
      exact div_le_div_of_nonneg_right (hp.1 i).le hLr.le
    have hq' (i : Fin 2) : |q i| ≤ Real.pi := (hq i).trans (by
      have ht := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (4 : ℝ)) (by norm_num) hL₂
      linarith [Real.pi_gt_three])
    have hv := norm_imPart_le z (div_nonneg hb.le hLr.le) hz
    have hvr := hv.trans ((div_le_div_of_nonneg_right hb₁ hLr.le).trans (by simpa using hrate))
    have hvs : ‖v‖ ≤ 4 / (L : ℝ) :=
      hv.trans (div_le_div_of_nonneg_right (hb₁.trans (by norm_num)) hLr.le)
    have hp' : Bg.aliasMomentum g.mat p 0 = z + momentumPeriod 0 := by
      funext i
      change Bg.aliasMomentum (ordinaryGrid φ L).mat p 0 i = _
      rw [ordinaryAlias_apply φ (L := L) hg.side_pos]
      simp [z, momentumPeriod]
    have hsymbol : 0 ≤ latticeSymbol q := Finset.sum_nonneg fun i _ => by
      linarith [Real.cos_le_one (q i)]
    have hlow : 0 ≤ formSymbol κ q := (mul_nonneg ha.le hsymbol).trans (hle q hq').1
    have hupper : formSymbol κ q ≤ A * latticeSymbol q :=
      (hle q hq').2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsymbol)
    rw [hdisp 0 z 0 hp' hz, decompose_momentum z]
    refine (mul_le_mul_of_nonneg_left (tiltedDispersionUpper hB.le hA.le hs' hm hsum q
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
        simpa only [Real.norm_eq_abs] using hq i) hlow hupper hvr hvs) (sq_nonneg _)).trans_eq ?_
    unfold P
    field_simp
    ring
  · intro l hl z
    obtain ⟨n, hz, he, hcoord⟩ := aliasCenter_data φ (L := L) hg.side_pos p l
    have hq (i : Fin 2) : |(z i).im| ≤ b / L := by
      change |(aliasCenter φ (L := L) hg.side_pos p l i).im| ≤ _
      rw [(hcoord i).2, abs_div, abs_of_pos hLr]
      exact div_le_div_of_nonneg_right (hp.2 i).le hLr.le
    have hω := centredAlias_frequency_lower hg p hp.1 hl (fun i => (hcoord i).1)
    let q (i : Fin 2) := (z i).re
    let v (i : Fin 2) := ((z i).im : ℂ) * Complex.I
    have hv := norm_imPart_le z (div_nonneg hb.le hLr.le) hq
    have hvr := hv.trans ((div_le_div_of_nonneg_right hb₁ hLr.le).trans (by simpa using hrate))
    have hw : b / L ≤ b * ‖q‖ := by
      rw [div_le_iff₀ hLr]
      have hω' : 1 ≤ (L : ℝ) * ‖q‖ := hω
      nlinarith only [mul_le_mul_of_nonneg_left hω' hb.le]
    have hlower := tiltedDispersionLower hB.le ha hb₁ hb₂ hs' hm hsum q hz
      (hle q hz).1 hvr (hv.trans hw)
    refine ⟨n, he, hz, hq, hω, ?_⟩
    rw [hdisp l z n he hq]
    conv_rhs => rw [decompose_momentum z]
    rw [mul_pow]
    change β * ((L : ℝ) ^ 2 * ‖q‖ ^ 2) ≤ _
    rw [show β * ((L : ℝ) ^ 2 * ‖q‖ ^ 2) = (L : ℝ) ^ 2 * (β * ‖q‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left hlower (sq_nonneg _)

end SigmaModel.DriftSchur

