module

public import SigmaModel.Statements.Mob.Response
public import SigmaModel.Proofs.Mob.ZeroMomentum.Reciprocal
public import SigmaModel.Proofs.Mob.ZeroMomentum.Scales
public import SigmaModel.Proofs.Model.Response.SpinWaveGradient
public import SigmaModel.Proofs.Model.Closable.ModelClosable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! MobZeroMomentum.Stmt (t.mob/iii, L5684–L5697). -/

public section

namespace SigmaModel

open Real MeasureTheory Filter MobZeroMomentumBounds

private theorem zero_symbol {R : ℕ} : torusSymbol (0 : Site R R) = 0 := by
  simp [torusSymbol]

private theorem zero_mobility {n R : ℕ} [NeZero R] (hn : 3 ≤ n) (hR : 3 ≤ R)
    {β r θ e : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) (hθ : 0 < θ)
    (he : 0 ≤ e) (hes : e ≤ 1 / 4)
    (hlo : 1 - e ≤ responseMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / θ)
    (hhi : responseMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / θ ≤ 1 + e)
    (hlo₂ : 1 - e ≤ responseMin (torusLaw β R R n) (spinWave 0) (β / (2 * r) ^ 2) / θ) :
    |mobilityMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / θ - 1| ≤ 4 * e := by
  obtain ⟨p, hp, hX, hd⟩ := SpinWaveGradient.proof n hn β hβ R hR (0 : Site R R)
  have hc := ((ModelClosable.proof.1 n hn β hβ).1 R R hR hR).single_valued
  have hd' : p.snd ≠ 0 := by
    intro h
    rw [h, norm_zero] at hd
    norm_num at hd
  have hu : p.fst ≠ 0 := by
    intro h
    apply hd'
    apply hc
    change WithLp.toLp 2 (p.fst, p.snd) ∈ gradGraph (torusLaw β R R n) at hp
    rwa [h] at hp
  have hz : 0 < β / r ^ 2 := by positivity
  have hrate : β / (2 * r) ^ 2 = (β / r ^ 2) / 4 := by
    rw [mul_pow]
    ring
  rw [hrate] at hlo₂
  exact mobility_of_two_responses p hp hc hu hd' hX hz hθ he hes hlo hhi hlo₂

private theorem lower_at_double {M θ θ' a e e' K : ℝ}
    (hθ : 0 < θ) (hθ' : 0 < θ') (ha : 0 ≤ a) (he' : 0 ≤ e')
    (hlo : 1 - a * e' ≤ M / θ') (hr : 1 - K * e ≤ θ' / θ)
    (hr' : θ' / θ ≤ 1) (hecomp : e' ≤ 2 * e) :
    1 - (K + 2 * a) * e ≤ M / θ := by
  have hq : 0 ≤ θ' / θ := by positivity
  have heq : M / θ = (M / θ') * (θ' / θ) := by field_simp
  rw [heq]
  calc
    _ ≤ θ' / θ - a * e' := by
      nlinarith only [hr, mul_le_mul_of_nonneg_left hecomp ha]
    _ ≤ (1 - a * e') * (θ' / θ) := by
      nlinarith only [mul_le_mul_of_nonneg_left hr' (mul_nonneg ha he')]
    _ ≤ _ := mul_le_mul_of_nonneg_right hlo hq

theorem MobZeroMomentum.proof : MobZeroMomentum.Stmt := by
  intro hLocal hLower hCutoff hUpper n hn
  obtain ⟨Ll, hl⟩ := hLower hLocal n hn
  obtain ⟨Lu, hu⟩ := hUpper hCutoff n hn
  refine ⟨max 2 (max Ll Lu), ?_⟩
  intro L hL hdy
  have hL₂ : 2 ≤ L := (le_max_left _ _).trans hL
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL₂
  obtain ⟨Hl, hl⟩ := hl L ((le_max_left _ _).trans ((le_max_right _ _).trans hL)) hdy
  obtain ⟨Hu, hu⟩ := hu L ((le_max_right _ _).trans ((le_max_right _ _).trans hL)) hdy
  refine ⟨max 2 (max Hl Hu), ?_⟩
  intro H hH
  have hH₂ : 2 ≤ H := (le_max_left _ _).trans hH
  obtain ⟨ml, hml, hl⟩ := hl H ((le_max_left _ _).trans ((le_max_right _ _).trans hH))
  obtain ⟨mu, hmu, hu⟩ := hu H ((le_max_right _ _).trans ((le_max_right _ _).trans hH))
  refine ⟨max ml mu, hml.trans (le_max_left _ _), ?_⟩
  intro m hm
  obtain ⟨Cl, Bl, hCl, hBl, hl⟩ := hl m ((le_max_left _ _).trans hm)
  obtain ⟨Cu, Bu, hCu, hBu, hu⟩ := hu m ((le_max_right _ _).trans hm)
  obtain ⟨T, hT, hdbl⟩ := doubled_stiffness hn hL₂ hH₂ (hml.trans ((le_max_left _ _).trans hm))
  let K := ((n : ℝ) - 2) * log (2 * L)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hK : 0 ≤ K := mul_nonneg (by linarith) (log_nonneg (by linarith))
  let A := 1 + 2 * Cl + Cu + K
  have hA : 0 < A := by dsimp [A]; linarith
  obtain ⟨Tε, hTε⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop (show 0 < (1 / 3 : ℝ) by norm_num)).eventually_lt_const
      (show 0 < 1 / (4 * A) by positivity))
  let B₀ := max 1 (max T (max (2 * K) (max (2 * Bl) (max Bu Tε))))
  refine ⟨4 * A, B₀, by positivity, le_max_left _ _, ?_⟩
  intro β hβ R iR hfull r hr hrN B hB hlarge _
  have hβp : 0 < β := by linarith
  dsimp only [B₀] at hlarge
  simp only [max_le_iff] at hlarge
  obtain ⟨hB1, hBT, hBK, hBBl, hBBu, hBe⟩ := hlarge
  have hBlB : Bl ≤ B := by linarith
  obtain ⟨hr₂, b, hb, hb1, hbB, hgap⟩ := hdbl hβ hr hrN hB hBT R hfull
  have hgap' : B - b ≤ K := hgap
  have hBlb : Bl ≤ b := by linarith
  have hε : 0 ≤ mobEpsilon B := rpow_nonneg (by linarith) _
  have hεb : 0 ≤ mobEpsilon b := rpow_nonneg (by linarith) _
  obtain ⟨hεcomp, hratio, hratio'⟩ := compare_scales hn hβp hB1 hb1 hbB hK hgap' hBK
  have hsmall : A * mobEpsilon B ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < 4 * A by positivity)).mp (hTε B hBe).le
    change mobEpsilon B * (4 * A) ≤ 1 at hh
    linarith only [show mobEpsilon B * (4 * A) = 4 * (A * mobEpsilon B) by ring, hh]
  have hlo := hl β hβ R hfull r hr hrN B hB hBlB (0 : Site R R)
  have hhi := hu β hβ R hfull r hr hrN B hB hBBu (0 : Site R R)
  have hlo₂ := hl β hβ R hfull (2 * r) (by linarith) hr₂ b hb hBlb (0 : Site R R)
  simp only [zero_symbol, mul_zero, add_zero, div_one] at hlo hhi hlo₂
  have hθ : 0 < mobilityScale n β B := rpow_pos_of_pos (by positivity) _
  have hθb : 0 < mobilityScale n β b := rpow_pos_of_pos (by positivity) _
  have hACl : Cl ≤ A := by dsimp [A]; linarith
  have hACu : Cu ≤ A := by dsimp [A]; linarith
  have hAK : K + 2 * Cl ≤ A := by dsimp [A]; linarith
  have hlo' : 1 - A * mobEpsilon B ≤
      responseMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) / mobilityScale n β B := by
    linarith only [hlo, mul_le_mul_of_nonneg_right hACl hε]
  have hhi' : responseMin (torusLaw β R R n) (spinWave 0) (β / r ^ 2) /
      mobilityScale n β B ≤ 1 + A * mobEpsilon B := by
    linarith only [hhi, mul_le_mul_of_nonneg_right hACu hε]
  have hlo₂' : 1 - A * mobEpsilon B ≤
      responseMin (torusLaw β R R n) (spinWave 0) (β / (2 * r) ^ 2) /
        mobilityScale n β B := by
    apply le_trans _ (lower_at_double hθ hθb hCl hεb
      (by linarith only [hlo₂]) hratio hratio' hεcomp)
    linarith only [mul_le_mul_of_nonneg_right hAK hε]
  have h := zero_mobility hn hfull.1 hβp hr hθ (mul_nonneg hA.le hε)
    hsmall hlo' hhi' hlo₂'
  simpa only [mul_assoc] using h

end SigmaModel
