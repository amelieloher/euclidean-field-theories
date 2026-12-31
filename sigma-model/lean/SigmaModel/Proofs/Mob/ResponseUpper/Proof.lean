module

public import SigmaModel.Proofs.Mob.ResponseUpper.Estimate
public import SigmaModel.Proofs.Mob.ResponseUpper.Scales
public import SigmaModel.Proofs.Drift.SetupExists.Closed.RegularSetupExists
public import SigmaModel.Proofs.Cost.TraceLow.Scales

/-!
# MobResponseUpper

The upper response bound of Theorem D, L5671–L5682.
The local cutoff response input is the premise of the fixed statement.
-/

public section

namespace SigmaModel

open MobResponseUpperTools

private theorem level_le_top {L N : ℕ} (hL : 2 ≤ L) {r : ℝ}
    (hr : 1 ≤ r) (hrN : r ≤ (L : ℝ) ^ N) : ⌊Real.logb L r⌋₊ ≤ N := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  apply Nat.floor_le_of_le
  exact (Real.logb_le_iff_le_rpow hL' (by linarith)).mpr
    (by rwa [Real.rpow_natCast])

private theorem finish_scale {a e E C K θ θ' M : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1) (_hE : 0 ≤ E) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hθ' : 0 < θ') (hε : e ≤ (1 + K) * E)
    (hscale : |θ / θ' - 1| ≤ K * e) (hM : M / θ ≤ a + C * e) :
    M / θ' - a ≤ ((K + C + K * C) * (1 + K)) * E := by
  have hh : θ / θ' ≤ 1 + K * e := by
    linarith [(le_abs_self (θ / θ' - 1)).trans hscale]
  have h := mul_error ha ha' he he' hK hC
  have h₁ : M / θ' ≤ a + (K + C + K * C) * e := calc
    _ = (θ / θ') * (M / θ) := by field_simp
    _ ≤ (θ / θ') * (a + C * e) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ (1 + K * e) * (a + C * e) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ ≤ _ := h
  have h₂ := mul_le_mul_of_nonneg_left hε (show 0 ≤ K + C + K * C by positivity)
  nlinarith only [h₁, h₂]

/-- The full-period response upper bound, using the local cutoff upper bound. -/
theorem MobResponseUpper.proof : MobResponseUpper.Stmt := by
  intro hCut n hn
  obtain ⟨φ, hφ⟩ := CostTraceLow.exists_bump
  obtain ⟨ζ, hζ⟩ := exists_wave_cutoff
  obtain ⟨Dedge, hDedge, hedge⟩ := cutoff_edge_bound hζ
  obtain ⟨Ag, F, cg, cs, Cst, Ls, hcg, hcs, hcst, hLs, hs⟩ :=
    RegularSetupExists.proof n hn φ hφ
  obtain ⟨Lc, hLc, hcut⟩ := hCut n hn φ hφ Ag F cg cs Cst hcg hcs hcst
  refine ⟨max Ls Lc, fun L hL hdy => ?_⟩
  have hL2 : 2 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨K, A, σ, κ, C₀, O, ε, hA, hreg, P, hP, hs⟩ :=
    hs L ((le_max_left _ _).trans hL) hdy
  obtain ⟨D, _, hs⟩ := hs P le_rfl
  obtain ⟨Hs, M₀, hHs, hM₀, hs⟩ := hs D le_rfl
  obtain ⟨Hc, hHc, hc⟩ := hcut L ((le_max_right _ _).trans hL) hdy K A σ
    (by linarith) hreg κ C₀ O ε P D M₀ hP hM₀
  refine ⟨max Hs Hc, fun H hH => ?_⟩
  have hH2 : 2 ≤ H := hHs.trans ((le_max_left _ _).trans hH)
  have hs := hs H ((le_max_left _ _).trans hH)
  have hc := hc H ((le_max_right _ _).trans hH)
  refine ⟨1, le_rfl, fun m hm => ?_⟩
  obtain ⟨C, Pper, hC, hPper, hcut⟩ := hc m hm ζ hζ
  obtain ⟨Bcut, hBcut, hcut⟩ := hcut Pper le_rfl
  obtain ⟨S, Bs, hS, hBs, hscale⟩ := MobWaveScales.proof n L hn hL2 H hH2 m hm
    1 zero_lt_one (2 * Real.log L + 1) (by linarith) Pper hPper
  obtain ⟨T, hT, ht⟩ := strip_threshold hS
  let C₁ := 4 * Dedge * S + 2 * C + (4 * Dedge * S) * (2 * C)
  let C₂ := 112 * S + C₁ + (112 * S) * C₁
  let Cfinal := (S + C₂ + S * C₂) * (1 + S)
  let Bmin := max Bs ((1 + S) * max Bcut T)
  have hC₂ : 0 ≤ C₂ := by dsimp [C₂, C₁]; positivity
  have hCf : 0 ≤ Cfinal := by dsimp [Cfinal]; positivity
  have hBm : 1 ≤ Bmin := le_trans hBs.le (le_max_left _ _)
  refine ⟨Cfinal, Bmin, hCf, hBm, fun β hβ R _ hR r hr hrN B hB hlarge k => ?_⟩
  have hβ₀ : 0 < β := by linarith
  let j := ⌊Real.logb L r⌋₊
  have hjN : j ≤ gridTop n L H β := level_le_top hL2 hr hrN
  obtain ⟨b, Bseq, Y, hsetup⟩ := hs β hβ
  have hrem : ∀ q ≤ gridTop n L H β, IsRemaining n β ((L : ℝ) ^ q) (Bseq q) :=
    fun q hq => (hsetup.strength q hq).2.1
  have hBj : Bseq j = B := isRemaining_unique hn (hrem j hjN) hB
  have hBs' : Bs ≤ Bseq j := by rw [hBj]; exact (le_max_left _ _).trans hlarge
  obtain ⟨Br, hBr, hsc⟩ := hscale β r Bseq hβ hr hrN hrem hBs' R hR
  dsimp only at hsc
  obtain ⟨_, _, hjJ, hJN, hb, _, hside, hmargin, hgap, hratio, _, _, _, hθ⟩ := hsc
  let J := mobWaveBoxLevel L r Br
  let Qb := Bseq J
  have hgap' : |B - Qb| ≤ S * (1 + Real.log Qb) := by
    rw [← hBj]
    exact (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))).trans hgap
  have hBq := box_stiffness_lower hb hS.le hgap'
  have hQbig : max Bcut T ≤ Qb := by
    apply le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + S)
    exact ((le_max_right _ _).trans hlarge).trans hBq
  have hQcut : Bcut ≤ Qb := (le_max_left _ _).trans hQbig
  have hQt : T ≤ Qb := (le_max_right _ _).trans hQbig
  have hside' : 2 * L ^ J ≤ R := hside
  have hsR : L ^ J ≤ R := by omega
  have hwin : MobRectWindow L (gridTop n L H β) J R R Qb Pper :=
    ⟨hJN, hR.1, hR.1, hside', hsR, hmargin⟩
  have hspos : 0 < L ^ J := pow_pos (NeZero.pos L) _
  have hrq : r / (↑(L ^ J) : ℝ) ≤ S * mobEpsilon Qb := by
    simpa only [Nat.cast_pow] using hratio
  have hrsmall : 56 * r / (↑(L ^ J) : ℝ) ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hrq (by norm_num : (0 : ℝ) ≤ 56)
    rw [mul_div_assoc] 
    exact h.trans (ht Qb hQt)
  have hlocal := hcut β b Bseq Y hsetup R hR r Br hBr hQcut hwin
  have hu := translate_response_bound hn hβ₀ hr hb hC hDedge hS.le hspos hsR ζ hζ k
    hrq hrsmall (hedge R hspos hsR hr) (fun a => hlocal a k)
  have hE : 0 ≤ mobEpsilon B := Real.rpow_nonneg (by linarith) _
  have he : 0 ≤ mobEpsilon Qb := Real.rpow_nonneg (by linarith) _
  have he' : mobEpsilon Qb ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hb.le (by norm_num)
  have hBpos : 0 < B := by linarith
  have hθpos : 0 < mobilityScale n β Qb := Real.rpow_pos_of_pos (by positivity) _
  have hθpos' : 0 < mobilityScale n β B := Real.rpow_pos_of_pos (by positivity) _
  have hθ' : |mobilityScale n β Qb / mobilityScale n β B - 1| ≤ S * mobEpsilon Qb := by
    rw [← hBj]
    exact hθ
  have ha : 0 ≤ 1 / (1 + r ^ 2 * torusSymbol k) := by unfold torusSymbol; positivity
  have ha' : 1 / (1 + r ^ 2 * torusSymbol k) ≤ 1 := by
    apply (div_le_one (by unfold torusSymbol; positivity)).mpr
    have : 0 ≤ r ^ 2 * torusSymbol k := by unfold torusSymbol; positivity
    linarith
  exact finish_scale ha ha' he he' hE hC₂ hS.le hθpos hθpos'
    (epsilon_compare hBpos (by linarith) hS.le hBq) hθ' hu

end SigmaModel
