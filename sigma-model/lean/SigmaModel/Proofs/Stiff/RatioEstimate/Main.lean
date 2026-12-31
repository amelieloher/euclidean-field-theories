module

public import SigmaModel.Statements.Stiff.Reference
import SigmaModel.Proofs.Stiff.RatioEstimate.Instance
import SigmaModel.Proofs.Stiff.RatioEstimate.Period
import SigmaModel.Proofs.Drift.Schur.Proof
import SigmaModel.Proofs.Drift.OneStep.KernelNorm
import SigmaModel.Proofs.Obs.Grid.GridInstances

/-!
# `ReferenceRatioEstimate`

P2:L2995--L3019. At the reference trial step the order-zero part of `θ K'` is the Schur form of
the incoming scalar kernel and cancels exactly. The remainder is bounded by the regular jet
estimate, the finite-map regularity of the two corrections and the period error, and is then
lifted to the plane.

The statement puts no sign on the chart radius of the data. If it is not positive, the output
energy vanishes; the Schur form is then of order `t`, which contradicts its uniform lower bound
for small `t`.

The finite-map regularity estimate is taken as the hypothesis `CompactFiniteMapRegularity.Stmt`.
-/

public section

open scoped ENNReal

namespace SigmaModel

open ReferenceRatioEstimate FreeStep DriftHighPrediction

theorem ReferenceRatioEstimate.proof_of (hreg : CompactFiniteMapRegularity.Stmt) :
    ReferenceRatioEstimate.Stmt := by
  intro φ hφ F d hd a ha
  obtain ⟨cS, hS, hcS, hhS, HS⟩ := DriftSchurBounds.proof φ hφ F
  obtain ⟨cR, hR, hcR, hhR, _, HR⟩ := hreg φ hφ F d hd
  obtain ⟨cP, hP, hcP, hhP, HP⟩ := period_two φ hφ F d hd
  obtain ⟨Ag, Lg, hGrid⟩ := GridInstances.proof φ hφ
  have hF := F.rate_pos
  obtain ⟨h₀, hh₀, b1, b2, b3, b4, b5, b6, b7⟩ : ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ hS ∧ h₀ ≤ hR ∧
      h₀ ≤ hP ∧ h₀ ≤ F.rate / 8 ∧ h₀ ≤ a / 16 ∧ h₀ ≤ cR / 8 ∧ h₀ ≤ cP / 8 := by
    refine ⟨min (min hS (min hR hP)) (min (F.rate / 8) (min (a / 16) (min (cR / 8) (cP / 8)))),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min hhS (lt_min hhR hhP)) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
    all_goals simp
  refine ⟨h₀, hh₀, lt_min (by linarith) (by linarith), fun h h₁ hh hhh₀ hh₁ hh₁h₀ => ?_⟩
  obtain ⟨εS, AS, hεS, hAS, LS, HSL⟩ := HS h hh (hhh₀.trans b1)
  obtain ⟨εR, hεR, LR, _, HRL⟩ := HR (h / 2) (h₁ / 2) (half_pos hh)
    (by linarith only [hhh₀, b2, hh]) (half_pos hh₁) (by linarith only [hh₁h₀, b2, hh₁])
  obtain ⟨H, hH, hH0, hHP⟩ : ∃ H : ℝ, H = max h h₁ ∧ 0 < H ∧ H ≤ hP :=
    ⟨max h h₁, rfl, hh.trans_le (le_max_left _ _),
      max_le (hhh₀.trans b3) (hh₁h₀.trans b3)⟩
  obtain ⟨LP, HPL⟩ := HP H hH0 hHP
  refine ⟨max (max LS LR) (max LP (max Lg 2)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    fun L hL _ B Creg hB hCreg => ?_⟩
  have hLS : LS ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLR : LR ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hLP : LP ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hLg : Lg ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hL))
  obtain ⟨CV, hCV, HV⟩ := fold_input (H := H) (B := B) hH0 hB.le
  obtain ⟨CR, hCR, HRB⟩ := HRL L hLR (CV + 1) (add_pos hCV one_pos)
  obtain ⟨CP, tP, hCP, htP, HPB⟩ := HPL L hLP B hB
  obtain ⟨Ca, hCa, hAff⟩ := DriftMapOneStepBounds.affine_le_strip hh
  obtain ⟨σ, hσ0, hσa, hσR, hσP, h4σ⟩ : ∃ σ : ℝ,
      0 < σ ∧ σ ≤ a ∧ σ ≤ cR / 2 ∧ σ ≤ cP / 2 ∧ 4 * h ≤ σ :=
    ⟨min a (min (cR / 2) (cP / 2)), lt_min ha (lt_min (half_pos hcR) (half_pos hcP)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _),
      le_min (by linarith only [hhh₀, b5, hh])
        (le_min (by linarith only [hhh₀, b6]) (by linarith only [hhh₀, b7]))⟩
  obtain ⟨εm, hεm0, hεmS, hεmR⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ εS ∧ e ≤ εR :=
    ⟨min εS εR, lt_min hεS hεR, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨K, hKdef, hK⟩ : ∃ K : ℝ, K = 4 * B * latticeExpSum (h / 2 / 2) +
      (Creg + AS * (Creg + 2 * B) * latticeExpSum (cS / 2 / 2) + 2 * CR + 2 * CP) ∧ 0 < K := by
    have h1 : 0 < latticeExpSum (h / 2 / 2) := latticeExpSum_pos (by positivity)
    have h2 : 0 < latticeExpSum (cS / 2 / 2) := latticeExpSum_pos (by positivity)
    exact ⟨_, rfl, by positivity⟩
  have hFl := F.lower_pos
  obtain ⟨t₀, ht₀, ht₀h, ht₀B, ht₀C, ht₀P, ht₀F⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
      t₀ ≤ εm / (2 * B) ∧ t₀ ≤ εm / Creg ∧ t₀ ≤ tP ∧ t₀ ≤ F.lower / (K + 1) := by
    refine ⟨min (1 / 2) (min (εm / (2 * B)) (min (εm / Creg) (min tP (F.lower / (K + 1))))),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
        (lt_min htP (by positivity))))
    all_goals simp
  obtain ⟨hDrift1, hDrift2⟩ := HSL L hLS
  let k : RatioConstants φ F d L a h h₁ B Creg :=
    { H := H, σ := σ, εm := εm, cS := cS, AS := AS, cR := cR, CR := CR, cP := cP, CP := CP
      tP := tP, CV := CV, Ca := Ca, t₀ := t₀, K := K, Ag := Ag
      ha := ha, hh := hh, hh₁ := hh₁, hB := hB, hCreg := hCreg, hHdef := hH
      hσ0 := hσ0, hσa := hσa, hσR := hσR, hσP := hσP, h4σ := h4σ
      hcS := hcS, hAS := hAS, hcR := hcR, hCR := hCR, hcP := hcP, hCP := hCP
      hCV := hCV, hCa := hCa
      ht₀h := ht₀h, ht₀B := ht₀B, ht₀C := ht₀C, ht₀P := ht₀P, ht₀F := ht₀F
      hKdef := hKdef, hK := hK
      regular := (hGrid L hLg).1
      predicted := fun κ hκ => by
        obtain ⟨C, hC, haff, hsum, _, hturn, _⟩ := hDrift1 κ (scalar_mono le_rfl hεmS hκ)
        exact ⟨C, hC, haff, hsum, fun x => (hturn x).1⟩
      predicted_sub := fun κ κ' C C' hκ hκ' hC hC' =>
        (hDrift2 κ κ' C C' (scalar_mono le_rfl hεmS hκ) (scalar_mono le_rfl hεmS hκ')
          hC hC').1
      finite_maps := fun κ κ' hκ hκ' s _ hs A₁ A₂ h₁K h₂K hU =>
        HRB κ κ' (scalar_mono (half_le_self hh.le) hεmR hκ)
          (scalar_mono (half_le_self hh.le) hεmR hκ') s hs A₁ A₂ h₁K h₂K hU 2 (Or.inl rfl)
      period := HPB
      folded := HV d
      affine := fun hB' hs he hn => hAff hB' hs he hn }
  have hbound : 0 < k.bound := by
    have h1 : 0 < latticeExpSum (σ - 2 * h) := latticeExpSum_pos (by linarith only [h4σ, hh])
    have h2 : 0 < latticeExpSum (σ / 2) := latticeExpSum_pos (half_pos hσ0)
    have h3 : 0 < latticeExpSum (3 * h / 8) := latticeExpSum_pos (by positivity)
    change 0 < (Creg + CR * (2 * latticeExpSum (3 * h / 8) + 2) + 2 * CP) *
      (latticeExpSum (σ - 2 * h) + 4 / σ ^ 2 * latticeExpSum (σ / 2)) + Ca * B
    positivity
  refine ⟨k.bound, cP, t₀, hbound, hcP, ht₀, ht₀h.trans_lt (by norm_num), ?_⟩
  intro κ₀ polys T Mp α ζ htraj hbounds i g hg hgL hrem
  obtain ⟨gL, fine, s, i1, i2⟩ := g
  change gL = L at hgL
  subst gL
  obtain ⟨hs3, _, hfine, _, _⟩ := hg
  change 3 ≤ s at hs3
  change L * s ≤ fine at hfine
  change fine - L * s = 0 at hrem
  obtain rfl : fine = L * s := by omega
  have : NeZero s := i2
  intro D hDφ hb htb t r κ href hDK hsym _ _ e₂ e₄ e₆ he₂ he₄ he₆ he₄1 he₆1 hstrip haffine
    htens hexp C Cstar hC hCstar W θ hθ1 _ K' _ hhessout _ _ hjet kplus
  exact ratio_instance hd k κ₀ polys T Mp α ζ htraj hbounds i s hs3 D hDφ hb htb κ href hDK
    hsym e₂ e₄ e₆ he₂ he₄ he₆ he₄1 he₆1 hstrip haffine htens hexp C Cstar hC hCstar W rfl θ
    hθ1 K' hhessout hjet

end SigmaModel
