module

public import SigmaModel.Proofs.Loc.Near.Bare
public import SigmaModel.Proofs.Loc.Near.LocalTail

/-! The near estimate at level zero for `LocDerivativeNear` (L2859–L2862, L2876). -/

public section

open MeasureTheory Filter

namespace SigmaModel.LocNear

theorem bare_estimate (hTail : LocBondTail.Stmt)
    (n L : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (K : StepRules) (φ : ℝ → ℝ) (A : ℕ → ℝ) (C_L : ℝ) (σ : ℕ → ℕ → ℝ)
    (hK : LocRegularRules K φ L A C_L σ)
    (P Dlog : ℝ) (hP : 1000 ≤ P) :
    ∃ c : ℝ, 0 < c ∧ ∀ Ksites : ℝ, ∃ b₀ : ℝ, 1 < b₀ ∧
    ∀ (s : StepScales n) (β : ℝ) (b : ℕ → ℝ) (_Y : ℕ → BulkPart ℝ n) (B : ℝ)
      (t w : ℕ) [NeZero t] [NeZero w],
      b 0 = β → LocScaleRange n L P Dlog s 0 (b 0) → b₀ ≤ b 0 → s.InRange 0 B →
      4 ∣ t → 4 ∣ w →
      let X := rectChain (towerSide L t 0) (towerSide L w 0)
      let T := X.per 0
      let μ := X.locMarginal (n := n) K.grid b β 0
      let U := X.locAction (n := n) K.grid b β 0
      let sig := 1 + Real.log B
      ∀ S : Finset (X.Grp 0), (S.card : ℝ) ≤ b 0 ^ Ksites →
        ∃ good : Set (Config (X.Grp 0) n), MeasurableSet good ∧
          μ goodᶜ ≤ ENNReal.ofReal (Real.exp (-c * sig ^ 12)) ∧
          ∀ q ∈ good,
            (∀ e : EdgeOf (X.Grp 0), (∃ x ∈ S,
              (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤
                Real.log (b 0) ^ 20) →
              ‖T.diff q e‖ ≤ (Real.sqrt (b 0))⁻¹ * Real.log (b 0) ^ 8) ∧
            ∀ word : LocWord (X.Grp 0) n, 1 ≤ word.length →
              locWordDeriv word (fun q' => U q' - periodEnergy T.proj β q') q = 0 := by
  obtain ⟨a, ha, htail⟩ :=
    hTail n L hn hL φ A K C_L σ hK.1 hK.2.1 hK.2.2.2.1 hK.2.2.2.2.1 hK.2.2.2.2.2 P Dlog hP
  obtain ⟨_, bm, _, hbm, htail⟩ := htail 1 zero_lt_one
  let c := a / 2 / (2 : ℝ) ^ (12 : ℕ)
  refine ⟨c, by positivity, fun Ksites => ?_⟩
  obtain ⟨bt, hbt⟩ := eventually_atTop.mp (local_tails ha Ksites)
  let b₀ := max bm (max bt (max (4 : ℝ) (Real.exp (1 + Real.log 4))))
  refine ⟨b₀, hbm.trans_le (le_max_left _ _), ?_⟩
  intro s β b Y B t w _ _ hβ hscale hb hB ht hw X T μ U sig S hS
  have hb₁ : bm ≤ b 0 := (le_max_left _ _).trans hb
  have hb₂ : bt ≤ b 0 := (le_max_left _ _).trans ((le_max_right _ _).trans hb)
  have hb₃ : 4 ≤ b 0 := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hb))
  have hb₄ : Real.exp (1 + Real.log 4) ≤ b 0 := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have htail := htail s β b Y 0 t w hβ (by omega) hscale hb₁ ht hw (Or.inl rfl)
  obtain ⟨good, hg, hμ, hgood⟩ := hbt (b 0) hb₂ T μ S hS (fun e => by
    simpa using (htail {e}).1)
  have hB₁ : 1 ≤ B := by linarith [hscale.2.2.2.2.2.2, hB.1]
  have hsig : sig ≤ 2 * Real.log (b 0) :=
    sigma_le_two_log hscale.2.2.2.2.2 hB hb₄ (zero_lt_one.trans_le hB₁)
  have hsig₀ : 0 ≤ sig := by
    change 0 ≤ 1 + Real.log B
    linarith [Real.log_nonneg hB₁]
  refine ⟨good, hg, hμ.trans (ENNReal.ofReal_le_ofReal (sigma_decay (by positivity) hsig₀ hsig)),
    fun q hq => ⟨hgood q hq, fun word hword => bare_word_eq_zero hn X K.grid b β word hword q⟩⟩

end SigmaModel.LocNear
