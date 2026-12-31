module

public import SigmaModel.Proofs.Loc.Near.ShortBonds
public import SigmaModel.Proofs.Loc.Near.Scales

/-! Summing the singleton long-bond estimate for `LocDerivativeNear` (L2876 and L3000). -/

public section

open MeasureTheory Filter

namespace SigmaModel.LocNear

theorem local_tails {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)
      (μ : Measure (Config G n)) (S : Finset G), (S.card : ℝ) ≤ b ^ K →
      (∀ e : EdgeOf G, μ {q | (Real.sqrt b)⁻¹ * Real.log b ^ 8 < ‖T.diff q e‖} ≤
        ENNReal.ofReal (Real.exp (-a * Real.log b ^ 16))) →
      ∃ good : Set (Config G n), MeasurableSet good ∧
        μ goodᶜ ≤ ENNReal.ofReal (Real.exp (-(a / 2) * Real.log b ^ 12)) ∧
        ∀ q ∈ good, ∀ e : EdgeOf G,
          (∃ x ∈ S, (min (T.graphDist x e.1) (T.graphDist x (T.tip e)) : ℝ) ≤
            Real.log b ^ 20) → ‖T.diff q e‖ ≤ (Real.sqrt b)⁻¹ * Real.log b ^ 8 := by
  have h₁ := log_bounded_by_strength 20 (show 0 < (1 / 2 : ℝ) by norm_num)
  have h₂ := absorb_polynomial ha (show 0 < (36 : ℝ) by norm_num) (K + 2)
    (show 2 ≤ 16 by decide)
  have h₃ := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop (2 : ℝ)] with b h₁ h₂ h₃ hb
  intro G _ _ n T μ S hS htail
  let R := ⌈Real.log b ^ 20⌉₊
  let I := nearbyEdges T S R
  have hR : (R : ℝ) ≤ b :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log b ^ 20)).le.trans (by linarith)
  have hI : (I.card : ℝ) ≤ 36 * b ^ (K + 2 : ℝ) := by
    have hcard := nearbyEdges_card T S R
    calc
      _ ≤ (S.card : ℝ) * (4 * (2 * (R : ℝ) + 1) ^ 2) := by exact_mod_cast hcard
      _ ≤ b ^ K * (4 * (3 * b) ^ 2) := by
        gcongr
        linarith
      _ = _ := by
        rw [Real.rpow_add (by linarith), show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        ring
  let m := Real.exp (-a * Real.log b ^ 16)
  obtain ⟨good, hg, hμ, hgood⟩ :=
    short_event T μ I ((Real.sqrt b)⁻¹ * Real.log b ^ 8) m (fun e _ => htail e)
  refine ⟨good, hg, hμ.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · have hm : 0 ≤ m := (Real.exp_pos _).le
    rw [max_eq_left hm]
    refine (mul_le_mul_of_nonneg_right hI hm).trans (h₂.trans ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (pow_le_pow_right₀ h₃ (show 12 ≤ 16 by decide)) (by linarith))
  · intro q hq e he
    apply hgood q hq e
    obtain ⟨x, hx, hd⟩ := he
    apply (mem_nearbyEdges T).mpr
    refine ⟨x, hx, ?_⟩
    exact_mod_cast hd.trans (Nat.le_ceil _)

end SigmaModel.LocNear
