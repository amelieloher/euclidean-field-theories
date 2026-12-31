module

public import KPZ.Proofs.SHF.Stationary.Proposition.EvolNumbers

/-!
# Step 3 of Proposition 4.1: joins, positive parts of tests, and pairings

`paper-shf/sections/04-stationary.tex:148-160`. The expression `Γ_ς` of (e.J) is the pairing of
the join `ν_s •_ς Z_{s+ς,t}` (`joinAt`) with a test `g ≥ 0`; a signed test is the difference of
its positive and negative parts (`posPart`), and the pairing of a measure that integrates both
parts is the difference (`pairing_eq_sub`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal CompactlySupported

namespace KPZ.SHF.StationaryProof

/-- The join `ν_s •_ς Z_{s+ς,t}` of (e.intro.bul). -/
@[expose] public noncomputable def joinAt {Ω : Type*} (ν : ℝ≥0 → Ω → Measure Plane) (Z : Flow Ω)
    (s : ℝ≥0) (ς t : ℝ) (ω : Ω) : Measure Plane :=
  heatJoin (ν s ω) ς (Z (s + ς) t ω)

variable {Ω : Type*} {ν : ℝ≥0 → Ω → Measure Plane} {Z : Flow Ω} {s : ℝ≥0} {ς t : ℝ}
  {g : C_c(Plane, ℝ)} {ω : Ω}

/-- `Γ` with one piece is the integral against the join. -/
public theorem piecesENN_one :
    piecesENN ν Z s [(ς, (s : ℝ) + ς, t)] g ω =
      ∫⁻ x, ENNReal.ofReal (g x) ∂(joinAt ν Z s ς t ω) := rfl

/-- The positive part of a test. -/
@[expose] public noncomputable def posPart (f : C_c(Plane, ℝ)) : C_c(Plane, ℝ) :=
  f.nnrealPart.toReal

public theorem posPart_apply (f : C_c(Plane, ℝ)) (x : Plane) : posPart f x = max (f x) 0 := by
  simp [posPart, Real.coe_toNNReal']

public theorem posPart_nonneg (f : C_c(Plane, ℝ)) (x : Plane) : 0 ≤ posPart f x := by
  rw [posPart_apply]
  exact le_max_right _ _

public theorem ofReal_posPart (f : C_c(Plane, ℝ)) (x : Plane) :
    ENNReal.ofReal (posPart f x) = ENNReal.ofReal (f x) := by
  rw [posPart_apply]
  rcases le_total (f x) 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

public theorem ofReal_posPart_neg (f : C_c(Plane, ℝ)) (x : Plane) :
    ENNReal.ofReal (posPart (-f) x) = ENNReal.ofReal (-f x) := by
  rw [ofReal_posPart]
  rfl

/-- For a test `g ≥ 0`, `Γ = (ν_s •_ς Z_{s+ς,t})(g)`. -/
public theorem gam_eq_pairing (hg : ∀ x, 0 ≤ g x) :
    gam ν Z s ς t g ω = measurePairing (joinAt ν Z s ς t ω) g := by
  rw [gam, piecesValue, piecesENN_one, measurePairing,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg) g.continuous.aestronglyMeasurable]

/-- The pairing of a measure that integrates both parts of `g` is the difference. -/
public theorem pairing_eq_sub {μ : Measure Plane} (g : C_c(Plane, ℝ))
    (h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ⊤) (h2 : ∫⁻ x, ENNReal.ofReal (-g x) ∂μ < ⊤) :
    measurePairing μ g =
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ).toReal - (∫⁻ x, ENNReal.ofReal (-g x) ∂μ).toReal := by
  have hle : ∀ x, ‖g x‖ₑ ≤ ENNReal.ofReal (g x) + ENNReal.ofReal (-g x) := fun x => by
    rw [Real.enorm_eq_ofReal_abs]
    rcases le_total 0 (g x) with h | h
    · rw [abs_of_nonneg h]; exact le_self_add
    · rw [abs_of_nonpos h]; exact le_add_self
  have hfin : HasFiniteIntegral g μ := by
    refine lt_of_le_of_lt (lintegral_mono hle) ?_
    rw [lintegral_add_left (map_continuous g).measurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨h1, h2⟩
  exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    ⟨g.continuous.aestronglyMeasurable, hfin⟩

/-- `Γ(g⁺) - Γ(g⁻)` is the pairing with `g` when both are finite. -/
public theorem pairing_eq_gam_sub
    (h1 : piecesENN ν Z s [(ς, (s : ℝ) + ς, t)] (posPart g) ω < ⊤)
    (h2 : piecesENN ν Z s [(ς, (s : ℝ) + ς, t)] (posPart (-g)) ω < ⊤) :
    measurePairing (joinAt ν Z s ς t ω) g =
      gam ν Z s ς t (posPart g) ω - gam ν Z s ς t (posPart (-g)) ω := by
  have e1 : ∀ x, ENNReal.ofReal (posPart g x) = ENNReal.ofReal (g x) := ofReal_posPart g
  have e2 : ∀ x, ENNReal.ofReal (posPart (-g) x) = ENNReal.ofReal (-g x) := ofReal_posPart_neg g
  rw [piecesENN_one] at h1 h2
  simp only [e1, e2] at h1 h2
  rw [pairing_eq_sub g h1 h2, gam, gam, piecesValue, piecesValue, piecesENN_one, piecesENN_one]
  simp only [e1, e2]

end KPZ.SHF.StationaryProof
