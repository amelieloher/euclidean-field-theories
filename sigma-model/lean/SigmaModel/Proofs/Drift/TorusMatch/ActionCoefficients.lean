module

public import SigmaModel.Proofs.Drift.TorusMatch.MatchedJets
public import SigmaModel.Proofs.Drift.TorusMatch.TowerFrame

/-!
# The three scalar action coefficients before tensor extraction,
L2236–2243
-/

public section

namespace SigmaModel.DriftTorusMatch

open Classical

variable {d : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Fintype Y]

/-- The common-chart scalar action coefficients, with powers of the chart
scale combined with the time powers. -/
noncomputable def formalActionCoeff (I : FormalInput X Y) (k : Fin 3) (v : Y → Amb d) : ℝ :=
  ∑ y, (driftEvalFormalOuter (PowerSeries.coeff (2*k.val+2) (I.energyAt y)) v +
    if k = 1 then driftEvalFormalOuter (I.second y) v
    else if k = 2 then driftEvalFormalOuter (I.fourth y) v else 0)

variable {s : ℕ} [NeZero s]

/-- The coefficient of the output energy at the same common-chart scale
with the running coupling restored. -/
noncomputable def matchedActionCoeff (I : FormalInput X (Site s s)) (a : PolyCoef)
    (α ζ : ℝ) (k : Fin 3) (v : Site s s → Amb d) : ℝ :=
  ∑ y,
    let E (j : ℕ) := driftEvalFormalOuter (PowerSeries.coeff j (I.energyAt y)) v
    let A (j h : ℕ) := matchedPolyPath a (j,h) v y
    E (2*k.val+2) +
      if k = 1 then α*E 2+A 1 1 0+A 1 2 0
      else if k = 2 then ζ*E 2+α*E 4+deriv (A 1 1) 0+deriv (A 1 2) 0+
        A 2 1 0+A 2 2 0+α*A 1 2 0+A 2 3 0 else 0

/-- Per-origin estimates add over the finite output torus. -/
theorem action_coeff_match (d : ℕ) (φ : ℝ → ℝ) (L : ℕ) [NeZero L]
    (hL : 8 ≤ L) (𝒞 : StepClass) (h : ℝ) (hh : 0 < h)
    (σ : ℕ → ℕ → ℝ) (K : ℝ) (hσ : ∀ p ∈ polyOrders, 2*h ≤ σ p.1 p.2)
    (hv : 𝒞.IsValid) (hg : (ordinaryGrid φ L).IsRegular 𝒞.A) :
    ∃ E a : ℝ, 0 < E ∧ 0 < a ∧
      ∀ (𝒯 : FormalTower) (κ : ℕ → Lattice → ℝ)
        (C : ℕ → Lattice → Lattice → ℝ) (ε : ℕ → EdgeCoef),
      𝒯.n = d+1 → 𝒯.grid = (fun _ => ordinaryGrid φ L) → 𝒯.sym = Finset.univ →
      𝒯.IsRegular 𝒞 κ C ε → (∀ i, CoefBound (𝒯.poly i) σ K) →
      ∀ i (s : ℕ) [NeZero s], 3 ≤ s →
      let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) (Periods.square s s)
      ∀ k : Fin 3, ∀ v : Site s s → Amb d, ‖v‖ ≤ 1/4 →
        |formalActionCoeff I k v - matchedActionCoeff I (𝒯.poly (i+1)) (𝒯.α i) (𝒯.ζ i) k v -
          (Fintype.card (Site s s):ℝ) *
            (if k = 1 then (𝒯.out i).d₂ else if k = 2 then (𝒯.out i).d₄ else 0)| ≤
          (Fintype.card (Site s s):ℝ)*E*Real.exp (-a*s) := by
  obtain ⟨E,a,hE,ha,hcmp⟩ := tower_frame_match d φ L hL 𝒞 h hh σ K hσ hv hg
  refine ⟨E,a,hE,ha,?_⟩
  intro 𝒯 κ C ε hn hg' hs' hreg hbox i s _ hs
  dsimp only
  intro k v hv'
  let P := Periods.square s s
  let I := 𝒯.input i (𝒯.poly i) (Periods.square (L*s) (L*s)) P
  let d₀ := if k = 1 then (𝒯.out i).d₂ else if k = 2 then (𝒯.out i).d₄ else 0
  let F (y : Site s s) := driftEvalFormalOuter (PowerSeries.coeff (2*k.val+2) (I.energyAt y)) v +
    if k = 1 then driftEvalFormalOuter (I.second y) v
    else if k = 2 then driftEvalFormalOuter (I.fourth y) v else 0
  let H (y : Site s s) :=
    let E (j : ℕ) := driftEvalFormalOuter (PowerSeries.coeff j (I.energyAt y)) v
    let A (j h : ℕ) := matchedPolyPath (𝒯.poly (i+1)) (j,h) v y
    E (2*k.val+2) +
      if k = 1 then 𝒯.α i*E 2+A 1 1 0+A 1 2 0
      else if k = 2 then 𝒯.ζ i*E 2+𝒯.α i*E 4+deriv (A 1 1) 0+deriv (A 1 2) 0+
        A 2 1 0+A 2 2 0+𝒯.α i*A 1 2 0+A 2 3 0 else 0
  have hb (y : Site s s) : |F y-H y-d₀| ≤ E*Real.exp (-a*s) := by
    have h₁ := hcmp 𝒯 κ C ε hn hg' hs' hreg hbox i s hs (P.lift y) v hv'
    have h₂ := matched_plane_jets (φ := φ) hreg hn hg' hs' hbox hh hσ i (P.lift y) v hv'
    dsimp only at h₁ h₂
    rw [P.proj_lift] at h₁ h₂
    rw [h₂.1,h₂.2] at h₁
    fin_cases k
    · simp [F,H,d₀]; positivity
    · norm_num [F,H,d₀]
      dsimp only [I,P]
      convert h₁.1 using 2 <;> ring_nf
    · norm_num [F,H,d₀]
      dsimp only [I,P]
      convert h₁.2 using 2 <;> ring_nf
  change |(∑ y, F y)-(∑ y, H y)-(Fintype.card (Site s s):ℝ)*d₀| ≤ _
  rw [← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ y, |F y-H y-d₀| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Site s s, E*Real.exp (-a*s) := Finset.sum_le_sum fun y _ => hb y
    _ = _ := by simp; ring

end SigmaModel.DriftTorusMatch

