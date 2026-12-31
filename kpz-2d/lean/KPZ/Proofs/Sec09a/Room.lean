module

public import KPZ.Statements.Sec09a.Levels
import KPZ.Proofs.Sec09a.Room.Choose
import KPZ.Proofs.Sec09a.Room.Costs
import KPZ.Proofs.Sec09a.Room.Average
import KPZ.Proofs.Sec09a.Room.Cut
import KPZ.Proofs.Sec09a.Room.ExpectedSelection
import KPZ.Proofs.Sec09a.Room.ManyAttempts
import KPZ.Proofs.Sec09a.SampledInterval.Moments

/-!
# Lemma 9.15, room for many attempts

The finite profiles use
`threefoldMax` and the normal-score bound, the redraw uses the two neighbour
informations of the level, and the final pattern is selected from exterior
noise alone. The countable endpoint selection uses a portion of the
allowed mean loss.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZ

open Room

/-- Lemma 9.15 from the stated cap and displacement estimates. -/
public theorem roomForAttempts_of (h1 : KPZ.LevelCap.Stmt) (h2 : KPZ.LevelDisplacement.Stmt) :
    KPZ.RoomForAttempts.Stmt := by
  classical
  intro η Cw hCw ε' hε'
  obtain ⟨εc, C, hεc, hC, hLoss⟩ := room_offset_shortfall h1 h2 η Cw hCw
  obtain ⟨L, hL, hscale⟩ := room_scale_threshold
  let ρ := ε' / (4 * C)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let ε₀ := min εc (min (1 / L) (ρ ^ 2))
  refine ⟨ε₀, by dsimp only [ε₀]; positivity, ?_⟩
  intro Ω _ P _ ξ hξ ε hε d v N s a b ℓ hlev
  have hbase := hlev.1
  rcases hbase with ⟨hε₀, _, hw, _, hs, _, hb, hℓ, _, _, _, _, _, _, htN, _, _⟩
  have hεc' : ε ≤ εc := hε.trans (min_le_left _ _)
  have hεL : ε ≤ 1 / L := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hερ : ε ≤ ρ ^ 2 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ' : Real.sqrt ε ≤ ρ := by simpa only [Real.sqrt_sq hρ.le] using Real.sqrt_le_sqrt hερ
  have hℓL : L ≤ ℓ := ((le_div_iff₀ hε₀).mpr (by
    linarith only [(le_div_iff₀ hL₀).mp hεL])).trans hℓ
  have hℓ₁ : 1 ≤ ℓ := hL.trans hℓL
  obtain ⟨hℓsq, hcapacity⟩ := hscale ℓ hℓL
  let t := levelSbar s ℓ
  let i₁ := levelMeshFine s b
  let i₂ := levelMeshCoarse s b ℓ
  let r := (2 : ℝ) ^ i₁
  let R := (2 : ℝ) ^ i₂
  let S := Real.sqrt ((s : ℝ) * b)
  obtain ⟨hS, hr, hR, hrS, _, _, hscale', _⟩ := room_mesh_scales hs hb hℓ₁ hℓsq
  let n := levelAttempts ℓ
  have hn : 0 < n := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  obtain ⟨e, he, hes⟩ := room_offsets (ℓ := ℓ) (S := S) (r := r) (R := R)
    hℓ₁ (zero_lt_two.trans_le hS) hr hrS hR hscale' hcapacity
  have hst : s ≤ t := (neighbour_duration hs (zero_le_one.trans hℓ₁)).1
  have htN' : 16 * t ≤ N := by
    have hh := htN.trans (mul_le_mul_of_nonneg_right (min_le_right ε (1 / 16)) (Nat.cast_nonneg N))
    change (t : ℝ) ≤ 1 / 16 * N at hh
    exact_mod_cast (show (16 : ℝ) * t ≤ N by linarith)
  have hN : 64 ≤ N := by omega
  let μ := heightSampledLaw η d v P ξ N
  have hμ : μ.map Prod.fst = P := SampledIntervalProof.heightSampledLaw_map_fst hw.d_pos hw.v_pos.le
    hξ.toIsWhiteNoise (by exact_mod_cast (show 2 ≤ N by omega))
  let : IsProbabilityMeasure (μ.map Prod.fst) := hμ ▸ (inferInstance : IsProbabilityMeasure P)
  let : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  let τ := ε' * b / 2
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  let test (j : ℕ) := (squareTests hR.le hr.le j).1
  let Sstar (k : ℕ) := sampledExteriorValue η d v ξ N k s t
  let loss (i : Fin (2 * n)) (k : ℕ) (p : Ω × Path) :=
    max (Sstar k p - idealExterior η d v ξ N k s t i₁ i₂ test (e i) p) 0
  have hLi (i : Fin (2 * n)) := hLoss Ω P ξ hξ ε hεc' d v N s a b ℓ hlev hℓ₁ hℓsq
    hr.le hR.le (e i) (he i)
  have hChoice (k : ℕ) (hk : k ∈ levelRun N) := choose_at_cut P η hCw hw ξ hξ hk hs hst htN'
    hn (i₁ := i₁) (i₂ := i₂) hS hℓ₁ hrS e hes hτ
  choose x y hx hsq hsep hB hVi hp using hChoice
  let X (k : ℕ) : Fin n → Ω → Plane := if hk : k ∈ levelRun N then x k hk else fun _ _ => 0
  let Y (k : ℕ) : Fin n → Ω → Plane := if hk : k ∈ levelRun N then y k hk else fun _ _ => 0
  let V (k : ℕ) (ω : Ω) := ⨅ j, exteriorValue η d v ξ N k s t (X k j ω) (Y k j ω) ω
  have hSi (k : ℕ) (hk : k ∈ levelRun N) : Integrable (Sstar k) μ := sampled_exterior_integrable η hCw P ξ hξ hw hk hs hst htN'
  have hVi' (k : ℕ) (hk : k ∈ levelRun N) : Integrable (V k) P := by simpa only [V, X, Y, dite_eq_left hk] using hVi k hk
  have hpoint (k : ℕ) (hk : k ∈ levelRun N) : ∀ᵐ p ∂μ, Sstar k p ≤ V k p.1 + τ + (∑ i, loss i k p) / (n : ℝ) := by
    simpa only [Sstar, V, X, Y, loss, μ, test, dite_eq_left hk] using hp k hk
  have hmean := expected_best_half P μ hμ (levelRun_nonempty_room hN) hn Sstar V loss hSi hVi'
    (fun i k hk => (hLi i).1 k hk) (fun i => (hLi i).2) hpoint
  refine ⟨X, Y, ?_, ?_, ?_, ?_, fun k hk => ⟨hVi' k hk, hSi k hk⟩, ?_⟩
  · intro k hk j
    simpa only [X, Y, dite_eq_left hk] using hx k hk j
  · intro k hk j ω
    simpa only [X, Y, dite_eq_left hk, S] using hsq k hk j ω
  · intro k hk j j' ω hj
    simpa only [X, Y, dite_eq_left hk, S] using hsep k hk j j' ω hj
  · intro k hk
    simpa only [X, Y, dite_eq_left hk, t] using hB k hk
  · have hsmall : τ + 2 * (C * b * Real.sqrt ε) ≤ ε' * b := by
      have hh := mul_le_mul_of_nonneg_left hρ' (by positivity : 0 ≤ 2 * C * b)
      have hh' : 2 * C * b * ρ = ε' * b / 2 := by dsimp only [ρ]; field_simp; ring
      rw [hh'] at hh
      dsimp only [τ]
      linarith only [hh]
    change levelRunAverage N (fun k => ∫ p, Sstar k p ∂μ) - ε' * b ≤
      levelRunAverage N (fun k => ∫ ω, V k ω ∂P)
    linarith only [hmean, hsmall]

end KPZ
