module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Candidate
public import SigmaModel.Proofs.Moves.ObservationSelectors.Certificates

/-!
# Descent of the observation-stage spin candidates
P2:L1594–1598, L1640–1648, L1686–1706, L1710–1714, L1724.

On a supported path the fine-spin certificates imply chart preservation.
Mean transport leaves the noise chords unchanged, so the same estimates control incoming energy.
-/

public section

open SigmaModel.Compact

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {g : Grid} {n : ℕ} {M : MeanTransport n} {φ : ℝ → ℝ} {hn : 3 ≤ n}
variable {η : g.X → ℝ} {t₀ : ℝ} {w : State g n × Sph n → ℝ}
variable {centre : g.Y} {moving patch : Finset g.Y}

local notation "flowRule" => flowCandidate M φ hn η t₀ w centre moving patch

/-- The weak flow tests, together with the guards at the two endpoints. -/
structure GuardedFlow (d : Tests) (U : Config g.X n → ℝ) (y : g.X) (r : ℕ)
    (p : Bounds) : Prop where
  centre_mem : g.index y ∈ moving
  cutoff : ∀ x ∉ ball y r, η x = 0
  radius : r ≤ p.kf
  start_guard : ∀ s z, (s, z) ∈ (flowRule).support → ∀ e : Bond g.fine,
    e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord s.1 e ≤ d.τ / 16
  end_guard : ∀ s z, (s, z) ∈ (flowRule).support → ∀ e : Bond g.fine,
    e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord ((flowRule).map z s).1 e ≤ d.τ / 8
  estimates : ∀ s z, (s, z) ∈ (flowRule).support → s.1 ∈ chart d.τ →
    let Q := fun t => fineFlow hn η z (t₀ * t) s.1
    (∀ t, 0 ≤ t → t ≤ 1 →
      spinEnergy d U (Q t) - spinEnergy d U s.1 ≤ p.B * p.b ^ (-1 / 2 : ℝ) * t - p.cpath * t ^ 2 ∧
      ∀ x, ‖(Q t x : Amb n) - s.1 x‖ ≤ d.τ / 64) ∧
    spinEnergy d U (Q 1) - spinEnergy d U s.1 ≤ -p.c₀ ∧ PathRise d s.1 Q ∧
    (((∀ x, siteDist x y ≤ p.Dsw → d.Ezero s.1 x ≤ (3.8 : ℝ) * d.T) ∧
      ∀ x, weightedEnergy d.rate (Q 1) x ≤ weightedEnergy d.rate s.1 x + d.T / 4) ∨
    ∀ x, weightedEnergy d.rate (Q 1) x ≤ weightedEnergy d.rate s.1 x)

variable {d : Tests} {U : Config g.X n → ℝ} {y : g.X} {r : ℕ} {p : Bounds}

private theorem flow_fixed
    (H : GuardedFlow (M := M) (φ := φ) (hn := hn) (η := η) (t₀ := t₀) (w := w)
      (centre := centre) (moving := moving) (patch := patch) d U y r p)
    (s : State g n) (z : Sph n) (t : ℝ) (x : g.X) (hx : x ∉ ball y r) :
    (fineFlow hn η z (t₀ * t) s.1) x = s.1 x :=
  fineFlow_fixed hn z _ _ (H.cutoff x hx)

private theorem chart_flowRule {s : State g n} {z : Sph n} (hτ : 0 < d.τ)
    (H : GuardedFlow (M := M) (φ := φ) (hn := hn) (η := η) (t₀ := t₀) (w := w)
      (centre := centre) (moving := moving) (patch := patch) d U y r p)
    (hs : (s, z) ∈ (flowRule).support)
    (hc : s.1 ∈ chart d.τ ∨ ((flowRule).map z s).1 ∈ chart d.τ) :
    s.1 ∈ chart d.τ ∧ ((flowRule).map z s).1 ∈ chart d.τ := by
  refine endpoint_charts hτ (A := ball y r) ?_ ?_ hc
  · intro x hx
    have h := flow_fixed H s z 1 x hx
    rwa [mul_one] at h
  · intro e he
    have h := H.start_guard s z hs e he
    exact ⟨by linarith, H.end_guard s z hs e he⟩

private theorem flow_path_chart_and_noise {s : State g n} {z : Sph n}
    (hτ : 0 < d.τ) (hτ₁ : d.τ < 1) (hφ : IsBump φ)
    (hmean : ∀ q ∈ chart (n := n) (R := g.fine) d.τ, ∀ Y, 3 / 4 < ‖g.mean φ q Y‖)
    (H : GuardedFlow (M := M) (φ := φ) (hn := hn) (η := η) (t₀ := t₀) (w := w)
      (centre := centre) (moving := moving) (patch := patch) d U y r p)
    (hs : (s, z) ∈ (flowRule).support) (hc : s.1 ∈ chart d.τ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let rt := (flowRule).path z t s
    rt.1 ∈ chart d.τ ∧
      (∀ e : Bond g.fine, e.1 ∈ ball y r ∨ e.tip ∈ ball y r → chord rt.1 e ≤ 3 * d.τ / 32) ∧
      ∀ Y, g.noiseChord φ rt.1 rt.2 Y = g.noiseChord φ s.1 s.2 Y := by
  dsimp only
  obtain ⟨hE, hj, hRise, hp⟩ := H.estimates s z hs hc
  have hdisp := (hE t ht ht').2
  have hchart := chart_along_flow hτ hc (flow_fixed H s z t) (H.start_guard s z hs) hdisp
  refine ⟨hchart.1, hchart.2, fun Y => ?_⟩
  exact M.noiseChord_lift φ hφ (hmean _ hc) (hmean _ hchart.1)
    (fun x => (hdisp x).trans (by linarith)) Y

/-- Endpoint and path estimates of one guarded spin candidate. -/
theorem flowCandidate_certificates (hτ : 0 < d.τ) (hτ₁ : d.τ < 1) (hφ : IsBump φ)
    (hmean : ∀ q ∈ chart (n := n) (R := g.fine) d.τ, ∀ Y, 3 / 4 < ‖g.mean φ q Y‖)
    (H : GuardedFlow (M := M) (φ := φ) (hn := hn) (η := η) (t₀ := t₀) (w := w)
      (centre := centre) (moving := moving) (patch := patch) d U y r p) :
    (flowRule).Descends (g.Aincoming φ d U) {s | s.1 ∈ chart d.τ} p.c₀ ∧
      (flowRule).ChordMargin d.τ ∧
      (flowRule).PathDescent (g.Aincoming φ d U) {s | s.1 ∈ chart d.τ} p.b p.B p.cpath ∧
      (flowRule).SpinMoves d U p.kf p.Dsw p.c₀ true ∧
      g.NoiseMoves φ d (flowRule) p.cnoise true := by
  have end_eq (s : State g n) (z : Sph n) : (flowRule).path z 1 s = (flowRule).map z s := by
    rw [flowCandidate_path, flowCandidate_map, mul_one]
  have end_fine (s : State g n) (z : Sph n) :
      ((flowRule).map z s).1 = fineFlow hn η z (t₀ * 1) s.1 := by
    rw [← end_eq s z, flowCandidate_path]
    rfl
  have hj s z := fun hs hc => flow_path_chart_and_noise hτ hτ₁ hφ hmean H
    (s := s) (z := z) hs hc
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s (z : Sph n) hs hc
    obtain ⟨h₀, h₁⟩ := chart_flowRule hτ H hs hc
    have hnoise := (hj s z hs h₀ 1 zero_le_one le_rfl).2.2
    rw [end_eq s z] at hnoise
    refine ⟨h₀, h₁, ?_⟩
    rw [MeanTransport.incoming_increment_eq_spin φ d U hnoise, end_fine s z]
    exact (H.estimates s z hs h₀).2.1
  · refine chordMargin_of_fixed (fun _ => ball y r) ?_ fun s z hs e he =>
      ⟨(H.start_guard s z hs e he).trans (by linarith), H.end_guard s z hs e he⟩
    intro s z x hx
    have h := flow_fixed H s z 1 x hx
    rwa [mul_one] at h
  · intro s (z : Sph n) hs hc t ht ht'
    have h₀ := (chart_flowRule hτ H hs hc).1
    have hp := hj s z hs h₀ t ht ht'
    refine ⟨hp.1, ?_⟩
    rw [MeanTransport.incoming_increment_eq_spin φ d U hp.2.2]
    exact ((H.estimates s z hs h₀).1 t ht ht').1
  · intro s (z : Sph n) hs hc _
    obtain ⟨hE, hj', hRise, hweighted⟩ := H.estimates s z hs hc
    refine ⟨y, H.centre_mem, ⟨r, H.radius, ?_, ?_, ?_⟩, fun _ => hRise⟩
    · intro x hx
      rw [end_fine s z]
      exact (flow_fixed H s z 1 x hx).symm
    · have hpath := (hj s z hs hc 1 zero_le_one le_rfl).2.1
      rw [end_eq s z] at hpath
      exact fun e he => ⟨(H.start_guard s z hs e he).trans (by linarith), hpath e he⟩
    · rw [end_fine s z]
      exact ⟨hj', hweighted⟩
  · intro s (z : Sph n) hs hc
    obtain ⟨hchart, _, hnoise⟩ := hj s z hs hc 1 zero_le_one le_rfl
    rw [end_eq s z] at hchart hnoise
    refine ⟨fun Y => (by linarith [hmean _ hchart Y]), fun h => MoveKind.noConfusion h,
      fun Y => (hnoise Y).le, fun _ => hnoise, fun _ t ht ht' => ?_⟩
    obtain ⟨hchart, _, hnoise⟩ := hj s z hs hc t ht ht'
    exact ⟨fun Y => by linarith [hmean _ hchart Y], fun h => MoveKind.noConfusion h,
      fun Y => (hnoise Y).le, fun _ => hnoise⟩

end
end SigmaModel.CompactObservationSelectors
