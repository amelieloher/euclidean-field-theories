module

public import Phi44.Statements.S9.TwoMassesAtStop
public import Phi44.Statements.S8b.MovingStop
public import Phi44.Statements.S8b.TunedMass
public import Phi44.Statements.S8b.Exports
public import Phi44.Defs.S9.TunedFlow
import Mathlib.Topology.Order.LeftRightNhds

/-! Common setup and finite-volume estimates for Theorem 9.4, paper lines 2875–2877
and 2894–2896. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Phi44.Proofs

private theorem depthRatio_exists (b : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ Q : ℕ, IsDepthRatio b θ Q := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((b : ℝ) ^ 2 / θ)
  let Q := 2 * (k + 1)
  have hQ : k + 1 ≤ Q := by dsimp [Q]; omega
  have hQcast : (k : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  refine ⟨Q, hθ, by dsimp [Q]; omega, ⟨k + 1, by dsimp [Q]; omega⟩, ?_⟩
  nlinarith only [hk, hQcast, sq_nonneg ((Q : ℝ) - 1), Nat.cast_nonneg (α := ℝ) k]

private theorem theta_mem_stop {b : ℕ} (hb : 3 ≤ b) {θ : ℝ} (hθ : 0 < θ) :
    θ ∈ Icc (θ / (b : ℝ) ^ 2) θ := by
  have hb' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb2 : 1 ≤ (b : ℝ) ^ 2 := by nlinarith
  exact ⟨div_le_self hθ.le hb2, le_rfl⟩

/-- Choose one common setup before the coupling. At this setup, the two stop masses
are close to the tuned mass and retain the pressure and wave bounds. -/
public theorem critical_setup (h1 : TwoMassesAtStop.Stmt) (h2 : MovingStop.Stmt)
    (h3 : BelowTunedMass.Stmt) (h4 : TunedMass.Stmt) (h5 : FlowExports.Stmt) :
    ∃ (D : TunedSetup) (A B C E c F : ℝ),
      3 ≤ D.b ∧ IsDepthRatio D.b D.θ D.Q ∧ 1 ≤ A ∧ 0 < B ∧ 0 < C ∧ 0 < E ∧ 0 < c ∧ 0 < F ∧
      ∀ᶠ g in 𝓝[>] (0 : ℝ), ∃ mass : ℕ → ℝ,
        (∀ M ≥ 1, IsTunedMass D.b D.Q M D.θ g D.Cbar D.K' (mass M) ∧
          |mass M - -(3 * g * latticeGreen 0)| ≤ C * (g ^ 2 + (D.ell M ^ 2)⁻¹) ∧
          ∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (D.side M) (mass M) g ≤ B * D.ell M ^ 2 ∧
          ∀ p : TorusSite (D.side M),
            MemLp (wave p) 2 (torusGibbs (D.side M) (mass M) g) ∧
            0 < sqNorm (torusGibbs (D.side M) (mass M) g) (wave p) ∧
            ((sqNorm (torusGibbs (D.side M) (mass M) g) (wave p)).toReal)⁻¹ ≤
              F * (omegaSymbol (torusMomentum p) + D.θ / (D.ell M) ^ 2)) ∧
        ∀ n ≥ 1, ∃ M₀ : ℕ, ∀ M ≥ n, ∃ plus minus : ℝ,
          |plus - mass M| ≤ C * (D.ell n ^ 2)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
          0 < mass M - minus ∧
          mass M - minus ≤ E * A * (D.ell n ^ 2)⁻¹ * (g⁻¹ + n)⁻¹ * (1 + g * n) ^ (1 / 3 : ℝ) ∧
          (∑ x, ∫ φ, φ 0 * φ x ∂torusGibbs (D.side M) plus g ≤ B * D.ell n ^ 2) ∧
          (∀ h ≥ 0, torusPressure (D.side M) plus g h - torusPressure (D.side M) plus g 0 ≤
            B * D.ell n ^ 2 * h ^ 2) ∧
          (M₀ ≤ M → ∀ h ≥ 0,
            c * (D.ell n)⁻¹ * (g⁻¹ + n) ^ (-(1 / 2 : ℝ)) * h - Real.log 2 / (D.side M : ℝ) ^ 4 ≤
              torusPressure (D.side M) minus g h - torusPressure (D.side M) minus g 0) := by
  classical
  unfold TwoMassesAtStop.Stmt at h1
  unfold MovingStop.Stmt at h2
  unfold BelowTunedMass.Stmt at h3
  unfold TunedMass.Stmt at h4
  obtain ⟨_, _, h5⟩ := h5
  obtain ⟨ϱ, h3, h4⟩ := (h3.and h4).exists
  obtain ⟨κ, h3, h4⟩ := (h3.and h4).exists
  obtain ⟨δ, h3, h4⟩ := (h3.and h4).exists
  obtain ⟨Λ, h3, h4⟩ := (h3.and h4).exists
  obtain ⟨ϱ', h3, h4, h5⟩ := (h3.and (h4.and h5)).exists
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (3 : ℕ)).and (h1.and (h2.and (h3.and (h4.and h5)))))
  let b := 2 * b₀ + 1
  have hodd : Odd b := ⟨b₀, rfl⟩
  obtain ⟨hb, h1, h2, h3, h4, h5⟩ := hb₀ b (by dsimp [b]; omega)
  let : NeZero b := ⟨by omega⟩
  have htpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, hθ, h1, h2, h3, h4, h5⟩ := (htpos.and
    ((h1 hodd).and ((h2 hodd).and ((h3 hodd).and ((h4 hodd).and (h5 hodd)))))).exists
  obtain ⟨Λ', h3, h4⟩ := (h3.and h4).exists
  obtain ⟨ς, h3, h4⟩ := (h3.and h4).exists
  obtain ⟨Q, hQ⟩ := depthRatio_exists b hθ
  let : NeZero Q := ⟨hQ.2.1.ne'⟩
  obtain ⟨K, h3, h4⟩ := ((h3 Q hQ).and (h4 Q hQ)).exists
  obtain ⟨A, hA, h1⟩ := h1 Q hQ
  obtain ⟨_, _, E, hE, h3⟩ := h3
  obtain ⟨_, _, _, _, h4⟩ := h4
  obtain ⟨Cbar, h1, h2, h3, h4, h5⟩ :=
    (h1.and ((h2 Q hQ).and ((h3 A hA).and (h4.and (h5 Q hQ))))).exists
  obtain ⟨K', h1, h2, h3, h4, h5⟩ := (h1.and (h2.and (h3.and (h4.and h5)))).exists
  obtain ⟨c, hc, B, hB, h1⟩ := h1
  obtain ⟨C, hC, h2⟩ := h2
  obtain ⟨F, hF, h5⟩ := h5
  let D : TunedSetup := ⟨κ, b, θ, Q, Cbar, K', by omega, hQ.2.1⟩
  refine ⟨D, A, B, C, E, c, F, hb, hQ, hA, hB, hC, hE, hc, hF, ?_⟩
  filter_upwards [h1, h2, h3, h4, h5] with g hg1 hg2 hg3 hg4 hg5
  have hlast (M : ℕ) (hM : 1 ≤ M) : ∃! mass, IsTunedMass b Q M θ g Cbar K' mass :=
    (hg4 M (Stop.last b θ M hM hb hodd hθ)).1
  let mass : ℕ → ℝ := fun M => if hM : 1 ≤ M then (hlast M hM).exists.choose else 0
  have hmass (M : ℕ) (hM : 1 ≤ M) : IsTunedMass b Q M θ g Cbar K' (mass M) := by
    simpa only [mass, dite_eq_left hM] using (hlast M hM).exists.choose_spec
  let hstop (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) (u : ℝ) (hu : u ∈ Icc (θ / (b : ℝ) ^ 2) θ) :
      Stop b θ M := ⟨n, u, hb, hodd, hθ, hn, hnM, hu.1, hu.2⟩
  have hex (M n : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M) :
      ∃ Lam : ℝ → ℝ, ∀ u ∈ Icc (θ / (b : ℝ) ^ 2) θ,
        IsStopMass b Q M θ g n u Cbar K' (Lam u) := by
    let Lam (u : ℝ) := if hu : u ∈ Icc (θ / (b : ℝ) ^ 2) θ then
      (hg4 M (hstop M n hn hnM u hu)).1.exists.choose else 0
    refine ⟨Lam, fun u hu => ?_⟩
    simpa only [Lam, dite_eq_left hu, hstop] using (hg4 M (hstop M n hn hnM u hu)).1.exists.choose_spec
  have hθI := theta_mem_stop hb hθ
  refine ⟨mass, ?_, ?_⟩
  · intro M hM
    obtain ⟨Lam, hLam⟩ := hex M M hM le_rfl
    have hu := hmass M hM
    have heq : Lam θ = mass M := (hlast M hM).unique (hLam θ hθI) hu
    have hbound := ((hg2 M M hM le_rfl Lam hLam (mass M) hu).2.1 θ hθI).2.2
    rw [heq] at hbound
    obtain ⟨_, hpress⟩ := hg1 M hM
    have hsum := ((hpress M le_rfl θ hθI 0 le_rfl).1 (mass M) hu).2.2.2.2.2
    let s := Stop.last b θ M hM hb hodd hθ
    obtain ⟨α, β, hα, hβ, hcoords, _⟩ := (hg4 M s).2 (mass M) hu
    obtain ⟨ν, r, gm, hν⟩ := hcoords.exists_isFlowCoords
    have hsingle : IsFlowCoords b Q M θ g s.sched s.n {mass M} ν r gm := by
      intro m hm l hl
      rw [mem_singleton_iff.mp hl]
      exact hν m hm (mass M) ⟨hα, hβ⟩
    have hw := (hg5 M s (mass M) hu ν r gm hsingle 0 (Nat.zero_le _)).2.2.2.2.1
    refine ⟨hu, hbound, hsum, fun p => ?_⟩
    obtain ⟨hMem, hpos, _, hlow⟩ := hw p
    exact ⟨hMem, hpos, hlow⟩
  · intro n hn
    obtain ⟨M₀, hpress⟩ := hg1 n hn
    refine ⟨M₀, fun M hM => ?_⟩
    obtain ⟨Lam, hLam⟩ := hex M n hn hM
    obtain ⟨minus, hminus, _⟩ := (hg3 M n hn hM).1
    have hu := hmass M (hn.trans hM)
    have hplus := hLam θ hθI
    have hab := ((hg2 M n hn hM Lam hLam (mass M) hu).2.1 θ hθI).2.1
    have hbelow := (hg3 M n hn hM).2 minus hminus (mass M) hu
    refine ⟨Lam θ, minus, hab, hbelow.1, hbelow.2.1, ?_, ?_, ?_⟩
    · exact ((hpress M hM θ hθI 0 le_rfl).1 (Lam θ) hplus).2.2.2.2.2
    · exact fun h hh => ((hpress M hM θ hθI h hh).1 (Lam θ) hplus).2.2.2.2.1
    · exact fun hM₀ h hh => ((hpress M hM θ hθI h hh).2 hM₀ minus hminus).2.2

end Phi44.Proofs
