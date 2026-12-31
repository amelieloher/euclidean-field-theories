module

public import SigmaModel.Statements.Del.Refinement
public import SigmaModel.Proofs.Del.SampleJoin.Modulus

/-!
# Uniform smooth sampling increments for DelSampleJoin

A compact family with jointly continuous spatial derivatives has common increment
thresholds, by DelSmoothIncrement and P2:L4482–4488, P2:L4507.
-/

public section

namespace SigmaModel.DelSampleJoin

open Del Compact Stiff

/-- Use one mesh and stiffness threshold for all pairs in a smooth path family. -/
theorem smoothFamily_increment (increment : DelSmoothIncrement.Stmt)
    {L : ℕ} {r : Rules 3 L} (hr : r.Valid) {radius : ℝ} (hrad : 1 ≤ radius)
    {T : Type} [PseudoMetricSpace T] {I : Set T} (hI : IsCompact I)
    (v : T → JoinContField)
    (hv : ∀ t ∈ I, JoinContRegular (200 * (radius + 10)) (v t))
    (hext : ∀ t ∈ I, ∀ t' ∈ I, Set.EqOn (v t) (v t') (joinContDisk radius)ᶜ)
    (hder : ContinuousOn (fun p : T × E2 => fderiv ℝ (v p.1) p.2)
      (I ×ˢ joinContDisk (200 * (radius + 10) + 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ b₀ : ℝ, 0 < h₀ ∧ 1 ≤ b₀ ∧
      ∀ (H β : ℝ) (R : ℕ) (hs : (r.schedule H β R).Valid)
        (D : Chain (r.schedule H β R) hs), r.ChainValid D →
      ∀ i : Fin ((r.schedule H β R).J + 1),
      letI := (r.schedule H β R).levelNeZero hs false i
      b₀ ≤ D.b i.val →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      100000 * (radius + 5) / h < (r.schedule H β R).sideAt false i →
      ∀ (o : (r.schedule H β R).LevelSite false i) (t t' : T), t ∈ I → t' ∈ I →
      ∀ q q' : Config ((r.schedule H β R).LevelSite false i) 3,
      q ∈ chart r.t.τ → q' ∈ chart r.t.τ →
      agreesOff (ball o (Nat.ceil (radius / h))) q q' →
      (∀ x ∈ ball o (Nat.ceil (100 * (radius + 10) / h)),
        (q x : Amb 3) = v t (nodePoint h o x) ∧ (q' x : Amb 3) = v t' (nodePoint h o x)) →
      |spinEnergy r.t ((D.laws false).U i) q' - spinEnergy r.t ((D.laws false).U i) q -
        (joinContEnergy (v t') (joinContDisk (2 * radius + 6)) -
          joinContEnergy (v t) (joinContDisk (2 * radius + 6)))| ≤ ε := by
  obtain ⟨B, hB, ω, hω, hωlim, hderBound, hderMod⟩ :=
    exists_spatial_modulus hI (isCompact_closedBall _ _) hder
  obtain ⟨h₀, b₀, hh₀, hb₀, hinc⟩ := increment L r hr radius B hrad hB ω hω hωlim ε hε
  refine ⟨h₀, b₀, hh₀, hb₀, ?_⟩
  intro H β R hs D hD i
  let := (r.schedule H β R).levelNeZero hs false i
  intro hb h hh hh' hR o t t' ht ht' q q' hq hq' hoff hnodes
  refine hinc H β R hs D hD i hb h hh hh' hR o (v t) (v t') (hv t ht)
    (hv t' ht') (hext t ht t' ht') ?_ ?_ q q' hq hq' hoff hnodes
  · intro z hz
    have hz' := Metric.ball_subset_closedBall hz
    exact ⟨hderBound t ht z hz', hderBound t' ht' z hz'⟩
  · intro x hx y hy
    simpa only [Prod.fst, Prod.snd, dist_eq_norm] using
      hderMod t ht t' ht' x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)

end SigmaModel.DelSampleJoin
