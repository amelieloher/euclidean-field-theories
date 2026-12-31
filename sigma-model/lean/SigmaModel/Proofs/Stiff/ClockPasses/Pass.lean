module

public import SigmaModel.Proofs.Stiff.ClockPasses.Geometry
import SigmaModel.Proofs.Compact.PassExtension.Extension
import SigmaModel.Proofs.Compact.MinimumMatch.Smooth
import SigmaModel.Proofs.Moves.PenaltyJets.LocalJetOperator

/-! Local extensions and selectors for `ClockPasses`, P2:L1166, L1471–1475, L1510. -/

public section

open SigmaModel.Compact SigmaModel.CompactPass SigmaModel.Stiff SigmaModel.Hist

namespace SigmaModel.ClockPasses

variable {d : ℕ} {r : ClockRules d} {g : Grid}

private theorem smooth_pass {n k : ℕ} (hg : g.Legal) {y : g.Y}
    {F : Config (g.X ⊕ g.Y) n → ℝ} {B b C : ℝ}
    (hB : 0 < B) (hb : 1 ≤ b) (hC : 9 ≤ C)
    (hcost : B * (max 1 (((2*k+1)^2*((g.L+1)^2+1) : ℕ) : ℝ))^9 ≤ C)
    (hs : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension F) (ambientChart Set.univ))
    (hrange : ∀ q, 0 ≤ F q ∧ F q ≤ 1)
    (hlocal : ∀ q q', (∀ x, g.index x ∈ ball y k → q (.inl x) = q' (.inl x)) →
      (∀ Y ∈ ball y k, q (.inr Y) = q' (.inr Y)) → F q = F q')
    (hjet : ∀ q m, 1 ≤ m → m ≤ 9 → ∀ (I : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb n),
      (∀ i, ‖v i‖ ≤ 1) → |jet F q I v| ≤ B * b^m) :
    smoothBound F 9 (C * b^C) := by
  classical
  let Q := ball y k
  let P := (Finset.univ.filter fun x : g.X => g.index x ∈ Q).disjSum Q
  let N : ℝ := max 1 (((2*k+1)^2*((g.L+1)^2+1) : ℕ) : ℝ)
  have hN : 1 ≤ N := le_max_left _ _
  have hPc : (P.card : ℝ) ≤ N := by
    exact (by exact_mod_cast readSites_card hg y k : (P.card : ℝ) ≤ _).trans (le_max_right _ _)
  have hloc (q q' : Config (g.X ⊕ g.Y) n) (h : ∀ x ∈ P, q x = q' x) : F q = F q' :=
    hlocal q q' (fun x hx => h (.inl x) (by simp [P, Q, hx]))
      (fun Y hY => h (.inr Y) (by simpa [P, Q] using hY))
  refine ⟨hs, fun q m hm => ?_⟩
  have hb1 : 1 ≤ b^C := Real.one_le_rpow hb (by linarith)
  rcases m with _ | m
  · apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro v
    rw [iteratedFDeriv_zero_apply, CompactMinimumComparison.normalizedExtension_coe]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (hrange q).1] using
      (hrange q).2.trans (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ C) hb1)
  · have hm' : 1 ≤ m+1 := by omega
    have hJ := CompactLocalJetOperatorBound.proof (g.X ⊕ g.Y) ℝ n F P hs hloc q (m+1)
      (B * b^(m+1)) hm' (by positivity)
      (fun I v hv => by simpa only [Real.norm_eq_abs] using hjet q (m+1) hm' hm I v hv)
    have hh : (P.card : ℝ)^(m+1) ≤ N^9 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hPc _).trans (pow_le_pow_right₀ hN hm)
    have hp : b^(m+1) ≤ b^C := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hb
        ((by exact_mod_cast hm : ((m+1 : ℕ) : ℝ) ≤ 9).trans hC)
    calc
      _ ≤ B * b^(m+1) * (P.card : ℝ)^(m+1) := hJ
      _ = (B * (P.card : ℝ)^(m+1)) * b^(m+1) := by ring
      _ ≤ C * b^C :=
        mul_le_mul ((mul_le_mul_of_nonneg_left hh hB.le).trans hcost) hp (by positivity)
          (by linarith)

/-- The bounds on one grid needed by the pass extension and the failure selector. -/
structure GridPassFacts (r : ClockRules d) (P : PassConstants r.t.τ) (b : ℝ)
    (g : Grid) (I : Incoming g (d+1)) (S : Config g.Y (d+1) → Config g.X (d+1)) : Prop where
  allocation : (r.input P g I S).A.Bounds
  margins : ObservationMargins (r.input P g I S) r.φ r.t
  localCentres : g.LocalCentres r.t.τ r.j S
  dominates : ∀ V ∈ chart (r.t.τ / 2), ∀ q : Config g.X (d+1),
    (∀ Y, 1 / 2 < ‖g.mean r.φ q Y‖) → (r.input P g I S).A.Dominates r.φ r.t q V (S V)
  running : ∀ a ∈ g.running (n := d+1) r.φ r.t, a.2 ∈ chart (r.t.τ / 4) ∧
    ∀ Y, 3 / 4 < ‖g.mean r.φ a.1 Y‖
  failure : ∀ a ∈ g.running r.φ r.t, ∀ θ ∈ trialRange, ∀ j : g.TestLabel,
    let A := (r.input P g I S).A
    let near := fun Y => ∃ Z ∈ g.testPatch A r.j r.t.rcut j, siteDist Y Z ≤ 2
    (∀ e : Bond g.fine, near (g.index e.1) ∨ near (g.index e.tip) → chord a.1 e < 2 * r.t.δ) →
    (∀ Y, near Y → g.noiseChord r.φ a.1 a.2 Y < 2 * r.t.δ) →
    A.pass r.φ r.t b θ a.1 a.2 (S a.2) j = 1

private theorem select_pass {P : PassConstants r.t.τ} {b θ : ℝ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    (hg : g.Legal) (hF : GridPassFacts r P b g I S) (hθ : θ ∈ trialRange)
    (hk : 10 * (P.M + r.j + r.t.rcut + 1) + 3 ≤ P.k₀)
    (heq : ∀ a ∈ g.running r.φ r.t, ∀ j,
      (g.movePassData r.φ r.t P.cτ P.cm b θ (r.input P g I S).A S r.j P.M).pass j a =
        (r.input P g I S).A.pass r.φ r.t b θ a.1 a.2 (S a.2) j) :
    g.SelectingPasses r.φ r.t
      (g.movePassData r.φ r.t P.cτ P.cm b θ (r.input P g I S).A S r.j P.M) P.k₀ := by
  intro a ha j hj
  by_contra! hn
  have near {Y Z W : g.Y} (hZ : Z ∈ g.testPatch (r.input P g I S).A r.j r.t.rcut j)
      (hY : siteDist Y Z ≤ 2) (hW : siteDist W Y ≤ 1) :
      W ∈ ball (g.testCentre j) P.k₀ := by
    have h := near_testPatch r P hg I S hF.localCentres j hZ hY hW
    rw [mem_ball_iff] at h ⊢
    exact h.trans hk
  have hf (e : Bond g.fine) (he :
      (∃ Z ∈ g.testPatch (r.input P g I S).A r.j r.t.rcut j, siteDist (g.index e.1) Z ≤ 2) ∨
      (∃ Z ∈ g.testPatch (r.input P g I S).A r.j r.t.rcut j, siteDist (g.index e.tip) Z ≤ 2)) :
      chord a.1 e < 2*r.t.δ := by
    apply hn.1 e
    rcases he with ⟨Z, hZ, hdist⟩ | ⟨Z, hZ, hdist⟩
    · exact near hZ hdist (by simp [siteDist])
    · exact near hZ hdist (index_tip_dist g hg e)
  have hnoise (Y : g.Y)
      (hY : ∃ Z ∈ g.testPatch (r.input P g I S).A r.j r.t.rcut j, siteDist Y Z ≤ 2) :
      g.noiseChord r.φ a.1 a.2 Y < 2*r.t.δ := by
    obtain ⟨Z, hZ, hdist⟩ := hY
    exact hn.2 Y (near hZ hdist (by simp [siteDist]))
  rw [heq a ha j, hF.failure a ha θ hθ j hf hnoise] at hj
  exact (lt_irrefl _ hj).elim

/-- Ordered site bounds for the literal extended pass at a single strength. -/
@[expose] def PassJetBound (r : ClockRules d) (P : PassConstants r.t.τ) (g : Grid)
    (S : Config g.Y (d+1) → Config g.X (d+1)) (I : Incoming g (d+1)) (b B : ℝ) : Prop :=
  ∀ θ ∈ trialRange, ∀ j,
    let Q := g.movePassData r.φ r.t P.cτ P.cm b θ (r.input P g I S).A S r.j P.M
    ∀ q (m : ℕ), 1 ≤ m → m ≤ 9 → ∀ (i : Fin m → g.X ⊕ g.Y) (v : Fin m → Amb (d+1)),
      (∀ l, ‖v l‖ ≤ 1) → |jet (Q.pass j ∘ splitState) q i v| ≤ B * b^m

/-- Turn a one-grid extension and its site estimates into the interface for marked moves. -/
theorem passInput {P : PassConstants r.t.τ} {b B : ℝ}
    {I : Incoming g (d+1)} {S : Config g.Y (d+1) → Config g.X (d+1)}
    (hn : 3 ≤ d+1) (hg : g.Legal) (hL : 10 ≤ g.L) (hφ : IsBump r.φ) (ht : r.t.Valid)
    (hP : P.Positive) (hb : 1 ≤ b) (hB : 0 < B) (hC : 9 ≤ P.Cpass)
    (hsize : 100 * (P.M + r.j + r.t.rcut + 1) ≤ g.coarse)
    (hk : 10 * (P.M + r.j + r.t.rcut + 1) + 3 ≤ P.k₀)
    (hcost : B * (max 1 (((2*P.k₀+1)^2*((g.L+1)^2+1) : ℕ) : ℝ))^9 ≤ P.Cpass)
    (hF : GridPassFacts r P b g I S) (hJ : PassJetBound r P g S I b B) :
    r.PassInput P b (r.input P g I S) := by
  refine ⟨hF.allocation, hF.margins, ?_⟩
  intro θ hθ
  have hθ' : 1/2 ≤ θ ∧ θ ≤ 2 := hθ
  obtain ⟨hRange, hSmooth, hEq, hRot, hLocal⟩ :=
    CompactPassExtension.proof (d+1) hn g r.φ r.t hg hL hφ ht P.cτ P.cm r.j P.M hsize
      P.grow P.C₁ P.c₁ P.C₂ P.c₂ hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.1
      hF.allocation S hF.localCentres hF.dominates b θ (by linarith) hθ'.1 hθ'.2
  have hball (j : g.TestLabel) :
      ball (g.testCentre j) (10 * (P.M + r.j + r.t.rcut + 1)) ⊆
        ball (g.testCentre j) P.k₀ := by
    intro Y hY
    rw [mem_ball_iff] at hY ⊢
    omega
  refine ⟨?_, ?_, select_pass hg hF hθ hk (fun a ha j =>
    hEq j a.1 a.2 (hF.running a ha).1 (hF.running a ha).2)⟩
  · intro j Y hY
    rcases Finset.mem_union.mp hY with hY | hY
    · exact hball j (testPatch_subset r P hg I S hF.localCentres j hY)
    · have hh := guard_subset_ball g hg j _ hY
      change Y ∈ ball (g.testCentre j) (passRadius P.M r.j r.t.rcut + 1) at hh
      change Y ∈ ball (g.testCentre j) P.k₀
      apply (mem_ball_iff (g.testCentre j) (Y : g.Y) P.k₀).mpr
      have hh' := (mem_ball_iff (g.testCentre j) (Y : g.Y) _).mp hh
      unfold passRadius at hh'
      omega
  · intro j
    refine ⟨fun a => hRange j a.1 a.2, fun a q => hRot j a q.1 q.2, ?_,
      fun a a' ha hV => hLocal j a.1 a'.1 a.2 a'.2
        (fun x hx => ha x (hball j hx)) (fun Y hY => hV Y (hball j hY))⟩
    exact smooth_pass (y := g.testCentre j) hg hB hb hC hcost (hSmooth j)
      (fun q => hRange j (fun x => q (.inl x)) (fun Y => q (.inr Y)))
      (fun q q' hq hV => hLocal j _ _ _ _
        (fun x hx => hq x (hball j hx)) (fun Y hY => hV Y (hball j hY))) (hJ θ hθ j)

end SigmaModel.ClockPasses
