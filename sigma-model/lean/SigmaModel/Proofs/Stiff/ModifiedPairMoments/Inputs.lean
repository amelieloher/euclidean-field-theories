module

public import SigmaModel.Proofs.Stiff.ModifiedPairMoments.Endpoint
import SigmaModel.Proofs.Stiff.Interpolation.Geometry

/-! # Input bounds for ModifiedPairMoments, P2:L2465–2486 and P2:L2679–2688. -/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.RegularFamily

namespace SigmaModel.ModifiedPairMoments

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

@[expose] def constantBudget (M : ℕ → ℝ) : ℝ := 1 + ∑ k ∈ Finset.range 9, M k

theorem budget_pos {M : ℕ → ℝ} (hM : ∀ k, 0 < M k) : 0 < constantBudget M := by
  unfold constantBudget
  exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => (hM k).le)

theorem constant_input {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j) (hM : ∀ k, 0 < M k) :
    D.Input c B a csp M' p Cc ac Ch ch vh (fun _ => constantBudget M) Ader j := by
  obtain ⟨hleg, hφ, hv, hprec, hq, ⟨hs, hrot, hh, hj⟩, hbτ, hcen, hhist⟩ := h
  refine ⟨hleg, hφ, hv, hprec, hq, ⟨hs, hrot, hh, ?_⟩, hbτ, hcen, hhist⟩
  intro m h1 hm I v hv q hq
  obtain ⟨hb, hc⟩ := hj m h1 hm I v hv q hq
  have hs := Finset.single_le_sum (s := Finset.range 9) (fun k _ => (hM k).le)
    (Finset.mem_range.mpr (show max 4 m < 9 by omega))
  have hle : M (max 4 m) ≤ constantBudget M := by unfold constantBudget; linarith
  exact ⟨hb.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)), hc⟩

@[expose] def centreMajorantMass (ac : ℝ) := 2 * (4 * CompactMargins.expMass ac)

@[expose] def centreCap (Cc ac : ℝ) :=
  (1 + 4*Cc*(centreMajorantMass ac + (centreMajorantMass ac)^2))⁻¹

theorem centreCap_pos {Cc ac : ℝ} (hCc : 0 < Cc) (hac : 0 < ac) : 0 < centreCap Cc ac := by
  have hm := CompactMargins.expMass_pos hac
  unfold centreCap centreMajorantMass
  positivity

private theorem centre_close {Cc ac : ℝ} {V : Config g.Y (d+1)}
    (hCc : 0 < Cc) (hac : 0 < ac) (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1)
    (hcap : D.tests.τ ≤ centreCap Cc ac) (hV : V ∈ chart (2*D.tests.τ)) (x : g.X)
    (hclose : ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ ≤
      Cc * (D.tests.τ^2 * g.majorant ac V x + (g.majorant ac V x)^2)) :
    ‖(D.centres V x : Amb (d+1)) - D.pred V x‖ ≤ 1/4 := by
  let τ := D.tests.τ
  let A := centreMajorantMass ac
  let s := g.majorant ac V x
  have hA : 0 < A := by dsimp [A, centreMajorantMass]; linarith [CompactMargins.expMass_pos hac]
  have hs : 0 ≤ s :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hle : s ≤ A*τ := (ConditionalInterpolation.majorant_le hac hτ.le hV x).trans_eq
    (by dsimp [A,centreMajorantMass,τ]; ring)
  have hτ₂ : τ^2 ≤ τ :=
    (pow_le_pow_of_le_one hτ.le hτ'.le (by decide : 1 ≤ 2)).trans_eq (pow_one _)
  have hτ₃ : τ^3 ≤ τ :=
    (pow_le_pow_of_le_one hτ.le hτ'.le (by decide : 1 ≤ 3)).trans_eq (pow_one _)
  have hcap' : τ * (1 + 4*Cc*(A + A^2)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp (by simpa only [one_div, centreCap, A, τ] using hcap)
  refine hclose.trans ?_
  calc
    Cc * (τ^2*s + s^2) ≤ Cc * (τ^2*(A*τ) + (A*τ)^2) := by gcongr
    _ = Cc * (A*τ^3 + A^2*τ^2) := by ring
    _ ≤ Cc * (A*τ + A^2*τ) := by gcongr
    _ ≤ 1/4 := by nlinarith

/-- The fine-chart conclusion of ConditionalTaylor supplies an endpoint for the interpolation. -/
theorem make_endpoint {c B a csp M' p Cc ac Ch ch vh : ℝ} {M Ader : ℕ → ℝ} {j : ℕ}
    (h : D.Input c B a csp M' p Cc ac Ch ch vh M Ader j)
    (hCc : 0 < Cc) (hac : 0 < ac) (hb : 0 < D.b)
    (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1) (hcap : D.tests.τ ≤ centreCap Cc ac)
    (hTaylor : ∀ V ∈ chart (2*D.tests.τ), ∀ E : Frame d g.X, Stiff.IsFrame (D.pred V) E →
      (∀ z x, ‖D.q V E z x‖ = 1) ∧
      ∀ z (q : Config g.X (d+1)), (∀ x, (q x : Amb (d+1)) = D.q V E z x) →
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, 3/4 < ‖g.mean D.φ q Y‖)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) :
    Nonempty (Endpoint D V E) := by
  obtain ⟨_, _, _, _, _, hreg, _, ⟨Sstar,hcen⟩, hhist⟩ := h
  have hp (x : g.X) : g.predict D.φ D.incoming.K V x ≠ 0 := by
    intro hx
    have hunit := (hE x).1
    simp [ConditionalData.pred, Grid.T, hat, hx] at hunit
  obtain ⟨S⟩ := local_chart D hV hp hE
  have hdom : S.FineDomain E := by
    intro u hu z
    obtain ⟨hunit, hinside⟩ := hTaylor (read V u) (S.read_chart hu) _ (S.frame hE hu)
    let q : Config g.X (d+1) := fun x => ⟨_, by
      rw [Metric.mem_sphere, dist_zero_right, hunit z x]⟩
    obtain ⟨hqc, hm⟩ := hinside z q fun _ => rfl
    exact ⟨q, fun _ => rfl, hqc, fun Y => norm_pos_iff.mp (by linarith [hm Y])⟩
  refine ⟨⟨S,hE,hdom,hτ,hτ',hreg.1,hhist.2.1,hhist.2.2.1,hb,
    S.centre_smooth hE hτ hcen.2.1.2.2, ?_⟩⟩
  intro x
  apply S.centre_small hE S.base_mem x
  rw [read_base]
  have hV' : V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans (by linarith)
  exact centre_close hCc hac hτ hτ' hcap hV x (hcen.2.2.2.2 V hV' x).2.2

end
end SigmaModel.ModifiedPairMoments

