module

public import SigmaModel.Proofs.Lift.OneSmooth.Completion
public import SigmaModel.Proofs.Lift.OneSmooth.SmoothTrace

/-! LiftOneSmooth (L4016–L4020): coefficient extension, product estimates and gluing. -/

public section

namespace SigmaModel.LiftOneSmoothProof

open LiftOneProof LiftFlatScore LiftUncutSmoothProof Filter Tools
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {n L : ℕ} [NeZero L] (D : LiftStepData n L) (X : TorusChain) (i : ℕ)

abbrev auxPred := prediction D (liftAux L D.strength) 0

open Classical in
def entryExtension (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n)
    (G : AuxCoarse D → AmbientPair D → ℝ) (u : Sites X i → Amb n) : ℝ :=
  prediction D X i x α + ambientCutoff D X i x.1 u *
    ∑ j, if pull D X i x.1 j = α.1 then
      G j (copyLinear D X i x.1 u) - auxPred D (auxAnchor D X i x.1, x.2) (j, α.2)
      else 0

theorem entry_eventually (hb : 0 ≤ D.strength) (hb' : 0 ≤ D.nextStrength)
    (q : Config (Sites X i) n)
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n)
    (G : AuxCoarse D → AmbientPair D → ℝ)
    (hG : ∀ j, ∀ᶠ p in 𝓝 (copied D X i x.1 q), G j (Bg.ambientConfig p) =
      D.uncut (p ∘ Sum.inl) (p ∘ Sum.inr) (auxAnchor D X i x.1, x.2) (j, α.2)) :
    ∀ᶠ v in 𝓝 q, entryExtension D X i x α G (Bg.ambientConfig v) =
      D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  classical
  have h (j : AuxCoarse D) : ∀ᶠ v in 𝓝 q,
      G j (Bg.ambientConfig (copied D X i x.1 v)) =
      D.uncut (copied D X i x.1 v ∘ Sum.inl) (copied D X i x.1 v ∘ Sum.inr)
        (auxAnchor D X i x.1, x.2) (j, α.2) :=
    (copied_continuous D X i x.1).continuousAt.tendsto.eventually (hG j)
  filter_upwards [Filter.eventually_all.mpr h] with v hv
  unfold entryExtension
  rw [cutoff_trace D X i hb hb', kernel_formula]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [copyLinear_trace, hv j]
  split
  · unfold LiftStepData.uncut
    rw [Matrix.add_apply]
    change auxPred D _ _ + _ - auxPred D _ _ = _
    ring
  · rfl

theorem entry_smooth (q : Config (Sites X i) n)
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n)
    (G : AuxCoarse D → AmbientPair D → ℝ)
    (hG : ∀ j, ContDiffAt ℝ (⊤ : ENat) (G j) (Bg.ambientConfig (copied D X i x.1 q))) :
    ContDiffAt ℝ (⊤ : ENat) (entryExtension D X i x α G) (Bg.ambientConfig q) := by
  classical
  unfold entryExtension
  apply contDiffAt_const.add
  apply (cutoff_smooth D X i x.1).contDiffAt.mul
  apply ContDiffAt.sum
  intro j _
  split
  · have h := hG j
    rw [← copyLinear_trace] at h
    exact (h.comp _ (copyLinear D X i x.1).contDiff.contDiffAt).sub contDiffAt_const
  · exact contDiffAt_const

theorem entry_jets (r : ℕ) (q : Config (Sites X i) n)
    (x : LiftLabel (X.Grp i) n) (α : LiftLabel (X.Grp (i + 1)) n)
    (G : AuxCoarse D → AmbientPair D → ℝ) (B N M : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hp : ‖prediction D X i x α‖ ≤ B)
    (ha : ∀ j, ‖auxPred D (auxAnchor D X i x.1, x.2) (j, α.2)‖ ≤ B)
    (hcut : LiftFlatScore.JetAt r (ambientCutoff D X i x.1) (Bg.ambientConfig q) M)
    (hG : ∀ j, LiftFlatScore.JetAt r (G j) (Bg.ambientConfig (copied D X i x.1 q)) N) :
    LiftFlatScore.JetAt r (entryExtension D X i x α G) (Bg.ambientConfig q)
      (B + 2^r * M * ((Fintype.card (AuxCoarse D) : ℝ) * (N+B))) := by
  classical
  have hsum : LiftFlatScore.JetAt r (fun u : Sites X i → Amb n =>
      ∑ j, if pull D X i x.1 j = α.1 then
        G j (copyLinear D X i x.1 u) - auxPred D (auxAnchor D X i x.1, x.2) (j, α.2)
        else 0) (Bg.ambientConfig q) ((Fintype.card (AuxCoarse D) : ℝ) * (N+B)) := by
    have hpart (j : AuxCoarse D) : LiftFlatScore.JetAt r (fun u : Sites X i → Amb n =>
        if pull D X i x.1 j = α.1 then G j (copyLinear D X i x.1 u) -
          auxPred D (auxAnchor D X i x.1, x.2) (j, α.2) else 0)
        (Bg.ambientConfig q) (N+B) := by
      split
      · have h := hG j
        rw [← copyLinear_trace] at h
        have hh := LiftFlatScore.JetAt.affine (copyLinear D X i x.1) 0
          (by simpa only [zero_add] using h : LiftFlatScore.JetAt r (G j)
            (0 + copyLinear D X i x.1 (Bg.ambientConfig q)) N)
        have hc : LiftFlatScore.JetAt r (fun u => G j (copyLinear D X i x.1 u))
            (Bg.ambientConfig q) N := by
          rw [max_eq_left (copyLinear_norm D X i x.1), one_pow, mul_one] at hh
          simpa only [zero_add] using hh
        exact hc.sub ((LiftFlatScore.JetAt.const r _ _).mono (ha j))
      · exact (LiftFlatScore.JetAt.const r 0 _).mono (by simpa using add_nonneg hN hB)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (LiftFlatScore.JetAt.sum Finset.univ fun j _ => hpart j)
  exact ((LiftFlatScore.JetAt.const r _ _).mono hp).add (hcut.mul hsum)

/-- Componentwise local smoothness gives the matrix-valued smooth kernel. -/
theorem smoothKernel_of_entries (q₀ : Config (Sites X i) n)
    (h : ∀ x α (q : Config (Sites X i) n), ∃ G : (Sites X i → Amb n) → ℝ,
      ContDiffAt ℝ (⊤ : ENat) G (Bg.ambientConfig q) ∧
      ∀ᶠ v in 𝓝 q, G (Bg.ambientConfig v) =
        D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x α) :
    LiftSmoothKernel (D.kernel X i) := by
  classical
  choose G hG htrace using fun x α => global_smooth_spin_trace q₀
    (fun v => D.kernel X i (v ∘ Sum.inl) (v ∘ Sum.inr) x α) (h x α)
  let H := fun u : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) =>
    Matrix.of (fun x α => G x α (Sum.elim u.1 u.2))
  refine ⟨H, ?_, ?_⟩
  · have hjoin : ContDiff ℝ (⊤ : ENat)
        (fun u : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) => Sum.elim u.1 u.2) := by
      apply contDiff_pi.mpr
      intro j
      cases j with
      | inl x => exact (contDiff_apply ℝ _ x).comp contDiff_fst
      | inr y => exact (contDiff_apply ℝ _ y).comp contDiff_snd
    change ContDiff ℝ (⊤ : ENat)
      (fun u : (X.Grp i → Amb n) × (X.Grp (i+1) → Amb n) =>
        Matrix.of (fun x α => G x α (Sum.elim u.1 u.2)))
    apply contDiff_pi.mpr
    intro x
    apply contDiff_pi.mpr
    intro α
    exact (hG x α).comp hjoin
  · intro q V
    ext x α
    change G x α (Sum.elim (Bg.ambientConfig q) (Bg.ambientConfig V)) = _
    have he : Bg.ambientConfig (Sum.elim q V) =
        Sum.elim (Bg.ambientConfig q) (Bg.ambientConfig V) := by
      funext j
      cases j <;> rfl
    rw [← he]
    exact htrace x α (Sum.elim q V)

end

end SigmaModel.LiftOneSmoothProof

