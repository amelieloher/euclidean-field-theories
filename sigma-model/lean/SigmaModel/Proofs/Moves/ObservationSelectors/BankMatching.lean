module

public import SigmaModel.Proofs.Moves.ObservationSelectors.Families

/-!
# Matched observation-stage families
P2:L1726–1738, L1769.

The exact candidate correspondence is assembled on the enlarged pass patch,
using the joint fine and observation index bijection.
-/

public section

open MeasureTheory SigmaModel.Compact SigmaModel.MovesMixture

namespace SigmaModel.CompactObservationSelectors

noncomputable section

variable {n : ℕ} {φ : ℝ → ℝ} {d : Tests} {p : Bounds} {read : ℕ} {mass : ℝ}
variable {a a' : ObservationMoveInput n}
variable {cτ : PassProfile (d.τ / 4) (d.τ / 2)} {cm : PassProfile (1 / 4) (1 / 2)}

@[expose] def GridBank.selectors (F : GridBank a.g n φ d a.I.U p read mass)
    (cτ : PassProfile (d.τ / 4) (d.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2))
    (ρ ρmove ρread : ℕ) : a.Rules :=
  let q := a.g.movePassData φ d cτ cm p.b 1 a.A a.S a.j₀ a.M
  fun j => mixture (F.rules (A := q.patch j) (ρ := ρ)) (q.centre j)
    (neighbourhood (q.patch j) ρmove) (neighbourhood (q.patch j) ρread)

theorem GridBank.selectors_match (F : GridBank a.g n φ d a.I.U p read mass)
    (F' : GridBank a'.g n φ d a'.I.U p read mass)
    {ρ ρmove ρread : ℕ} (hρ : ρ ≤ p.D) (hm : ρmove ≤ p.D) (hr : ρread ≤ p.D) (same : Bool)
    (hSpin : ∀ {A : Finset a.g.Y} {A' : Finset a'.g.Y} {s : ℕ}, 10 * (p.D + 1) ≤ s →
      ∀ {m : Match A A' s}, m.sameGrid = same → ∀ P : RulePatchMap a.g.index id a'.g.index id m,
      P.GridOffsets → ∀ (y : {x : a.g.X // a.g.index x ∈ neighbourhood A s}),
      a.g.index y.val ∈ neighbourhood A ρ → ∀ high,
      MarksAgree P (F.spin high y.val) (F'.spin high (P.fine y).val) true)
    (hNoise : ∀ {A : Finset a.g.Y} {A' : Finset a'.g.Y} {s : ℕ} {m : Match A A' s},
      ∀ P : RulePatchMap a.g.index id a'.g.index id m, P.GridOffsets →
      ∀ Y : neighbourhood A s, P.rulesAgree (F.noise Y.val) (F'.noise (m.equiv Y).val) true) :
    a.SelectorsMatch a' φ d cτ cm p.b p.D true same
      (F.selectors cτ cm ρ ρmove ρread) (F'.selectors cτ cm ρ ρmove ρread) := by
  intro j j' s hs _ m hsame P hP
  have hρs : ρ ≤ s := by omega
  apply indexed_mixture_match P hρs (by omega : ρmove ≤ s) (by omega : ρread ≤ s)
    _ _ _ _ (fun i => (F.candidate i).selector.2.2.1)
    (fun i => (F'.candidate i).selector.2.2.1)
  rintro (⟨high,y⟩ | Y)
  · rw [indexMatch_spin]
    exact hSpin hs hsame P hP ⟨y.val, Compact.nbhd_mono hρs y.2⟩ y.2 high
  · rw [indexMatch_noise]
    exact marksAgree_of_rulesAgree (hNoise P hP ⟨Y.val, Compact.nbhd_mono hρs Y.2⟩)

private theorem bank_carried (F : GridBank a.g n φ d a.I.U p read mass)
    (hg : a.g.Legal) (h0 : a.g.remainder = 0) (ρ ρmove ρread : ℕ)
    {σ : a.g.Y ≃ a.g.Y} {f : a.g.X ≃ a.g.X} (hs : a.g.Symmetry σ f)
    (hSpin : ∀ b y, MarksConj (fun r => (r.1 ∘ f.symm, r.2 ∘ σ.symm)) true
        (F.spin b y) (F.spin b (f y)))
    (hNoise : ∀ Y, RuleCarried σ f σ true (F.noise Y) (F.noise (σ Y)))
    {A A' : Finset a.g.Y} (c c' : a.g.Y) (hA' : A' = A.map σ.toEmbedding) :
    RuleCarried σ f σ true
      (mixture (F.rules (A := A) (ρ := ρ)) c (neighbourhood A ρmove) (neighbourhood A ρread))
      (mixture (F.rules (A := A') (ρ := ρ)) c'
        (neighbourhood A' ρmove) (neighbourhood A' ρread)) := by
  subst A'
  refine indexed_mixture_symmetry hg h0 hs ρ ρmove ρread _ _ c c'
    (fun i => (F.candidate i).selector.2.2.1) (fun i => (F.candidate i).selector.2.2.1) ?_
  rintro (⟨high,y⟩ | Y)
  · exact hSpin high y.val
  · obtain ⟨_, _, e, he, hk, ha⟩ := hNoise Y.val
    exact ⟨e, he, hk, fun r => (ha r).2⟩

theorem GridBank.selectors_symmetric (F : GridBank a.g n φ d a.I.U p read mass)
    (hg : a.g.Legal) (h0 : a.g.remainder = 0) (ρ ρmove ρread : ℕ)
    (hSpin : ∀ (σ : a.g.Y ≃ a.g.Y) (f : a.g.X ≃ a.g.X), a.g.Symmetry σ f →
      ∀ b y, MarksConj (fun r => (r.1 ∘ f.symm, r.2 ∘ σ.symm)) true
        (F.spin b y) (F.spin b (f y)))
    (hNoise : ∀ (σ : a.g.Y ≃ a.g.Y) (f : a.g.X ≃ a.g.X), a.g.Symmetry σ f →
      ∀ Y, RuleCarried σ f σ true (F.noise Y) (F.noise (σ Y))) :
    a.SelectorsSymmetric φ d cτ cm p.b true (F.selectors cτ cm ρ ρmove ρread) := by
  intro σ f hs j j' hpatch _
  let q := a.g.movePassData φ d cτ cm p.b 1 a.A a.S a.j₀ a.M
  exact bank_carried F hg h0 ρ ρmove ρread hs (hSpin σ f hs) (hNoise σ f hs)
    (q.centre j) (q.centre j') hpatch

end
end SigmaModel.CompactObservationSelectors
