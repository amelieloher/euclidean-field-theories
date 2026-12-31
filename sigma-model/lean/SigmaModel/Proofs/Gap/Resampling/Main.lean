module

public import SigmaModel.Statements.Gap.Resample

/-!
# `GapResample.Stmt` from `GapBisect.Stmt`
P2:L6102–6115 and L6161–6164. If no constant is uniform, a sequence of counterexamples is selected.
The finitely many members below the threshold of the local law have bounded width, so the sequence
is a selected family. Bisection on the full torus then contradicts the choice of the sequence.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SigmaModel

open Gap

namespace GapResample

variable {X : Type*} [MeasurableSpace X]

/-- The rectangle that covers the whole torus. -/
private def fullRectangle (v : VertexLaw X) : Rectangle v.w := ⟨0, v.w, v.w⟩

private lemma fullRectangle_allowed (v : VertexLaw X) : (fullRectangle v).allowed := by
  have hw : 0 < v.w := Nat.pos_of_ne_zero v.w_pos.out
  exact ⟨⟨hw, hw, (max_self v.w).le⟩, .inl rfl, .inl rfl⟩

private lemma fullRectangle_sites (v : VertexLaw X) : (fullRectangle v).sites = Finset.univ := by
  refine Finset.eq_univ_of_forall fun x => Finset.mem_image.2 ⟨(x.1.val, x.2.val), ?_, ?_⟩
  · simp only [fullRectangle, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt x.1, ZMod.val_lt x.2⟩
  · simp [fullRectangle]

/-- Conditioning on no coordinate gives the law itself. -/
private lemma given_empty (v : VertexLaw X) (q : v.Array) : v.given ∅ q = v.law := by
  have h : probPatch (∅ : v.Sites) q = id := by
    funext y i
    simp [probPatch]
  simp only [VertexLaw.given, probPrescribedLaw, h, Measure.map_id, id_eq]
  rfl

private lemma siteVariance_nonneg (v : VertexLaw X) (μ : Measure v.Array) (f : v.Array → ℝ)
    (z : Site v.w v.w) : 0 ≤ v.siteVariance μ f z :=
  integral_nonneg_of_ae (condExp_nonneg (.of_forall fun _ => sq_nonneg _))

/-- A sequence along which the local law parameter tends to infinity is a selected family. -/
private lemma selected_of_tendsto {I : Type*} (v : I → VertexLaw X) (β : I → ℝ)
    (hloc : ∀ u : ℕ, ∀ ε > (0 : ℝ), ∃ h₀ : ℕ, ∃ β₀ : ℝ,
      ∀ i h, h₀ ≤ h → 1 ≤ h → β₀ ≤ β i → 2*h ≤ (v i).w →
        ∀ o q, (v i).localError o h u q ≤ ε)
    (s : ℕ → I) (hs : ∀ n : ℕ, (n : ℝ) ≤ β (s n)) :
    Family.selected (X := X) fun n => v (s n) := by
  intro u ε hε
  obtain ⟨h₀, β₀, h⟩ := hloc u ε hε
  set W := (Finset.range ⌈β₀⌉₊).sup fun n => (v (s n)).w with hW
  refine ⟨max h₀ (W + 1), fun j k hk h1 hkw o q => ?_⟩
  refine h (s j) k (le_trans (le_max_left _ _) hk) h1 ?_ hkw o q
  by_cases hj : j < ⌈β₀⌉₊
  · have hjW : (v (s j)).w ≤ W :=
      Finset.le_sup (f := fun n => (v (s n)).w) (Finset.mem_range.2 hj)
    have hWk : W + 1 ≤ k := le_trans (le_max_right _ _) hk
    change 2 * k ≤ (v (s j)).w at hkw
    omega
  · exact (Nat.le_ceil β₀).trans ((Nat.cast_le.2 (not_lt.1 hj)).trans (hs j))

end GapResample

/-- P2:L6102–6115, L6161–6164: uniform resampling from the joint local-law limit, by selection of
a counterexample sequence and bisection on the full torus. -/
theorem GapResample.proof_of (bisect : GapBisect.Stmt) : GapResample.Stmt := by
  intro X _ _ I v β C c hC hc hreg hloc
  by_contra hcon
  have bad : ∀ n : ℕ, ∃ i, (n : ℝ) + 1 ≤ β i ∧ ∃ f : (v i).Array → ℝ, MemLp f 2 (v i).law ∧
      ((n : ℝ) + 1) * ∑ z, (v i).siteVariance (v i).law f z < variance f (v i).law := by
    intro n
    by_contra hn
    refine hcon ⟨(n : ℝ) + 1, (n : ℝ) + 1, by positivity, by positivity, fun i hi f hf => ?_⟩
    exact not_lt.1 fun hlt => hn ⟨i, hi, f, hf, hlt⟩
  choose s hs f hf hlt using bad
  have hsel : Family.selected (X := X) fun n => v (s n) :=
    GapResample.selected_of_tendsto v β hloc s fun n => (le_add_of_nonneg_right zero_le_one).trans
      (hs n)
  obtain ⟨C₀, -, key⟩ := bisect X (fun n => v (s n)) ⟨C, c, hC, hc, fun n => hreg (s n)⟩ hsel
  obtain ⟨n, hn⟩ := exists_nat_ge C₀
  have : Nonempty X := nonempty_of_isProbabilityMeasure (v (s n)).base
  obtain ⟨q⟩ : Nonempty (v (s n)).Array := inferInstance
  have h := key n (GapResample.fullRectangle (v (s n)))
    (GapResample.fullRectangle_allowed _) q
  dsimp only at h
  rw [GapResample.fullRectangle_sites, Finset.sdiff_self] at h
  change ∀ g : (v (s n)).Array → ℝ, MemLp g 2 ((v (s n)).given ∅ q) →
    variance g ((v (s n)).given ∅ q) ≤
      C₀ * ∑ z, (v (s n)).siteVariance ((v (s n)).given ∅ q) g z at h
  rw [GapResample.given_empty] at h
  refine (hlt n).not_ge ((h (f n) (hf n)).trans (mul_le_mul_of_nonneg_right (by linarith) ?_))
  exact Finset.sum_nonneg fun z _ => GapResample.siteVariance_nonneg _ _ _ z

end SigmaModel
