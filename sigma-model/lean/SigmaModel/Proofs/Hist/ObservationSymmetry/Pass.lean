module

public import SigmaModel.Proofs.Hist.ObservationSymmetry.Folding
public import SigmaModel.Proofs.Hist.ObservationSymmetry.Labels

/-!
# Equivariance of the extended passes (for `HistoryObservationSymmetry.Stmt`, P2:L1864, L2993)

The extended passes of P2:L1166 are equivariant on the whole product. The reference centres
commute with the symmetries only on the coarse chart. Where the guard of a label does not
vanish, the coarse configuration is folded onto a square about the label, which puts it on
the chart without changing the centres which the pass reads.
-/

public section

namespace SigmaModel.HistoryObservationSymmetry

open Compact CompactPenaltyRegularity

variable {n : ℕ} {g : Grid} {σ : g.Y ≃ g.Y} {f : g.X ≃ g.X} {φ : ℝ → ℝ} {τ : ℝ}
  {U : Config g.X n → ℝ} {S : Config g.Y n → Config g.X n}

theorem mean_perm (I : GridIsometry g φ τ U S σ f) (q : Config g.X n) (Y : g.Y) :
    g.mean φ (q ∘ f.symm) (σ Y) = g.mean φ q Y := by
  unfold Grid.mean
  rw [← Equiv.sum_comp f]
  simp only [I.weight, Function.comp_apply, Equiv.symm_apply_apply]

theorem noiseChord_perm (I : GridIsometry g φ τ U S σ f) (q : Config g.X n)
    (V : Config g.Y n) (Y : g.Y) :
    g.noiseChord φ (q ∘ f.symm) (V ∘ σ.symm) (σ Y) = g.noiseChord φ q V Y := by
  simp only [Grid.noiseChord, mean_perm I, Function.comp_apply, Equiv.symm_apply_apply]

theorem passGuard_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f)
    (cτ : PassProfile (τ / 4) (τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (r : ℕ)
    (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n) :
    g.passGuard φ cτ cm r (B.label j) (q ∘ f.symm) (V ∘ σ.symm) =
      g.passGuard φ cτ cm r j q V := by
  unfold Grid.passGuard
  rw [guardPatch_perm I B]
  congr 1
  · rw [← Equiv.prod_comp B.coarse]
    refine Finset.prod_congr rfl fun e _ => ?_
    have h := symm_ends (B.coarse_joins e)
      (fun a b => a ∈ (g.guardPatch r j).map σ.toEmbedding ∧
        b ∈ (g.guardPatch r j).map σ.toEmbedding)
      (fun _ _ => propext and_comm)
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply] at h
    refine ite_congr ?_ (fun _ => ?_) (fun _ => rfl)
    · simpa only [Finset.mem_map_equiv] using h
    · rw [chord_perm (B.coarse_joins e)]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun Y _ => ?_
    rw [Equiv.toEmbedding_apply, mean_perm I]

/-- Where the guard of a label does not vanish, the coarse chords inside its patch are
short. -/
private theorem chord_lt_of_passGuard {cτ : PassProfile (τ / 4) (τ / 2)}
    {cm : PassProfile (1 / 4) (1 / 2)} {r : ℕ} {j : g.TestLabel} {q : Config g.X n}
    {V : Config g.Y n} (h : g.passGuard φ cτ cm r j q V ≠ 0) (e : Bond g.coarse)
    (h1 : e.1 ∈ g.guardPatch r j) (h2 : e.tip ∈ g.guardPatch r j) : chord V e < τ / 2 := by
  classical
  unfold Grid.passGuard at h
  have he := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul h) e (Finset.mem_univ e)
  rw [ite_eq_left ⟨h1, h2⟩] at he
  exact lt_of_not_ge fun hge => he (cτ.zero _ hge)

/-- The centres read by a pass commute with the symmetry wherever its guard is not zero,
also for coarse configurations outside the chart. -/
theorem centre_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f) (hg : g.Legal)
    (hτ : 0 < τ) {j₀ r : ℕ} (hS : g.LocalCentres τ j₀ S) (hj : j₀ ≤ r)
    (hsize : 4 * j₀ + 2 ≤ g.coarse) {cτ : PassProfile (τ / 4) (τ / 2)}
    {cm : PassProfile (1 / 4) (1 / 2)} {j : g.TestLabel} {q : Config g.X n}
    {V : Config g.Y n} (h : g.passGuard φ cτ cm r j q V ≠ 0) (x : g.X)
    (hx : g.index x ∈ g.testEnds j) : S (V ∘ σ.symm) (f x) = S V x := by
  obtain ⟨ρ, hfix, hin, hbond⟩ := exists_square_folding (g.index x) j₀ hg.1 hsize
  have hsub : ∀ y ∈ ball (g.index x) j₀, y ∈ g.guardPatch r j := fun y hy => by
    refine Finset.mem_biUnion.mpr ⟨_, hx, ?_⟩
    rw [CompactPass.mem_ball_iff] at hy ⊢
    exact hy.trans hj
  have hW : V ∘ ρ ∈ chart τ := by
    intro e
    change ‖(V (ρ e.1) : Amb n) - V (ρ e.tip)‖ < τ
    rcases hbond e with he | he
    · simpa only [he, sub_self, norm_zero] using hτ
    · obtain ⟨e', he'⟩ := exists_joins he
      have hmem : e'.1 ∈ g.guardPatch r j ∧ e'.tip ∈ g.guardPatch r j := by
        rcases he' with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;>
          exact ⟨hsub _ (hin _), hsub _ (hin _)⟩
      have hlt := chord_lt_of_passGuard h e' hmem.1 hmem.2
      have heq : chord V e' = ‖(V (ρ e.1) : Amb n) - V (ρ e.tip)‖ := by
        rcases he' with ⟨a, b⟩ | ⟨a, b⟩
        · rw [chord, a, b]
        · rw [chord, a, b, norm_sub_rev]
      rw [← heq]
      linarith
  have hW4 : (V ∘ ρ) ∘ σ.symm ∈ chart (4 * τ) := fun e =>
    ((chart_perm B.coarse_joins τ _).mpr hW e).trans (by linarith)
  have h1 : S V x = S (V ∘ ρ) x :=
    hS.2.1 _ _ _ fun Y hY => by rw [Function.comp_apply, hfix Y hY]
  have h2 : S (V ∘ σ.symm) (f x) = S ((V ∘ ρ) ∘ σ.symm) (f x) := by
    refine hS.2.1 _ _ _ fun Y hY => ?_
    rw [I.index, ball_perm I, Finset.mem_map_equiv] at hY
    change V (σ.symm Y) = V (ρ (σ.symm Y))
    rw [hfix _ hY]
  have h3 : ((V ∘ ρ) ∘ σ.symm) ∘ σ = V ∘ ρ := by
    funext Y
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [h2, h1, ← I.centre _ hW4 x, h3]

/-- The passes of an invariant allocation are equivariant as soon as the centres which they
read are. -/
theorem pass_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f) {A : Allocation g}
    (hA : InvariantAllocation A B)
    (hJ : ∀ j x, A.J j x ≠ 0 → g.index x ∈ g.testEnds (Sum.inl j))
    (t : Tests) (b θ : ℝ) (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n)
    (hc : ∀ x, g.index x ∈ g.testEnds j → S (V ∘ σ.symm) (f x) = S V x) :
    A.pass φ t b θ (q ∘ f.symm) (V ∘ σ.symm) (S (V ∘ σ.symm)) (B.label j) =
      A.pass φ t b θ q V (S V) j := by
  have hchord (e : Bond g.coarse) : chord (V ∘ σ.symm) (B.coarse e) = chord V e :=
    chord_perm (B.coarse_joins e) V
  have hres (x : g.X) (h : S (V ∘ σ.symm) (f x) = S V x) :
      residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) (f x) = residualChord q (S V) x := by
    simp only [residualChord, Function.comp_apply, Equiv.symm_apply_apply, h]
  rcases j with j | (e | e | x) | (Y | x)
  · have hsum1 (F : ℝ → ℝ) :
        ∑ e, A.H (B.input j) e * F (chord (V ∘ σ.symm) e) =
          ∑ e, A.H j e * F (chord V e) := by
      rw [← Equiv.sum_comp B.coarse]
      simp only [hA.H, hchord]
    have hsum2 (F : ℝ → ℝ) :
        ∑ x, A.J (B.input j) x * F (residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) x) =
          ∑ x, A.J j x * F (residualChord q (S V) x) := by
      rw [← Equiv.sum_comp f]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hA.J]
      by_cases h : A.J j x = 0
      · rw [h, zero_mul, zero_mul]
      · rw [hres x (hc x (hJ j x h))]
    have hscale : g.inputScale t (B.input j) = g.inputScale t j := by
      rcases j with d | Y <;> rfl
    have hin : g.inputChord φ (q ∘ f.symm) (V ∘ σ.symm) (B.input j) =
        g.inputChord φ q V j := by
      rcases j with d | Y
      · exact chord_perm (B.fine_joins d) q
      · exact noiseChord_perm I q V Y
    change Real.exp (-b * t.ζ *
        ((∑ e, A.H (B.input j) e * t.B t.δ (chord (V ∘ σ.symm) e)) +
          (∑ x, A.J (B.input j) x *
            t.B (t.kpen * t.δ) (residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) x)) -
          t.B (g.inputScale t (B.input j) * t.δ)
            (g.inputChord φ (q ∘ f.symm) (V ∘ σ.symm) (B.input j)))) =
      Real.exp (-b * t.ζ * ((∑ e, A.H j e * t.B t.δ (chord V e)) +
        (∑ x, A.J j x * t.B (t.kpen * t.δ) (residualChord q (S V) x)) -
        t.B (g.inputScale t j * t.δ) (g.inputChord φ q V j)))
    rw [hsum1 (t.B t.δ), hsum2 (t.B (t.kpen * t.δ)), hscale, hin]
  · change Real.exp (-b * t.ζ * t.B t.δ (chord (V ∘ σ.symm) (B.coarse e)) / 4) =
      Real.exp (-b * t.ζ * t.B t.δ (chord V e) / 4)
    rw [hchord]
  · have hsum : ∑ j, A.H j (B.coarse e) = ∑ j, A.H j e := by
      rw [← Equiv.sum_comp B.input]
      simp only [hA.H]
    change Real.exp (-b * t.ζ * (θ - 1 / 4 - ∑ j, A.H j (B.coarse e)) *
        t.B t.δ (chord (V ∘ σ.symm) (B.coarse e))) =
      Real.exp (-b * t.ζ * (θ - 1 / 4 - ∑ j, A.H j e) * t.B t.δ (chord V e))
    rw [hsum, hchord]
  · have hsum : ∑ j, A.J j (f x) = ∑ j, A.J j x := by
      rw [← Equiv.sum_comp B.input]
      simp only [hA.J]
    have hx : g.index x ∈ g.testEnds (Sum.inr (Sum.inl (Sum.inr (Sum.inr x)))) :=
      Finset.mem_singleton_self _
    change Real.exp (-b * t.ζ * (1 - ∑ j, A.J j (f x)) *
        t.B (t.kpen * t.δ) (residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) (f x))) =
      Real.exp (-b * t.ζ * (1 - ∑ j, A.J j x) *
        t.B (t.kpen * t.δ) (residualChord q (S V) x))
    rw [hsum, hres x (hc x hx)]
  · change t.χ (V ∘ σ.symm) (σ Y) = t.χ V Y
    exact cutoff_perm I.coarse_dist B.coarse_joins t V Y
  · have hx : g.index x ∈ g.testEnds (Sum.inr (Sum.inr (Sum.inr x))) :=
      Finset.mem_singleton_self _
    change t.ξ (residualChord (q ∘ f.symm) (S (V ∘ σ.symm)) (f x)) =
      t.ξ (residualChord q (S V) x)
    rw [hres x (hc x hx)]

/-- The extended passes of P2:L1166 are equivariant for all configurations. -/
theorem extendedPass_perm (I : GridIsometry g φ τ U S σ f) (B : Bonds g σ f) (hg : g.Legal)
    {j₀ r : ℕ} (hS : g.LocalCentres τ j₀ S) (hj : j₀ ≤ r) (hsize : 4 * j₀ + 2 ≤ g.coarse)
    {t : Tests} (ht : t.Valid) (hτ : t.τ = τ) {A : Allocation g}
    (hA : InvariantAllocation A B)
    (hJ : ∀ j x, A.J j x ≠ 0 → g.index x ∈ g.testEnds (Sum.inl j))
    (cτ : PassProfile (t.τ / 4) (t.τ / 2)) (cm : PassProfile (1 / 4) (1 / 2)) (b θ : ℝ)
    (j : g.TestLabel) (q : Config g.X n) (V : Config g.Y n) :
    A.extendedPass φ t cτ cm r b θ S (B.label j) (q ∘ f.symm) (V ∘ σ.symm) =
      A.extendedPass φ t cτ cm r b θ S j q V := by
  subst hτ
  unfold Allocation.extendedPass
  rw [passGuard_perm I B]
  by_cases h : g.passGuard φ cτ cm r j q V = 0
  · simp only [extendPass, h, zero_mul]
  · rw [pass_perm I B hA hJ t b θ j q V fun x hx =>
      centre_perm I B hg ht.2.2.2.2.1 hS hj hsize h x hx]

end SigmaModel.HistoryObservationSymmetry
