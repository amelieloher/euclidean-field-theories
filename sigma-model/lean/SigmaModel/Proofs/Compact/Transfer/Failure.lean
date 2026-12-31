module

public import SigmaModel.Statements.Compact.Tests
public import SigmaModel.Proofs.Compact.Transfer.LocalResidual
public import SigmaModel.Proofs.Compact.Transfer.Penalty

/-! CompactFailureTrigger, P2:L1471–1475. -/

public section

namespace SigmaModel
open Compact CompactTransfer

namespace CompactTransfer

private theorem input_patch_H {g : Grid} (A : Allocation g) (j₀ r : ℕ)
    (a : g.InputChord) (e : Bond g.coarse) (he : A.H a e ≠ 0) :
    e.1 ∈ g.testPatch A j₀ r (.inl a) ∧ e.tip ∈ g.testPatch A j₀ r (.inl a) := by
  classical
  constructor
  · simp only [Grid.testPatch, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨e,he,Or.inl rfl⟩
  · simp only [Grid.testPatch, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inl ⟨e,he,Or.inr rfl⟩

private theorem input_patch_b {g : Grid} (A : Allocation g) (j₀ r : ℕ)
    (a : g.InputChord) (x : g.X) (hx : A.b a x ≠ 0) :
    ball (g.index x) j₀ ⊆ g.testPatch A j₀ r (.inl a) := by
  classical
  intro Y hY
  simp only [Grid.testPatch, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Or.inr ⟨x,hx,hY⟩

private theorem bond_mem_cutoff_ball {R : ℕ} [NeZero R] (x : Site R R) (e : Bond R)
    (r : ℕ) (h : bondDistance x e ≤ r) :
    e.1 ∈ ball x (r + 1) ∧ e.tip ∈ ball x (r + 1) := by
  have ht : siteDist e.1 e.tip ≤ 1 := Bg.PathGeometry.dist_step_le e
  have h₁ := Bg.PathGeometry.dist_triangle x e.1 e.tip
  have h₂ := Bg.PathGeometry.dist_triangle x e.tip e.1
  rw [Bg.PathGeometry.dist_comm e.tip e.1] at h₂
  unfold bondDistance at h
  constructor
  · apply (ball_iff _ _ _).mpr
    exact (maxDist_le_dist x e.1).trans (by omega)
  · apply (ball_iff _ _ _).mpr
    exact (maxDist_le_dist x e.tip).trans (by omega)

private theorem cutoff_one {n R : ℕ} [NeZero R] (d : Tests)
    (V : Config (Site R R) n) (x : Site R R)
    (h : ∀ e : Bond R, bondDistance x e ≤ d.rcut → chord V e ≤ d.ε) :
    d.χ V x = 1 := by
  have hzero : d.Ezero V x = 0 := by
    unfold Tests.Ezero
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · rw [d.chordCut.one _ (h e he)]
      ring
    · rfl
  unfold Tests.χ
  rw [hzero, zero_div, d.cut.one 0 (by norm_num)]

private theorem wall_one (d : Tests) (hσ : 0 < d.σ)
    (hw : ∀ u ≤ d.σ ^ 2 / 2, d.wall u = 0)
    {t : ℝ} (ht : 0 ≤ t) (htσ : t < d.σ) : d.ξ t = 1 := by
  have hflat : t ^ 2 / 2 ≤ d.σ ^ 2 / 2 := by nlinarith
  have hcap : t ^ 2 / 2 < 2 * d.σ ^ 2 := by nlinarith
  simp [Tests.ξ, hcap, hw _ hflat]

private theorem input_penalty_zero {g : Grid} {n : ℕ} {φ : ℝ → ℝ}
    (d : Tests) (j₀ : ℕ) (A : Allocation g) (q : Config g.X n) (V : Config g.Y n)
    (a : g.InputChord)
    (hb₁ : ∀ e x, A.b (.inl e) x ≠ 0 ↔ x = e.1 ∨ x = e.tip)
    (hb₂ : ∀ Y x, A.b (.inr Y) x ≠ 0 ↔ g.Q φ Y x ≠ 0)
    (hm : ∀ Y, 1 / 2 < ‖g.mean φ q Y‖)
    (hf : ∀ e : Bond g.fine, g.index e.1 ∈ g.testPatch A j₀ d.rcut (.inl a) →
      chord q e ≤ 2 * d.δ)
    (hn : ∀ Y, Y ∈ g.testPatch A j₀ d.rcut (.inl a) →
      g.noiseChord φ q V Y ≤ 2 * d.δ)
    (hδ : 0 < d.δ) (hh : 0 < d.h)
    (h₁ : 2 * d.δ ≤ Real.sqrt (2 * d.δ))
    (h₂ : 2 * d.δ ≤ Real.sqrt (2 * d.h * d.δ)) :
    d.B (g.inputScale d a * d.δ) (g.inputChord φ q V a) = 0 := by
  cases a with
  | inl e =>
    have hmem := input_patch_b A j₀ d.rcut (.inl e) e.1 ((hb₁ e e.1).mpr (Or.inl rfl))
    have hx : g.index e.1 ∈ ball (g.index e.1) j₀ := (ball_iff _ _ _).mpr (by simp [siteMaxDist])
    simp only [Grid.inputScale, Grid.inputChord, one_mul]
    exact d.penalty_zero hδ (norm_nonneg _) ((hf e (hmem hx)).trans h₁)
  | inr Y =>
    have hsum := Q_sum_of_mean_ne_zero g φ q Y (by
      intro he
      have h := hm Y
      rw [he, norm_zero] at h
      linarith)
    have h : ∃ x, g.Q φ Y x ≠ 0 := by
      by_contra hc
      push Not at hc
      simp [hc] at hsum
    obtain ⟨x,hx⟩ := h
    have hmem := input_patch_b A j₀ d.rcut (.inr Y) x ((hb₂ Y x).mpr hx)
    have hi := Q_support g φ Y x hx
    have hx' : Y ∈ ball (g.index x) j₀ := (ball_iff _ _ _).mpr (by simp [hi,siteMaxDist])
    simp only [Grid.inputScale, Grid.inputChord]
    apply d.penalty_zero (mul_pos hh hδ) (norm_nonneg _)
    have hh' := (hn Y (hmem hx')).trans h₂
    simpa [Grid.noiseChord, mul_assoc] using hh'

private theorem pass_one {g : Grid} {n : ℕ} {φ : ℝ → ℝ} (d : Tests)
    (A : Allocation g) (j₀ : ℕ) (q S : Config g.X n) (V : Config g.Y n)
    (b θ : ℝ) (j : g.TestLabel)
    (hJ : ∀ a x, A.J a x ≠ 0 → A.b a x ≠ 0)
    (hinput : ∀ a, j = .inl a →
      d.B (g.inputScale d a * d.δ) (g.inputChord φ q V a) = 0)
    (hbond : ∀ e : Bond g.coarse,
      e.1 ∈ g.testPatch A j₀ d.rcut j → e.tip ∈ g.testPatch A j₀ d.rcut j →
      d.B d.δ (chord V e) = 0)
    (hres : ∀ x, ball (g.index x) j₀ ⊆ g.testPatch A j₀ d.rcut j →
      d.B (d.kpen * d.δ) (residualChord q S x) = 0)
    (hwall : ∀ x, ball (g.index x) j₀ ⊆ g.testPatch A j₀ d.rcut j →
      d.ξ (residualChord q S x) = 1)
    (hcut : ∀ Y, ball Y (d.rcut + 1) ⊆ g.testPatch A j₀ d.rcut j → d.χ V Y = 1) :
    A.pass φ d b θ q V S j = 1 := by
  classical
  match j with
  | .inl a =>
    have hsumH : ∑ e, A.H a e * d.B d.δ (chord V e) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      by_cases he : A.H a e = 0
      · simp [he]
      · obtain ⟨h₁,h₂⟩ := input_patch_H A j₀ d.rcut a e he
        simp [hbond e h₁ h₂]
    have hsumJ : ∑ x, A.J a x * d.B (d.kpen * d.δ) (residualChord q S x) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : A.J a x = 0
      · simp [hx]
      · simp [hres x (input_patch_b A j₀ d.rcut a x (hJ a x hx))]
    simp [Allocation.pass, hsumH, hsumJ, hinput a rfl]
  | .inr (.inl (.inl e)) =>
    have h := hbond e (by simp [Grid.testPatch]) (by simp [Grid.testPatch])
    simp [Allocation.pass, h]
  | .inr (.inl (.inr (.inl e))) =>
    have h := hbond e (by simp [Grid.testPatch]) (by simp [Grid.testPatch])
    simp [Allocation.pass, h]
  | .inr (.inl (.inr (.inr x))) =>
    have h := hres x (by simp [Grid.testPatch])
    simp [Allocation.pass, h]
  | .inr (.inr (.inl Y)) => exact hcut Y (by simp [Grid.testPatch])
  | .inr (.inr (.inr x)) => exact hwall x (by simp [Grid.testPatch])

end CompactTransfer

theorem CompactFailureTrigger.proof : CompactFailureTrigger.Stmt := by
  intro n hn φ hφ c C hc hC L hL D η hD hη
  obtain ⟨F,hF,hres⟩ := local_residual_bound hc hC hD hη L
  let K₀ := 2 * (17 * ((L : ℝ) + 1) + 2)
  let A₀ := F + K₀ + 2
  have hK₀ : 0 < K₀ := by positivity
  have hA₀ : 0 < A₀ := by positivity
  refine ⟨A₀, hA₀, ?_⟩
  intro d hd hsmall hsmall' g j₀ K hg hgL hj hP hs S hS hclose A hA hJ hb₁ hb₂
    q V hV hm b θ j hb hθ₁ hθ₂ patch near hf hn'
  obtain ⟨hh,hk,_,_,hτ,hτ1,hν,_,_,_,hσ,hε,_,hδ,_,_,_,hw,_⟩ := hd
  have hA2 : 2 ≤ A₀ := by dsimp [A₀]; linarith
  have hAF : F ≤ A₀ := by dsimp [A₀]; linarith
  have hAK : K₀ ≤ A₀ := by dsimp [A₀]; linarith
  have hτsmall : A₀ * d.δ < d.τ := (lt_min_iff.mp hsmall).1
  have hεsmall : A₀ * d.δ < d.ε := (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1
  have hσsmall : A₀ * d.δ < d.σ :=
    (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hsmall).2).2).2
  have hflat₁ := (lt_min_iff.mp hsmall').1
  have hflat₂ := (lt_min_iff.mp (lt_min_iff.mp hsmall').2).1
  have hflat₃ := (lt_min_iff.mp (lt_min_iff.mp hsmall').2).2
  have hδsmall : d.δ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hA2 hδ.le]
  have hδ₂ : 2 * d.δ ≤ A₀ * d.δ := mul_le_mul_of_nonneg_right hA2 hδ.le
  have hhm : ∀ Y, 1 / 2 < ‖g.mean φ q Y‖ := fun Y => by linarith [hm Y]
  have hself (Y : g.Y) (hY : Y ∈ patch) : near Y := ⟨Y,hY,by simp [siteDist]⟩
  obtain ⟨hfine,hcoarse⟩ := fine_to_coarse hg hφ q V (2 * d.δ) (by positivity) near hhm
    (fun e h => (hf e h).le) (fun Y h => (hn' Y h).le)
  rw [hgL] at hfine hcoarse
  have hr : ∀ x, ball (g.index x) j₀ ⊆ patch → residualChord q (S V) x ≤ A₀ * d.δ :=
    fun x hx => (hres g φ K hg hgL hP hs n j₀ d.τ d.δ hτ hτ1 hδ hδsmall
      (by omega) S hS hclose q V hV patch hfine hcoarse x hx).trans
        (mul_le_mul_of_nonneg_right hAF hδ.le)
  have hc' (e : Bond g.coarse) (h₁ : e.1 ∈ patch) (h₂ : e.tip ∈ patch) :
      chord V e ≤ A₀ * d.δ := by
    have h := hcoarse e (hself _ h₁) (hself _ h₂)
    exact h.trans (by dsimp [K₀] at hAK; nlinarith [mul_le_mul_of_nonneg_right hAK hδ.le])
  apply pass_one d A j₀ q (S V) V b θ j hJ
  · intro a ha
    subst j
    apply input_penalty_zero d j₀ A q V a hb₁ hb₂ hhm
    · intro e he
      exact (hf e (Or.inl (hself _ he))).le
    · intro Y hY
      exact (hn' Y (hself _ hY)).le
    · exact hδ
    · exact hh
    · exact hδ₂.trans hflat₁.le
    · exact hδ₂.trans hflat₃.le
  · intro e h₁ h₂
    exact d.penalty_zero hδ (norm_nonneg _) ((hc' e h₁ h₂).trans hflat₁.le)
  · intro x hx
    apply d.penalty_zero (mul_pos hk hδ) (norm_nonneg _)
    exact (hr x hx).trans (by simpa [mul_assoc] using hflat₂.le)
  · intro x hx
    exact wall_one d hσ hw (norm_nonneg _) ((hr x hx).trans_lt hσsmall)
  · intro Y hY
    apply cutoff_one d V Y
    intro e he
    obtain ⟨he₁,he₂⟩ := bond_mem_cutoff_ball Y e d.rcut he
    exact (hc' e (hY he₁) (hY he₂)).trans hεsmall.le

end SigmaModel
