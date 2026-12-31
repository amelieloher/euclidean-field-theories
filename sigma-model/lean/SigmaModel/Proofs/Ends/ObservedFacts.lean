module

public import SigmaModel.Proofs.Ends.Terminal
public import SigmaModel.Proofs.Compact.LocalCentres.RefOrientation
public import SigmaModel.Proofs.Compact.MinimumMatch.GridGeometry
public import SigmaModel.Proofs.Compact.PassExtension.Geometry
public import SigmaModel.Statements.Moves.ObservationAssembly

/-!
# p.cpt.moves (n=3, observation stage, P2:L1684–1754)
One candidate and one label.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Replace

namespace SigmaModel

noncomputable section

open Bg.PathGeometry Replace.Compare

theorem ends_ball_sub {R : ℕ} [NeZero R] {o : Site R R} {r s : ℕ} (h : r ≤ s) : ball o r ⊆ ball o
  s :=
  Replace.Compare.ball_mono h

theorem candidate_mono {X Y : Type*} [Fintype X] [Fintype Y] {M n : ℕ} [NeZero M]
    {block : X → Site M M} {obs : Y → Site M M} {j : MoveRule X Y (Site M M) block obs n}
    {B B' : ℝ} {y : Site M M} {k k' D D' : ℕ} (hB : 1 ≤ B) (hBB : B ≤ B') (hk : k ≤ k')
    (hD : D ≤ D') (h : j.IsCandidate B y k D) : j.IsCandidate B' y k' D' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5.mono (by linarith) hBB, weightBounds_one_mono le_rfl hB hBB h6, h7,
    h8.trans (ends_ball_sub hk), h9.trans (ends_ball_sub hD)⟩

theorem certificate_mono {R n : ℕ} [NeZero R] {d : Tests} {U : Config (Site R R) n → ℝ}
    {k D : ℕ} {c c' : ℝ} (hc : c' ≤ c) {y : Site R R} {q q' : Config (Site R R) n}
    (h : SpinCertificate d U k D c y q q') : SpinCertificate d U k D c' y q q' := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := h
  exact ⟨r, h1, h2, h3, h4.trans (by linarith), h5⟩

/-- Everything which the smoothed tests give for the rule of one square. -/
theorem squareRule_facts {N M : ℕ} [NeZero N] [NeZero M] {Y : Type*} [Fintype Y]
    {block : Site N N → Site M M} {obs : Y → Site M M} {d : Tests} (hd : d.Valid)
    {U : Config (Site N N) 3 → ℝ} {Cw dstar : ℝ} {Bw : ℕ → ℝ} {kf D₁ Dsw : ℕ}
    {w : Bool → Site N N → ℕ → Config (Site N N ⊕ Site N N) 3 → ℝ}
    (hw : ReplacementWeights d U Cw dstar Bw kf D₁ Dsw w) {high : Bool} {y : Site N N} {t : ℕ}
    (ht : t ≤ kf) {j : MoveRule (Site N N) Y (Site M M) block obs 3} {B₁ : ℝ}
    (hj : j.SquareRule (w high y t) y t B₁ kf D₁) :
    (∀ r mark, (r, mark) ∈ j.support → (r.1 ∈ chart d.τ ∨ (j.map mark r).1 ∈ chart d.τ) →
      r.1 ∈ chart d.τ ∧ (j.map mark r).1 ∈ chart d.τ ∧
        spinEnergy d U (j.map mark r).1 - spinEnergy d U r.1 ≤ -(d.δ ^ 20 / 4)) ∧
    j.ChordMargin d.τ ∧ j.SpinMoves d U kf Dsw (d.δ ^ 20 / 4) false := by
  have hτ : 0 < d.τ := hd.2.2.2.2.1
  have hsupp : ∀ r mark, (r, mark) ∈ j.support →
      (∀ z ∉ ball y t, r.1 z = (j.map mark r).1 z) ∧
      (∀ f : Bond N, f.1 ∈ ball y t ∨ f.tip ∈ ball y t →
        chord r.1 f ≤ 3 * d.τ / 32 ∧ chord (j.map mark r).1 f ≤ 3 * d.τ / 32) ∧
      (r.1 ∈ chart d.τ → SpinCertificate d U kf Dsw (d.δ ^ 20 / 4) y r.1 (j.map mark r).1) := by
    intro r mark hm
    have h1 : ∀ z ∉ ball y t, r.1 z = (j.map mark r).1 z :=
      fun z hz => (hj.2.2.1 r mark z hz).symm
    exact ⟨h1, (hw high y t ht).2.2 _ _ (hj.2.2.2 r mark hm) h1⟩
  have hsame : ∀ {r r' : Config (Site N N) 3}, (∀ z ∉ ball y t, r z = r' z) →
      ∀ f : Bond N, ¬(f.1 ∈ ball y t ∨ f.tip ∈ ball y t) → r f.1 = r' f.1 ∧ r f.tip = r' f.tip := by
    intro r r' h f hf
    push Not at hf
    exact ⟨h _ hf.1, h _ hf.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r mark hm hor
    obtain ⟨h1, h2, h3⟩ := hsupp r mark hm
    have hch : ∀ f : Bond N, chord r.1 f < d.τ ∧ chord (j.map mark r).1 f < d.τ := by
      intro f
      by_cases hf : f.1 ∈ ball y t ∨ f.tip ∈ ball y t
      · have := h2 f hf
        constructor <;> linarith
      · have hs := hsame h1 f hf
        have hc : chord r.1 f = chord (j.map mark r).1 f := by simp only [chord, hs.1, hs.2]
        rcases hor with h | h
        · exact ⟨h f, hc ▸ h f⟩
        · exact ⟨hc ▸ h f, h f⟩
    have hq : r.1 ∈ chart d.τ := fun f => (hch f).1
    obtain ⟨_, _, _, _, h4, _⟩ := h3 hq
    exact ⟨hq, fun f => (hch f).2, h4⟩
  · intro r mark hm f
    obtain ⟨h1, h2, _⟩ := hsupp r mark hm
    by_cases hf : f.1 ∈ ball y t ∨ f.tip ∈ ball y t
    · have := h2 f hf
      exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl (hsame h1 f hf)
  · intro r mark hm hq _
    exact ⟨y, hj.1.2.2.2.2.2.2.1, (hsupp r mark hm).2.2 hq, by simp⟩

/-- The clauses of a label which do not concern energies, for a mixture of candidates near its
patch. -/
theorem mixture_label {g : Grid} (hg : g.Legal) {I : Type} [Fintype I] [Nonempty I]
    {s : I → MoveRule g.X g.Y g.Y g.index id 3} {yc : I → g.Y} {A : Finset g.Y} {c : g.Y}
    {k₀ ρ ρ₂ kf D₁ k D rc : ℕ} {B₁ B b : ℝ} (hA : A ⊆ ball c k₀) (hc : c ∈ A)
    (hy : ∀ i, yc i ∈ neighbourhood A ρ) (hs : ∀ i, (s i).IsCandidate B₁ (yc i) kf D₁)
    (hB₁ : 1 ≤ B₁) (hB : B₁ ≤ B) (hb : 1 ≤ b)
    (hρ₂ : ρ + 2 * D₁ + 2 * kf + 4 * (rc + 1) + 2 * k₀ ≤ ρ₂) (hk : 2 * k₀ + ρ + 2 * kf ≤ k)
    (hD : 2 * k₀ + ρ₂ ≤ D) :
    let j := MoveRule.mixture c (neighbourhood A ρ₂) s
    j.IsSelector ∧ j.Local ∧ j.BlockMaps ∧ j.RotationEquivariant ∧
      j.SmoothMaps B ∧ j.WeightBounds b B ∧ j.moving.Nonempty ∧
      j.moving ⊆ ball c k ∧ j.patch ⊆ ball c D ∧ A ⊆ j.patch ∧ ball c k₀ ⊆ j.patch ∧
      (∀ x : g.X, ((ball x (rc + 1)).image g.index ∩ j.moving).Nonempty →
        (ball x (rc + 1)).image g.index ⊆ j.patch) ∧ ∀ Y ∈ j.moving, Y ∈ j.patch := by
  intro j
  have hAball : ∀ {x : g.Y} {t : ℕ}, x ∈ neighbourhood A t → siteDist c x ≤ 2 * k₀ + t := by
    intro x t hx
    obtain ⟨y, hy, hdist⟩ := mem_nbhd.mp hx
    rw [Bg.PathGeometry.dist_comm] at hdist
    have h1 := siteDist_of_mem_ball (hA hy)
    have := dist_triangle c y x
    omega
  have hmov : ∀ {x}, x ∈ j.moving → ∃ y ∈ neighbourhood A ρ, siteDist y x ≤ 2 * kf := by
    intro x hx
    obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
    exact ⟨yc i, hy i, siteDist_of_mem_ball ((hs i).2.2.2.2.2.2.2.1 hx)⟩
  refine ⟨mixture_isSelector fun i => (hs i).1, mixture_local (fun i => (hs i).2.1) ?_,
    mixture_blockMaps fun i => (hs i).2.2.1, mixture_equivariant fun i => (hs i).2.2.2.1,
    (mixture_smoothMaps fun i => (hs i).2.2.2.2.1).mono (by linarith) hB,
    weightBounds_one_mono hb hB₁ hB (mixture_weightBounds (fun i => (hs i).1)
      fun i => (hs i).2.2.2.2.2.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    have h1 := siteDist_of_mem_ball ((hs i).2.2.2.2.2.2.2.2 hx)
    rw [Bg.PathGeometry.dist_comm] at h1
    exact nbhd_mono (by omega) (nbhd_of_dist (hy i) h1)
  · obtain ⟨i⟩ := (inferInstance : Nonempty I)
    exact ⟨yc i, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (hs i).2.2.2.2.2.2.1⟩⟩
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hmov hx
    have := hAball hy
    have := dist_triangle c y x
    exact mem_ball_of_siteDist (by omega)
  · intro x hx
    exact mem_ball_of_siteDist ((hAball hx).trans hD)
  · intro x hx
    exact mem_nbhd.mpr ⟨x, hx, by rw [(dist_zero_iff _ _).mpr rfl]; omega⟩
  · intro x hx
    have := siteDist_of_mem_ball hx
    rw [Bg.PathGeometry.dist_comm] at this
    exact mem_nbhd.mpr ⟨c, hc, by omega⟩
  · rintro z ⟨u, hu⟩ x hx
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hu1
    obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hdist⟩ := hmov hu2
    have h1 := siteDist_of_mem_ball hz₁
    have h2 := siteDist_of_mem_ball hz₂
    have h3 := dist_triangle z₂ z z₁
    have h4 := CompactMinimumComparison.index_dist_le g hg z₂ z₁
    have h5 := dist_triangle (g.index z₂) (g.index z₁) y
    rw [Bg.PathGeometry.dist_comm z₂ z] at h3
    rw [Bg.PathGeometry.dist_comm (g.index z₁) y] at h5
    exact nbhd_mono (by omega) (nbhd_of_dist hy (t := siteDist (g.index z₂) y) le_rfl)
  · intro x hx
    obtain ⟨y, hy, hdist⟩ := hmov hx
    rw [Bg.PathGeometry.dist_comm] at hdist
    exact nbhd_mono (by omega) (nbhd_of_dist hy hdist)

theorem chord_le_of_ecut {R n : ℕ} [NeZero R] {d : Tests} (hd : d.Valid)
    {q : Config (Site R R) n} (hq : Ecut d.rate q ≤ 6 * d.T) (e : Bond R) :
    chord q e ≤ (8 * d.T) ^ (1 / p) := by
  have hT : 0 < d.T := hd.2.2.2.2.2.2.2.1
  have hp0 : (0:ℝ) < p := by norm_num [p]
  have hdist : bondDistance e.1 e = 0 := by simp [bondDistance, siteDist]
  have h1 : chord q e ^ p ≤ weightedEnergy d.rate q e.1 := by
    unfold weightedEnergy
    have h := Finset.single_le_sum
      (f := fun f : Bond R => Real.exp (-d.rate * bondDistance e.1 f) * chord q f ^ p)
      (fun f _ => mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Finset.mem_univ e)
    simpa [hdist] using h
  have h2 : weightedEnergy d.rate q e.1 ≤ Ecut d.rate q :=
    le_ciSup (Finite.bddAbove_range _) e.1
  calc chord q e = (chord q e ^ p) ^ (1/p) := by
        rw [one_div]
        exact (Real.rpow_rpow_inv (show 0 ≤ chord q e from norm_nonneg _) hp0.ne').symm
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
        (h1.trans (h2.trans (by linarith))) (by positivity)

/-- Labels with centre in a given set. -/
theorem label_card {g : Grid} (hg : g.Legal) (S : Finset g.Y) :
    (Finset.univ.filter fun j : g.TestLabel => g.testCentre j ∈ S).card ≤
      (4 * (g.L + 1) ^ 2 + 6) * S.card := by
  classical
  refine Finset.card_le_mul_card_image_of_maps_to (f := g.testCentre)
    (fun j hj => (Finset.mem_filter.mp hj).2) _ fun Y _ => ?_
  have hblock : Fintype.card {x : g.X // g.index x = Y} ≤ (g.L + 1) ^ 2 := by
    rw [Fintype.card_subtype]
    exact CompactMinimumComparison.block_card_bound g hg Y
  have hfine : Fintype.card {e : Bond g.fine // g.index e.1 = Y} ≤ 2 * (g.L + 1) ^ 2 := by
    let f : {e : Bond g.fine // g.index e.1 = Y} → {x : g.X // g.index x = Y} × Fin 2 :=
      fun e => (⟨e.1.1, e.2⟩, e.1.2)
    have hf : Function.Injective f := by
      rintro ⟨⟨x, i⟩, h⟩ ⟨⟨x', i'⟩, h'⟩ he
      simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at he
      simp [he.1, he.2]
    have := Fintype.card_le_of_injective f hf
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    omega
  have hcoarse : Fintype.card {e : Bond g.coarse // e.1 = Y} ≤ 2 := by
    let f : {e : Bond g.coarse // e.1 = Y} → Fin 2 := fun e => e.1.2
    have hf : Function.Injective f := by
      rintro ⟨⟨x, i⟩, h⟩ ⟨⟨x', i'⟩, h'⟩ he
      simp only [f] at he h h'
      subst h h' he
      rfl
    simpa using Fintype.card_le_of_injective f hf
  have hone : Fintype.card {Z : g.Y // Z = Y} = 1 := Fintype.card_subtype_eq Y
  have hle : ((Finset.univ.filter fun j : g.TestLabel => g.testCentre j ∈ S).filter
      fun j => g.testCentre j = Y).card ≤ Fintype.card {j : g.TestLabel // g.testCentre j = Y} := by
    rw [Fintype.card_subtype]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  refine hle.trans ?_
  rw [← Nat.card_eq_fintype_card] at hblock hfine hcoarse hone ⊢
  let P : (g.InputChord ⊕ (Bond g.coarse ⊕ Bond g.coarse ⊕ g.X) ⊕ (g.Y ⊕ g.X)) → Prop :=
    fun j => g.testCentre j = Y
  change Nat.card {j // P j} ≤ _
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSum (α := Bond g.fine) (β := g.Y)), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeSum (α := Bond g.coarse ⊕ Bond g.coarse ⊕ g.X)),
    Nat.card_sum, Nat.card_congr (Equiv.subtypeSum (α := Bond g.coarse)),
    Nat.card_sum, Nat.card_congr (Equiv.subtypeSum (α := Bond g.coarse) (β := g.X)),
    Nat.card_sum, Nat.card_congr (Equiv.subtypeSum (α := g.Y) (β := g.X)),
    Nat.card_sum]
  change Nat.card {e : Bond g.fine // g.index e.1 = Y} + Nat.card {Z : g.Y // Z = Y} +
    (Nat.card {e : Bond g.coarse // e.1 = Y} + (Nat.card {e : Bond g.coarse // e.1 = Y} +
      Nat.card {x : g.X // g.index x = Y}) + (Nat.card {Z : g.Y // Z = Y} +
      Nat.card {x : g.X // g.index x = Y})) ≤ _
  omega

end
end SigmaModel
