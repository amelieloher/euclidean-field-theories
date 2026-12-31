module

public import SigmaModel.Proofs.Exp.Region.Compulsory
public import SigmaModel.Proofs.Exp.Region.Tails

/-!
# Optional finite-range exponents for RegionFree (L1450–L1456, L1501)

The origin block anchors the finite energy terms, stationary squares and the
unassigned chart multiplier.
-/

public section

namespace SigmaModel.ExpRegion

open ExpMarginals Bg.Polymer Classical
open scoped Matrix

/-- A finite weighted sum can be restricted to the nonzero weights. -/
theorem weighted_sum_eq {I : Type} (B S : Finset I) (h : S ⊆ B) (w : I → ℝ)
    (f : B → ℝ) (g : S → ℝ) (hmem : ∀ e : B, w e.val ≠ 0 → e.val ∈ S)
    (hval : ∀ e : S, w e.val ≠ 0 → f ⟨e.val,h e.property⟩ = g e) :
    (∑ e : B, w e.val * f e) = ∑ e : S, w e.val * g e := by
  classical
  apply sum_subtype_eq B S h
  · intro e he
    have hz : w e.val = 0 := by by_contra hn; exact he (hmem e hn)
    simp [hz]
  · intro e
    by_cases hz : w e.val = 0
    · simp [hz]
    · rw [hval e hz]

namespace ReadContext

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {G G' : Type} [AddCommGroup G]
  [AddCommGroup G'] {X : StepOn 𝕜 n G G'} {B : Finset G'} {C : Finset (StepLabel G G')}
  {V : Config G' n} {q q' : Config G n} (h : ReadContext X B C V q q')

local notation "S" => supportUnion X.supp C
local notation "U" => readBlocks X C
local notation "m" => StepOn.patternOf C
local notation "sB" => (StepState.mk B m V q)
local notation "sS" => (StepState.mk S m V q')

include h

theorem bondFar_eq {a : Lattice} (ha : Core X C a) {f : EdgeOf G'}
    (hf : Close X.T a (coarsePos X f) (X.M / 32 : ℝ))
    (hb : f ∈ X.T'.bondsIn B) (hs : f ∈ X.T'.bondsIn S) :
    X.bondFar sB ⟨f,hb⟩ = X.bondFar sS ⟨f,hs⟩ := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  let A : G' → Option Lattice := fun _ => none
  have hn (i : Fin 2) : (X.quad B q V).N (.inl (i,⟨f,hb⟩)) =
      (X.quad S q' V).N (.inl (i,⟨f,hs⟩)) :=
    h.N_eq false A ha (r := .inl (i,f)) (by
      simpa only [nPos,Sum.elim_inl] using hf.mono
        (show (X.M : ℝ)/32 ≤ X.M/16 by linarith))
      (.inl (i,⟨f,hb⟩)) (.inl (i,⟨f,hs⟩)) rfl rfl
  unfold StepOn.bondFar
  dsimp only
  rw [show (X.quad B q V).U ⟨f,hb⟩ = (X.quad S q' V).U ⟨f,hs⟩ from
      h.U_eq false A ha hf hb hs (by simp),
    show (X.quad B q V).Z ⟨f,hb⟩ = (X.quad S q' V).Z ⟨f,hs⟩ from
      h.Z_eq false A ha hf hb hs]
  simp only [hn]

theorem plaquetteFar_eq {a : Lattice} (ha : Core X C a) {Y : G'}
    (hY : Close X.T a (X.g.plaquettePlace (X.T'.lift Y)) (X.M / 16 : ℝ))
    (hb : Y ∈ X.T'.plaquettesIn B) (hs : Y ∈ X.T'.plaquettesIn S) :
    X.plaquetteFar sB ⟨Y,hb⟩ = X.plaquetteFar sS ⟨Y,hs⟩ := by
  unfold StepOn.plaquetteFar
  rw [show (X.quad B q V).N (.inr ⟨Y,hb⟩) = (X.quad S q' V).N (.inr ⟨Y,hs⟩) from
    h.N_eq false (fun _ => none) ha (r := .inr Y) (by simpa [nPos] using hY)
      (.inr ⟨Y,hb⟩) (.inr ⟨Y,hs⟩) rfl rfl]

theorem locExp_eq {o : G'} {r : Fin 3}
    (hl : StepLabel.term .loc o ∅ r ∈ C) :
    X.locExp sB o = X.locExp sS o := by
  classical
  have hM := Nat.cast_nonneg (α := ℝ) X.M
  let a := X.g.blockPlace (X.T'.lift o)
  have ho : o ∈ X.place (.term .loc o ∅ r) := by simp [StepOn.place]
  have ha : Core X C a := core_of_place X hl ho
  have hoU := h.place_read hl ho
  have hoS := h.read_subset hoU
  have hoB := h.region hoS
  have h₁ : (∑ e ∈ X.edges B, endWeight X.g X.T X.T' e o *
      ∑ i, X.rowFar sB (Sum.inl (i,e))) =
      ∑ e ∈ X.edges S, endWeight X.g X.T X.T' e o * ∑ i, X.rowFar sS (Sum.inl (i,e)) := by
    calc
      _ = ∑ e ∈ X.edges S, endWeight X.g X.T X.T' e o *
          ∑ i, X.rowFar sB (Sum.inl (i,e)) := by
        symm
        apply Finset.sum_subset (edges_mono X h.region)
        intro e he hes
        have hz : endWeight X.g X.T X.T' e o = 0 := by
          by_contra hn
          exact hes (edges_mono X h.read_subset (h.edge_read ha
            ((h.end_close hn).mono (by linarith))))
        simp [hz]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hz : endWeight X.g X.T X.T' e o = 0
        · simp [hz]
        · apply congrArg (endWeight X.g X.T X.T' e o * ·)
          exact Finset.sum_congr rfl fun i _ => h.rowFar_eq ha
            (r := .inl (i,e)) ((h.end_close hz).mono (by linarith))
  have h₂ : (∑ Y ∈ B.filter (· = o), X.rowFar sB (.inr Y)) =
      ∑ Y ∈ (S).filter (· = o), X.rowFar sS (.inr Y) := by
    have he : B.filter (· = o) = (S).filter (· = o) := by
      ext Y
      by_cases he : Y = o
      · subst Y
        simp [hoB,hoS]
      · simp [he]
    apply Finset.sum_congr he
    intro Y hy
    have he := (Finset.mem_filter.mp hy).2
    subst Y
    exact h.rowFar_eq ha (r := .inr o) (self_close (X := X) _ (by positivity))
  have h₃ : (∑ f : X.T'.bondsIn B, coarseEndWeight X.T' f.val o * X.bondFar sB f) =
      ∑ f : X.T'.bondsIn S, coarseEndWeight X.T' f.val o * X.bondFar sS f := by
    refine weighted_sum_eq _ _ (coarse_edges_mono X h.region)
      (fun f => coarseEndWeight X.T' f o) (X.bondFar sB) (X.bondFar sS) ?_ ?_
    · intro f hf
      exact coarse_edges_mono X h.read_subset
        (h.coarse_edge_read ha ((h.coarse_end_close hf).mono (by linarith)))
    · intro f hf
      exact h.bondFar_eq ha (h.coarse_end_close hf) _ _
  have h₄ : (∑ Y : X.T'.plaquettesIn B, cornerWeight X.T' Y.val o * X.plaquetteFar sB Y) =
      ∑ Y : X.T'.plaquettesIn S, cornerWeight X.T' Y.val o * X.plaquetteFar sS Y := by
    refine weighted_sum_eq _ _ (plaquettes_mono X h.region)
      (fun Y => cornerWeight X.T' Y o) (X.plaquetteFar sB) (X.plaquetteFar sS) ?_ ?_
    · intro Y hY
      exact plaquettes_mono X h.read_subset
        (h.plaquette_read ha ((h.corner_weight_close hY).mono (by linarith)))
    · intro Y hY
      exact h.plaquetteFar_eq ha (h.corner_weight_close hY) _ _
  have hp (x : G) (hx : X.T.blockOf X.g X.T' x = o) : x ∈ X.sites U :=
    (sites_mem X h.grid h.coarse _ _).mpr (by simpa only [hx] using hoU)
  have h₅ : (∑ x ∈ (X.free B m).filter (fun x => X.T.blockOf X.g X.T' x = o),
      X.beyond m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent V x : Amb n) (q x)))) =
      ∑ x ∈ (X.free S m).filter (fun x => X.T.blockOf X.g X.T' x = o),
        X.beyond m 14 (X.T.sitePlace x) (Real.log (inner ℝ (X.parent V x : Amb n) (q' x))) := by
    apply Finset.sum_congr (h.free_filter_eq hp)
    intro x hx
    rw [h.localQ _ (hp x (Finset.mem_filter.mp hx).2)]
  unfold StepOn.locExp
  dsimp only
  rw [h₁,h₂,h₃,h₄,h₅]

end ReadContext
end SigmaModel.ExpRegion

