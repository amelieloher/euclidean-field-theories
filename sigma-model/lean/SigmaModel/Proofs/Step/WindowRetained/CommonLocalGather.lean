module

public import SigmaModel.Proofs.Step.WindowRetained.CommonLocalValues
public import SigmaModel.Proofs.Step.WindowRetained.Numerator

/-! Collect local energies at any inner origin, LowWindowRetainedBound (L2040–L2048).
Adapts this repository's LowExpansion.LocalGather. -/

public section

namespace SigmaModel.WindowRetained.CommonRead

open Classical LowExpansionAux

variable {n : ℕ} {X₀ : StepData} {Y o₀ : Lattice} {B : Finset Lattice} {V : Config Lattice n}
local notation "X" => X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩
local notation "I" => X₀.shortIn n
variable (Z : (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩).free B ∅ × Fin n → ℝ)
  (D : SampleContext (X₀ := X₀) (B := B) (Y := Y) (V := V) Z)
local notation "st" => StepOn.calmState (X₀.onPlane (𝕜 := ℝ) (n := n) ⟨0,0,0⟩) B V Z
variable (h : FormalInput.PathValues (X₀.shortIn n) (readLegs X₀ Y V (B := B) Z) X₀.eps)
  (ho : wide X₀.g Periods.plane X₀.M 2 {o₀} ⊆ Periods.plane.ball X₀.M' Y)
local notation "centre" => X₀.g.blockPlace o₀

include D h ho in
theorem local_row_gather :
    (∑ e ∈ (X).edges B, endWeight (X).g (X).T (X).T' e o₀ *
      ∑ i, (X).rowFar st (.inl (i,e))) +
      (∑ a ∈ B.filter (· = o₀), (X).rowFar st (.inr a)) =
    (1/2:ℝ) * ∑' r, (I).rowWeight o₀ r • FormalInput.pathSquares I
        (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  let F := (Finset.univ : Finset (Fin 2)) ×ˢ (X).edges B
  have hY : o₀ ∈ B := D.region (ho (IntegralBase.wide_place_subset (X).g (X).T' (X).M
    (show (0:ℝ) ≤ 2 by norm_num) _ (Finset.mem_singleton_self _)))
  rw [tsum_eq_sum (s := F.disjSum B)]
  · rw [Finset.sum_disjSum,Finset.sum_product,mul_add]
    simp only [SigmaModel.FormalInput.rowWeight,Sum.elim_inl,Sum.elim_inr,smul_eq_mul]
    rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum,Finset.sum_filter]
    congr 1
    · apply Finset.sum_congr rfl
      intro e he
      have hw_eq : endWeight (I).grid (I).fine (I).coarse e o₀ =
          endWeight (X).g (X).T (X).T' e o₀ := rfl
      simp only [hw_eq]
      by_cases hw : endWeight (X).g (X).T (X).T' e o₀ = 0
      · simp [hw]
      · rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hh := (origin_fine Z D h ho e hw).1
        have heq := rowFar_read Z D h ho (.inl (i,⟨e,he⟩)) hh
        change (X).rowFar st (.inl (i,e)) = _ at heq
        rw [heq]
        ring_nf
        rfl
    · apply Finset.sum_congr rfl
      intro a ha
      split_ifs with he
      · subst a
        have hh : ExpCentreMean.PlaceWithin (X).T ((X).M/20 : ℝ) centre
            (ExpCentreMean.affinePlace X (.inr o₀)) := by
          apply ExpCentreMean.PlaceWithin.of_plane
          change placeDist centre centre ≤ _
          simp [placeDist,euclNorm]
          positivity
        have heq := rowFar_read Z D h ho (.inr ⟨o₀,ha⟩) hh
        change (X).rowFar st (.inr o₀) = _ at heq
        rw [heq]
        ring_nf
        rfl
      · simp
  · intro r hr
    have hz : (I).rowWeight o₀ r = 0 := by
      by_contra hn
      apply hr
      cases r with
      | inl r =>
        exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
          ⟨Finset.mem_univ _,(origin_fine Z D h ho r.2 hn).2⟩)
      | inr a =>
        have he : a = o₀ := by
          by_contra hne
          exact hn (by simp [SigmaModel.FormalInput.rowWeight,hne])
        exact Finset.inr_mem_disjSum.mpr (he.symm ▸ hY)
    simp [hz]

include D h ho in
theorem local_bond_gather :
    (∑ f : (X).T'.bondsIn B, coarseEndWeight (X).T' f.1 o₀ * (X).bondFar st f) +
      (∑ a : (X).T'.plaquettesIn B, cornerWeight (X).T' a.1 o₀ * (X).plaquetteFar st a) =
    (∑' f, (I).bondWeight o₀ f •
      (FormalInput.pathCross I (readLegs X₀ Y V (B := B) Z) f X₀.eps +
          FormalInput.pathDefect I (readLegs X₀ Y V (B := B) Z) f X₀.eps)) +
      ∑' r, (I).normalWeight o₀ r • FormalInput.pathNormal I
          (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  let F := (Finset.univ : Finset (Fin 2)) ×ˢ (X).T'.bondsIn B
  let P := (X).T'.plaquettesIn B
  have hb (f : RowOf Lattice) (hf : f ∉ F) : (I).bondWeight o₀ f = 0 := by
    by_contra hn
    exact hf (Finset.mem_product.mpr ⟨Finset.mem_univ _,(origin_coarse Z D h ho f.2 hn).2⟩)
  have hn (r : RowOf Lattice ⊕ Lattice) (hr : r ∉ F.disjSum P) : (I).normalWeight o₀ r = 0 := by
    by_contra hne
    apply hr
    cases r with
    | inl f =>
      exact Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_univ _,(origin_coarse Z D h ho f.2 hne).2⟩)
    | inr a => exact Finset.inr_mem_disjSum.mpr (origin_corner Z D h ho a hne).2
  rw [tsum_eq_sum (s := F) (fun f hf => by simp [hb f hf]),
    tsum_eq_sum (s := F.disjSum P) (fun r hr => by simp [hn r hr]),Finset.sum_disjSum,
    ← add_assoc,← Finset.sum_add_distrib,Finset.sum_product,Finset.sum_comm]
  congr 1
  · rw [← Finset.sum_attach ((X).T'.bondsIn B)]
    apply Finset.sum_congr rfl
    intro f _
    simp only [SigmaModel.FormalInput.normalWeight,Sum.elim_inl,
      SigmaModel.FormalInput.bondWeight,smul_eq_mul]
    rw [show (I).coarse = (X).T' from rfl]
    by_cases hw : coarseEndWeight (X).T' f o₀ = 0
    · simp [hw]
    · rw [bondFar_read Z D h ho f hw,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  · rw [← Finset.sum_attach P]
    apply Finset.sum_congr rfl
    intro a _
    simp only [SigmaModel.FormalInput.normalWeight,Sum.elim_inr,smul_eq_mul]
    rw [show (I).coarse = (X).T' from rfl]
    by_cases hw : cornerWeight (X).T' a o₀ = 0
    · simp [hw]
    · rw [plaquetteFar_read Z D h ho a hw]

include D h ho in
theorem local_area_gather :
    -(∑ x ∈ ((X).free B ∅).filter (fun x => (I).parent x = o₀),
      (X).beyond ∅ 14 ((X).T.sitePlace x) (Real.log (inner ℝ ((X).parent V x : Amb n)
        ((st).q x)))) =
      ∑' x, (I).siteWeight o₀ x • FormalInput.pathArea I (readLegs X₀ Y V (B := B) Z) x X₀.eps := by
  rw [tsum_eq_sum (s := ((X).free B ∅).filter (fun x => (I).parent x = o₀)),
    ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro x hx
    have he := (Finset.mem_filter.mp hx).2
    rw [area_read Z D h ho x he]
    simp [SigmaModel.FormalInput.siteWeight,he]
  · intro x hx
    have he : (I).parent x ≠ o₀ := fun hh =>
      hx (Finset.mem_filter.mpr ⟨origin_site Z D h ho x hh,hh⟩)
    simp [SigmaModel.FormalInput.siteWeight,he]

include D h ho in
theorem local_numerator_read (hb : 0 < X₀.b) :
    X₀.eps^2 * (X).locExp st o₀ =
      X₀.eps^2 * (∑' x, (I).siteWeight o₀ x • FormalInput.pathArea I
          (readLegs X₀ Y V (B := B) Z) x X₀.eps) -
      (∑' f, (I).bondWeight o₀ f •
        (FormalInput.pathCross I (readLegs X₀ Y V (B := B) Z) f X₀.eps +
            FormalInput.pathDefect I (readLegs X₀ Y V (B := B) Z) f X₀.eps)) -
      (∑' r, (I).normalWeight o₀ r • FormalInput.pathNormal I
          (readLegs X₀ Y V (B := B) Z) r X₀.eps) -
      (1/2:ℝ) * ∑' r, (I).rowWeight o₀ r • FormalInput.pathSquares I
        (readLegs X₀ Y V (B := B) Z) r X₀.eps := by
  have hloc : (X).locExp st o₀ =
      -X₀.b * ((∑ e ∈ (X).edges B, endWeight (X).g (X).T (X).T' e o₀ *
        ∑ i, (X).rowFar st (.inl (i,e))) +
        (∑ a ∈ B.filter (· = o₀), (X).rowFar st (.inr a)) +
        (∑ f : (X).T'.bondsIn B, coarseEndWeight (X).T' f.1 o₀ * (X).bondFar st f) +
        (∑ a : (X).T'.plaquettesIn B, cornerWeight (X).T' a.1 o₀ * (X).plaquetteFar st a)) -
      (∑ x ∈ ((X).free B ∅).filter (fun x => (I).parent x = o₀),
        (X).beyond ∅ 14 ((X).T.sitePlace x) (Real.log
          (inner ℝ ((X).parent V x : Amb n) ((st).q x)))) := by
    unfold StepOn.locExp
    simp only [StepOn.calmState]
    rw [show (I).parent = (X).T.blockOf (X).g (X).T' from rfl]
    congr 1
    · congr 1
      congr 1
      · congr 1
        congr 1
        apply Finset.sum_congr
        · ext a
          simp
        · intros
          rfl
    · apply Finset.sum_congr
      · ext a
        simp
      · intros
        rfl
  rw [hloc]
  have hmul := WindowRetained.eps_sq_mul_strength X₀ hb
  rw [mul_sub,← mul_assoc,mul_neg,hmul,neg_one_mul]
  have ha := local_area_gather Z D h ho
  have hr := local_row_gather Z D h ho
  have hc := local_bond_gather Z D h ho
  linear_combination -hr-hc + X₀.eps^2*ha

end SigmaModel.WindowRetained.CommonRead
