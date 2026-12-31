module

public import SigmaModel.Statements.Obs.Loads
import SigmaModel.Proofs.Obs.Loads.Walk

/-!
# SmallSupport (L1047, L1055–L1056)

Shortest lifts from the first site of a load witness give an integer-centred ball.
On a connected small lift, any second small lift has constant period displacement.
-/

public section

namespace SigmaModel

open ObsLoads
open scoped Classical

private theorem euclNorm_sub_le (x y : Lattice) :
    euclNorm (x - y) ≤ euclNorm x + euclNorm y := by
  simpa only [sub_eq_add_neg, euclNorm_neg] using euclNorm_add_le x (-y)

private theorem small_diameter {w : ℝ} {Q : Finset Lattice} (hQ : IsSmallSet w Q)
    {x y : Lattice} (hx : x ∈ Q) (hy : y ∈ Q) : euclNorm (x - y) ≤ w / 2 := by
  obtain ⟨c, hc⟩ := hQ
  have h := euclNorm_sub_le (x - c) (y - c)
  rw [show x - c - (y - c) = x - y by abel] at h
  linarith [hc x hx, hc y hy]

variable {G : Type} [AddCommGroup G] {T : Periods G}

private theorem injective_on_small {w : ℝ} (hT : T.Long w) (hw : 4 ≤ w)
    {Q : Finset Lattice} (hQ : IsSmallSet w Q) : Set.InjOn T.proj (Q : Set Lattice) := by
  intro x hx y hy he
  by_contra hne
  have hlong := hT (x - y) (sub_ne_zero.mpr hne) (by rw [map_sub, he, sub_self])
  linarith [small_diameter hQ hx hy]

private theorem small_image_of_load {M : ℕ} (hM : 1 ≤ M) (P : Finset G) {w : ℝ}
    (hw : 16 * M * T.load M P ≤ w) :
    ∃ Q : Finset Lattice, IsSmallSet w Q ∧ Q.image T.proj = P := by
  classical
  obtain ⟨hh, c, hc, hP⟩ := load_eligible (T := T) hM P
  choose z hz hn using graphDist_witness T (c 0)
  let q x := T.lift (c 0) + z x
  have hq x : T.proj (q x) = x := by
    simp only [q, map_add, T.proj_lift, hz]
    abel
  refine ⟨P.image q, ⟨T.lift (c 0), ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i, hi, hxi⟩ := hP x hx
    have hdist := graphDist_triangle T (c 0) (c i) x
    rw [graphDist_symm T (c i) x] at hdist
    have hroute : T.graphDist (c 0) (c i) ≤ i := by
      simpa using graphDist_along T hc 0 i
    have hd : T.graphDist (c 0) x ≤ M * T.load M P + M := by omega
    have hd' : (T.graphDist (c 0) x : ℝ) ≤ M * T.load M P + M := by exact_mod_cast hd
    have hn' := euclNorm_le_stepNorm (z x)
    rw [hn] at hn'
    have hh' : (1 : ℝ) ≤ T.load M P := by exact_mod_cast hh
    have hm' : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    simp only [q, add_sub_cancel_left]
    nlinarith [mul_nonneg hm' (sub_nonneg.mpr hh')]
  · rw [Finset.image_image]
    have hcomp : (T.proj : Lattice → G) ∘ q = id := funext hq
    rw [hcomp]
    simp

private theorem adj_euclNorm_le {a b : Lattice} (h : Periods.plane.Adj a b) :
    euclNorm (b - a) ≤ 1 := by
  obtain ⟨μ, h | h⟩ := h
  · change b = a + unitStep μ at h
    rw [h, add_sub_cancel_left]
    exact (euclNorm_le_stepNorm _).trans (by rw [stepNorm_unit, Nat.cast_one])
  · change a = b + unitStep μ at h
    rw [h, show b - (b + unitStep μ) = -unitStep μ by abel, euclNorm_neg]
    exact (euclNorm_le_stepNorm _).trans (by rw [stepNorm_unit, Nat.cast_one])

private theorem small_translation_step {w : ℝ} (hT : T.Long w) (hw : 4 ≤ w)
    {Q' : Finset Lattice} (hQ' : IsSmallSet w Q') {a b z y : Lattice}
    (ha : a + z ∈ Q') (hb : y ∈ Q') (hadj : Periods.plane.Adj a b)
    (hz : T.proj z = 0) (hy : T.proj y = T.proj b) : b + z = y := by
  by_contra hne
  have hproj : T.proj ((b + z) - y) = 0 := by simp [hz, hy]
  have hp := hT ((b + z) - y) (sub_ne_zero.mpr hne) hproj
  rw [show (b + z) - y = (b - a) + ((a + z) - y) by abel] at hp
  have hnorm := euclNorm_add_le (b - a) ((a + z) - y)
  linarith [adj_euclNorm_le hadj, small_diameter hQ' ha hb]

private theorem small_translation {w : ℝ} (hT : T.Long w) (hw : 4 ≤ w)
    {Q Q' : Finset Lattice} (hQ' : IsSmallSet w Q') (hc : Periods.plane.Connected Q)
    (he : Q.image T.proj = Q'.image T.proj) :
    ∃ z, T.proj z = 0 ∧ Q' = Q.image (· + z) := by
  classical
  obtain rfl | ⟨x, hx⟩ := Q.eq_empty_or_nonempty
  · have hImage : Q'.image T.proj = ∅ := by simpa using he.symm
    have hEmpty : Q' = ∅ := Finset.image_eq_empty.mp hImage
    exact ⟨0, map_zero _, by simp [hEmpty]⟩
  have match_site (a : Lattice) (ha : a ∈ Q) : ∃ y ∈ Q', T.proj y = T.proj a := by
    apply Finset.mem_image.mp
    rw [← he]
    exact Finset.mem_image_of_mem _ ha
  obtain ⟨y, hy, hxy⟩ := match_site x hx
  let z := y - x
  have hz : T.proj z = 0 := by simp [z, hxy]
  have hmem {b : Lattice}
      (hp : Relation.ReflTransGen (fun a b => b ∈ Q ∧ Periods.plane.Adj a b) x b) :
      b + z ∈ Q' := by
    induction hp with
    | refl => simpa [z] using hy
    | tail _ hstep ih =>
      obtain ⟨v, hv, hvb⟩ := match_site _ hstep.1
      rwa [small_translation_step hT hw hQ' ih hv hstep.2 hz hvb]
  have hsub : Q.image (· + z) ⊆ Q' := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact hmem (hc x hx b hb)
  refine ⟨z, hz, Finset.Subset.antisymm (fun a ha => ?_) hsub⟩
  have ha' : T.proj a ∈ Q.image T.proj := he.symm ▸ Finset.mem_image_of_mem _ ha
  obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp ha'
  have hb' := Finset.mem_image_of_mem (· + z) hb
  have hab : b + z = a :=
    injective_on_small hT hw hQ' (hsub hb') ha (by simp [hz, hba])
  rwa [hab] at hb'

theorem SmallSupport.proof : SmallSupport.Stmt := by
  intro G _ T w M hM hT hw
  refine ⟨fun P _ hP => ?_, fun Q hQ => injective_on_small hT hw hQ,
    fun Q Q' _ hQ' hc he => small_translation hT hw hQ' hc he⟩
  by_contra h
  exact hP (small_image_of_load hM P (le_of_lt (lt_of_not_ge h)))

end SigmaModel
