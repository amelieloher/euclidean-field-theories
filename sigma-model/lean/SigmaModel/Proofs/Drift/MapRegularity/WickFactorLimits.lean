module

public import SigmaModel.Proofs.Drift.MapRegularity.LayoutDiagrams
public import SigmaModel.Proofs.Drift.MapRegularity.FiberLimit

/-!
# Pointwise Wick factor limits, L2302 and L2343.

The star factors are continuous functions of the quotient distances,
which eventually equal the plane distances on fixed lifts. Prediction
and covariance factors use the same fixed labels on every quotient.
-/

public section

open Filter Finset
open scoped Topology

namespace SigmaModel.DriftMapRegularity

theorem wick_factor_limits {U S J G : Type} [Fintype U] [LinearOrder S]
    {d m : ℕ} {D N₀ : Finset S} {allowed : Finpartition N₀ → Prop}
    [DecidablePred allowed] (s : FixedWickChoices (m := m) D N₀ allowed)
    (A : WickLayout J d U S) (root : G → U) (group : U → G)
    (N : ℕ → ℕ) [∀ q, NeZero (N q)] (hN : Tendsto N atTop atTop)
    (X : ℕ → Type)
    (site : ∀ q, Site (N q) (N q) × J → X q)
    (coeff : ∀ q, ℝ → (U → Site (N q) (N q)) → ℝ)
    (P : ∀ q, ℝ → Matrix (X q) (Site (N q) (N q)) ℝ)
    (C : ∀ q, ℝ → Matrix (X q) (X q) ℝ)
    (u a : ℝ) (w : Fin m → Amb d)
    (hcoeff : ∀ z : U → Lattice, ∃ L, Tendsto (fun q => coeff q u
      ((Periods.square (N q) (N q)).proj ∘ z)) atTop (𝓝 L))
    (hP : ∀ (x y : Lattice) k, ∃ L, Tendsto (fun q =>
      let Q := Periods.square (N q) (N q)
      P q u (site q (Q.proj x,k)) (Q.proj y)) atTop (𝓝 L))
    (hC : ∀ (x y : Lattice) k l, ∃ L, Tendsto (fun q =>
      let Q := Periods.square (N q) (N q)
      C q u (site q (Q.proj x,k)) (site q (Q.proj y,l))) atTop (𝓝 L)) :
    ∀ (e : Fin (Fintype.card (WickEdges U (Fin m) s.Pairs)))
      (z : Fin (Fintype.card U) ⊕ Fin m → Lattice), ∃ L, Tendsto (fun q =>
      let Q := Periods.square (N q) (N q)
      s.kernels A root group Q.dist a (site q) (coeff q) (P q) (C q) w
        e u (Q.proj ∘ z)) atTop (𝓝 L) := by
  classical
  intro e z
  let x := z ∘ (Fintype.equivFin U).sumCongr (Equiv.refl (Fin m))
  let Q (q : ℕ) := Periods.square (N q) (N q)
  let e' := (Fintype.equivFin (WickEdges U (Fin m) s.Pairs)).symm e
  change ∃ L, Tendsto (fun q => WickEdges.weight root group (A.position ∘ s.legSlot)
    (fun p => A.position (s.endpoints p).1) (fun p => A.position (s.endpoints p).2)
    (Q q).dist a (coeff q) (fun i t => A.leg (site q) (P q t) (s.legSlot i) (w i))
    (fun p t => A.contraction (site q) (C q t) (s.endpoints p).1 (s.endpoints p).2)
    u ((Q q).proj ∘ x) e') atTop (𝓝 L)
  rcases he : e' with _ | v | i | p
  · obtain ⟨L, hL⟩ := hcoeff (x ∘ Sum.inl)
    let len := ∑ v : U, euclNorm (x (.inl v) - x (.inl (root (group v))))
    have hdist : ∀ᶠ q in atTop,
        wickStarLength root group (Q q).dist ((Q q).proj ∘ x ∘ Sum.inl) = len := by
      filter_upwards [eventually_all.mpr (fun v : U => eventually_dist_square N hN
        (x (.inl (root (group v)))) (x (.inl v)))] with q hq
      exact sum_congr rfl fun v _ => hq v
    refine ⟨Real.exp (a * len) * L, (tendsto_const_nhds.mul hL).congr' ?_⟩
    filter_upwards [hdist] with q hq
    simp only [WickEdges.weight, Function.comp_assoc, ← hq]
    rfl
  · let len := euclNorm (x (.inl v) - x (.inl (root (group v))))
    refine ⟨Real.exp (-a * len), tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_dist_square N hN (x (.inl (root (group v)))) (x (.inl v))]
      with q hq
    simp only [WickEdges.weight, Function.comp_apply, Q, hq, len]
  · let k := s.legSlot i
    let y := x (.inr i)
    let v := x (.inl (A.position k))
    change ∃ L, Tendsto (fun q => A.leg (site q) (P q u) k (w i)
      ((Q q).proj v) ((Q q).proj y)) atTop (𝓝 L)
    cases hk : A.offset k with
    | inl j =>
      obtain ⟨L,hL⟩ := hP v y j
      refine ⟨L * w i (A.color k), ?_⟩
      simpa only [WickLayout.leg, hk, Sum.elim_inl] using hL.mul_const (w i (A.color k))
    | inr j =>
      refine ⟨if v = y then w i (A.color k) else 0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_same_projection N hN v y] with q hq
      simp only [WickLayout.leg, hk, Sum.elim_inr, Q, hq]
  · let i := (s.endpoints p).1
    let j := (s.endpoints p).2
    let v := x (.inl (A.position i))
    let y := x (.inl (A.position j))
    change ∃ L, Tendsto (fun q => A.contraction (site q) (C q u) i j
      ((Q q).proj v) ((Q q).proj y)) atTop (𝓝 L)
    unfold WickLayout.contraction
    cases hi : A.offset i <;> cases hj : A.offset j <;> try
      exact ⟨0, tendsto_const_nhds⟩
    by_cases hc : A.color i = A.color j
    · simpa only [Sum.elim_inl, hc, ite_true] using hC v y _ _
    · exact ⟨0, by simp [hc]⟩

end SigmaModel.DriftMapRegularity
