module

public import SigmaModel.Defs.Loc.Action

/-! Mask constancy in the finite differences of `LocDerivativeNear` (L2878 and L3002). -/

public section

namespace SigmaModel.LocNear

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem plane_chord (T : Periods G) (q : Config G n) (e : Bond 0) :
    bondDiff (T.extend q) e = T.diff q (T.proj (toLattice e.1), e.2) := by
  have he : toLattice e.tip = toLattice e.1 + unitStep e.2 := by
    obtain ⟨x, μ⟩ := e
    funext j
    fin_cases μ <;> fin_cases j <;>
      simp [Bond.tip, toLattice, unitStep, step, coordInt] <;>
        first | rfl | exact (Int.add_zero (coordInt _)).symm
  simp only [bondDiff, Periods.extend, he, map_add, Periods.diff, Periods.tip, Periods.step]

private theorem chord_test {T : Periods G} {a q : Config G n} {u : ℝ}
    (h : ∀ e : EdgeOf G, T.diff a e = T.diff q e ∨
      ‖T.diff a e‖ ≤ u ∧ ‖T.diff q e‖ ≤ u) {d : ℝ} (hd : u ≤ d) (e : EdgeOf G) :
    (‖T.diff a e‖ ≤ d) ↔ ‖T.diff q e‖ ≤ d := by
  rcases h e with he | ⟨ha, hq⟩
  · rw [he]
  · exact iff_of_true (ha.trans hd) (hq.trans hd)

theorem frozen_eq_pointwise [Fintype G] (T : Periods G) (K : StepRules) (i : ℕ)
    (b u : ℝ) (F : TermFamily ℝ n G) (a q : Config G n) (hu : 0 ≤ u)
    (hR : 0 < K.geom.rStar)
    (h : ∀ e : EdgeOf G, T.diff a e = T.diff q e ∨
      ‖T.diff a e‖ ≤ u ∧ ‖T.diff q e‖ ≤ u) :
    locExponent T K i b u F false 0 a q = locExponent T K i b u F false 0 q q := by
  classical
  have hb (e : EdgeOf G) : (‖T.diff a e‖ ≤ u) = (‖T.diff q e‖ ≤ u) :=
    propext (chord_test h le_rfl e)
  have hp (e : Bond 0) :
      (‖bondDiff (T.extend a) e‖ ≤ u) = (‖bondDiff (T.extend q) e‖ ≤ u) := by
    simp only [plane_chord, hb]
  have hm (e : EdgeOf G) : T.mask K.geom.rStar u a e = T.mask K.geom.rStar u q e := by
    unfold Periods.mask
    have hd (f : Bond 0) : u ≤ u * Real.exp (bondDist (T.liftBond e) f / K.geom.rStar) := by
      apply le_mul_of_one_le_right hu
      exact Real.one_le_exp (div_nonneg (by unfold bondDist; positivity) hR.le)
    have he (f : Bond 0) :
        (‖bondDiff (T.extend a) f‖ ≤ u * Real.exp (bondDist (T.liftBond e) f / K.geom.rStar)) =
        (‖bondDiff (T.extend q) f‖ ≤ u * Real.exp (bondDist (T.liftBond e) f / K.geom.rStar)) := by
      simp only [plane_chord, propext (chord_test h (hd f) _)]
    exact if_congr (forall_congr' fun f => Iff.of_eq (he f)) rfl rfl
  have hs (Y : Finset (EdgeOf G)) : T.Short u Y a = T.Short u Y q := by
    simp only [Periods.Short, hb]
  have ht (Y : Finset (Bond 0)) : IsShort u Y (T.extend a) = IsShort u Y (T.extend q) := by
    simp only [IsShort, hp]
  unfold locExponent
  simp only [hb, hm]
  congr 2
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    apply Finset.sum_congr rfl
    intro o _
    congr 1
    funext r
    exact if_congr (and_congr (Iff.of_eq (ht _)) Iff.rfl) rfl rfl
  · funext o
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Y _ => ?_
    exact if_congr (and_congr (Iff.of_eq (hs _)) Iff.rfl) rfl rfl

theorem short_chord_after_changes (T : Periods G) (a q : Config G n) (S : Finset G)
    (u ε : ℝ) (hu : 0 ≤ u) (hε : ε ≤ 1) (hnear : ∀ x, ‖(q x : Amb n) - a x‖ ≤ ε * u / 8)
    (hfixed : ∀ x ∉ S, q x = a x)
    (hshort : ∀ e : EdgeOf G, e.1 ∈ S ∨ T.tip e ∈ S → ‖T.diff a e‖ ≤ u / 2)
    (e : EdgeOf G) :
    T.diff a e = T.diff q e ∨ ‖T.diff a e‖ ≤ u ∧ ‖T.diff q e‖ ≤ u := by
  by_cases h : e.1 ∈ S ∨ T.tip e ∈ S
  · have he := hshort e h
    refine Or.inr ⟨by linarith, ?_⟩
    have hdiff : T.diff q e =
        T.diff a e + ((q (T.tip e) : Amb n) - a (T.tip e)) - ((q e.1 : Amb n) - a e.1) := by
      unfold Periods.diff
      abel
    rw [hdiff]
    have h1 := hnear (T.tip e)
    have h2 := hnear e.1
    have h3 := mul_le_mul_of_nonneg_right hε hu
    calc
      _ ≤ ‖T.diff a e + ((q (T.tip e) : Amb n) - a (T.tip e))‖ +
          ‖(q e.1 : Amb n) - a e.1‖ := norm_sub_le _ _
      _ ≤ (‖T.diff a e‖ + ‖(q (T.tip e) : Amb n) - a (T.tip e)‖) +
          ‖(q e.1 : Amb n) - a e.1‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ u := by linarith
  · exact Or.inl (by simp [Periods.diff, hfixed _ (fun hx => h (Or.inl hx)),
      hfixed _ (fun hx => h (Or.inr hx))])

end SigmaModel.LocNear
