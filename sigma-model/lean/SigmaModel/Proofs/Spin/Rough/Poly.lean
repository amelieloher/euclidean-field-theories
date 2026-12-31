module

public import SigmaModel.Defs.Spin.Action
public import SigmaModel.Proofs.Loc.Near.PolygonControl
import SigmaModel.Proofs.Loc.Score.PolySites
import SigmaModel.Proofs.Loc.SiteSums.PlaneGeometry
import Mathlib.Tactic.Linarith

/-!
# Compensated polynomial truncation for `SpinRoughAction`

L3267 and L3271–L3274. The retained terms use the complete compensated polynomial.
The short masks are one wherever a retained term can read the rotated site.
-/

public section

namespace SigmaModel.SpinRough

open LocNear LocSiteSums

section Polygons

variable {G : Type} [AddCommGroup G] [Fintype G] {n : ℕ} (T : Periods G)

@[expose] noncomputable def truncatedPoly (K : StepRules) (i : ℕ) (b σ : ℝ) :
    Config G n → ℝ :=
  polynomialPart T (K.poly i) b K.sym (fun _ _ d => polyLength d ≤ σ ^ 5)

private theorem poly_site_map (Q : Finset (Bond 0)) {x : Site 0 0}
    (hx : x ∈ bondSites Q) :
    toLattice x ∈ Periods.plane.sites (Q.image fun e => (toLattice e.1, e.2)) := by
  classical
  simp only [bondSites, Finset.mem_union, Finset.mem_image] at hx
  simp only [Periods.sites, Finset.mem_union, Finset.mem_image]
  rcases hx with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact Or.inl ⟨_, ⟨e, he, rfl⟩, rfl⟩
  · refine Or.inr ⟨_, ⟨e, he, rfl⟩, ?_⟩
    rcases e with ⟨y, j⟩
    simp only [Bond.tip, toLattice_add, Periods.tip, Periods.step, Periods.plane]
    rw [toLattice_step]
    rfl

omit [Fintype G] in
private theorem short_poly_of_near (K : StepRules) {u R : ℝ} (q : Config G n) (j : G)
    (hgood : ∀ e : EdgeOf G, (T.graphDist j e.1 : ℝ) ≤ R → ‖T.diff q e‖ ≤ u)
    {p : ℕ × ℕ} (o : G) (d : Fin p.2 → Site 0 0 × Site 0 0)
    (hjo : T.graphDist o j ≤ polyRadius d) (hR : 3 * (polyRadius d : ℝ) ≤ R) :
    polyShort T K u q p o d := by
  classical
  intro e he
  rw [plane_chord]
  apply hgood
  let a := toPlane (T.lift o)
  let Y := (polyGraphOn K.sym d a).image (fun e : Bond 0 => (toLattice e.1, e.2))
  have hao : T.lift o ∈ Periods.plane.sites Y := by
    simpa only [Y, a, toLattice_toPlane] using poly_site_map _ (LocScore.polyAnchor_mem K.sym d a)
  have hem : toLattice e.1 ∈ Periods.plane.sites Y := by
    simp only [Y, Periods.sites, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨_, ⟨e, he, rfl⟩, rfl⟩
  have hd := poly_diameter d K.sym a (2 * (polyRadius d : ℝ)) le_rfl _ hao _ hem
  obtain ⟨z, hz, hnorm⟩ := ObsLoads.graphDist_witness Periods.plane (T.lift o) (toLattice e.1)
  have hproj : T.proj z = T.proj (toLattice e.1) - o := by
    change z = toLattice e.1 - T.lift o at hz
    rw [hz, map_sub, T.proj_lift]
  have hdist := (ObsLoads.graphDist_le T hproj).trans_eq hnorm
  have hh : (T.graphDist o (T.proj (toLattice e.1)) : ℝ) ≤ 2 * polyRadius d :=
    (Nat.cast_le.mpr hdist).trans hd
  have hj := ObsLoads.graphDist_triangle T j o (T.proj (toLattice e.1))
  have hj' := Nat.cast_le (α := ℝ).mpr hj
  rw [Nat.cast_add, ObsLoads.graphDist_symm T j o] at hj'
  exact hj'.trans ((add_le_add (Nat.cast_le.mpr hjo) hh).trans (by linarith))

/-- Compare the truncated and frozen polynomials when the bonds near the tested site are short. -/
theorem poly_trunc_control (n : ℕ) (rates : ℕ → ℕ → ℝ)
    (hrates : ∀ p ∈ polyOrders, 0 < rates p.1 p.2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
      (K : StepRules) (i : ℕ) (A b σ u rad R : ℝ)
      (_ha : CoefBound (K.poly i) rates A) (_hb : 1 ≤ b) (_hσ : 1 ≤ σ)
      (_hRad : 4 + 4 * σ ^ 5 ≤ rad) (_hR : 6 + 6 * σ ^ 5 ≤ R)
      (q : Config G n) (x : G) (O : Amb n →L[ℝ] Amb n),
      let w : LocWord G n := [(x, O)]
      w.IsUnit →
      let P := truncatedPoly T K i b σ
      let Q := polynomialPart (n := n) T (K.poly i) b K.sym
        (fun p o d => polyShort T K u q p o d ∧ polyWithin T K rad p o d)
      ContDiff ℝ 1 (fun t => P (locSpinFlow w t q)) ∧ |locWordDeriv w P q| ≤ C * A * b ∧
      ((∀ e : EdgeOf G, (T.graphDist x e.1 : ℝ) ≤ R → ‖T.diff q e‖ ≤ u) →
        ContDiff ℝ 1 (fun t => Q (locSpinFlow w t q)) ∧
        |locWordDeriv w Q q - locWordDeriv w P q| ≤ C * A * b * Real.exp (-c * σ ^ 5)) := by
  classical
  obtain ⟨C, c, hC, hc, h⟩ := poly_word_control n 1 (by decide) rates hrates
  refine ⟨C, c, hC, hc, ?_⟩
  intro G _ _ T K i A b σ u rad R ha hb hσ hRad hR q x O w hw P Q
  let S := ({x} : Finset G)
  have hwS : ∀ a ∈ w, a.1 ∈ S := by simp [w, S]
  have SCard : S.card ≤ 1 := by simp [S]
  let small (p : ℕ × ℕ) (_ : G) (d : Fin p.2 → Site 0 0 × Site 0 0) := polyLength d ≤ σ ^ 5
  let keep (p : ℕ × ℕ) (o : G) (d : Fin p.2 → Site 0 0 × Site 0 0) :=
    polyShort T K u q p o d ∧ polyWithin T K rad p o d
  have h0 (p : ℕ × ℕ) (d : Fin p.2 → Site 0 0 × Site 0 0) : 0 ≤ polyLength d := by
    unfold polyLength
    positivity
  obtain ⟨hp, hp'⟩ := h T _ _ ha b hb K.sym small 0 le_rfl (fun p _ _ d _ => h0 p d)
    S q w rfl hw hwS SCard
  refine ⟨hp, by simpa [P, truncatedPoly, small] using hp', ?_⟩
  intro hgood
  let U := polynomialPart (n := n) T (K.poly i) b K.sym (fun p o d => keep p o d ∧ small p o d)
  let V := polynomialPart (n := n) T (K.poly i) b K.sym (fun p o d => keep p o d ∧ ¬ small p o d)
  let W := polynomialPart (n := n) T (K.poly i) b K.sym (fun p o d => small p o d ∧ ¬ keep p o d)
  have hVU : Q = fun z => U z + V z :=
    funext (polynomial_partition T ha b K.sym keep small)
  have hWU : P = fun z => U z + W z := by
    apply funext
    intro z
    rw [show P = polynomialPart T (K.poly i) b K.sym small from rfl,
      polynomial_partition T ha b K.sym small keep z]
    have hswap : (fun p o d => small p o d ∧ keep p o d) =
        (fun p o d => keep p o d ∧ small p o d) :=
      funext fun p => funext fun o => funext fun d => propext and_comm
    rw [hswap]
  obtain ⟨hV, hVb⟩ := h T _ _ ha b hb K.sym (fun p o d => keep p o d ∧ ¬ small p o d)
    (σ ^ 5) (pow_nonneg (zero_le_one.trans hσ) _) (fun _ _ _ _ hd => le_of_lt (lt_of_not_ge hd.2))
    S q w rfl hw hwS SCard
  obtain ⟨hU, _⟩ := h T _ _ ha b hb K.sym (fun p o d => keep p o d ∧ small p o d)
    0 le_rfl (fun p _ _ d _ => h0 p d) S q w rfl hw hwS SCard
  have hW : ∀ t, W (locSpinFlow w t q) = W q := by
    intro t
    unfold W polynomialPart polygonOrder
    refine Finset.sum_congr rfl fun p _ => congrArg (_ * ·)
      (Finset.sum_congr rfl fun o _ => tsum_congr fun d => ?_)
    by_cases hd : small p o d ∧ ¬ keep p o d
    · simp only [ite_eq_left hd]
      have hpr : (polyRadius d : ℝ) ≤ 2 + 2 * σ ^ 5 :=
        (poly_radius_length d).trans (by dsimp [small] at hd; linarith [hd.1])
      have hfar : polyRadius d < T.graphDist o x := by
        apply lt_of_not_ge
        intro hclose
        exact hd.2 ⟨short_poly_of_near T K q x hgood o d hclose (by linarith),
          poly_diameter d K.sym (toPlane (T.lift o)) rad (by linarith)⟩
      rw [polyTerm_eq_of_disjoint T K.sym d o S _ q (fun y hy =>
        flow_fixed_outside w q hw S hwS t y hy) (by simpa [S] using hfar)]
    · simp [hd]
  have hw₀ : locWordDeriv w W q = 0 := by
    have hw' : w.length ≠ 0 := by simp [w]
    simp only [locWordDeriv, hW, iteratedFDeriv_const_of_ne hw']
    rfl
  refine ⟨by rw [hVU]; exact hU.add hV, ?_⟩
  rw [hVU, hWU, word_add w q U V hU.contDiffAt hV.contDiffAt,
    word_add w q U W hU.contDiffAt (by simp only [hW]; exact contDiffAt_const), hw₀]
  simpa only [add_zero, add_sub_cancel_left, V] using hVb

end Polygons
end SigmaModel.SpinRough



