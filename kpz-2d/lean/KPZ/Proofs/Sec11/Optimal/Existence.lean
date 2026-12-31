module

import KPZ.Proofs.Common.FiniteSums
public import KPZ.Statements.Sec11.Optimal
import Mathlib.Tactic.Linarith

/-! # Existence of optimal paths (Lemma 11.7)

Finite sets of times admit compatible optimal values by insertion between adjacent times.
Compactness gives simultaneous compatibility on the entire interval, and the kinetic
estimate gives continuity. -/

open Set

namespace KPZ

private theorem compatible_finite {L : Landscape}
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    {s t : ℝ} (hst : s < t) (x y : Plane) (F : Finset (Ioo s t)) :
    ∃ (X : ℝ → Plane) (V : ℝ → ℝ), X s = x ∧ X t = y ∧
      ∀ a ∈ insert s (insert t (F.image Subtype.val)),
        ∀ b ∈ insert s (insert t (F.image Subtype.val)), ∀ hab : a < b,
          landscapeValue L a b hab (X a) (X b) = V b - V a := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨fun u => if u = s then x else y,
      fun u => if u = s then 0 else landscapeValue L s t hst x y,
      ite_eq_left rfl, ite_eq_right hst.ne', ?_⟩
    intro a ha b hb hab
    simp only [Finset.image_empty, Finset.mem_insert, Finset.notMem_empty, or_false] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (lt_irrefl _ hab).elim
    · simp only [ite_true, eq_self, ite_eq_right hst.ne', sub_zero]
    · exact (hst.not_gt hab).elim
    · exact (lt_irrefl _ hab).elim
  | @insert u F hu ih =>
    obtain ⟨X, V, hXs, hXt, hV⟩ := ih
    let A := insert s (insert t (F.image Subtype.val))
    have hn : (u : ℝ) ∉ A := by
      simp only [A, Finset.mem_insert, Finset.mem_image, not_or]
      refine ⟨u.2.1.ne', u.2.2.ne, ?_⟩
      rintro ⟨v, hv, heq⟩
      exact hu (Subtype.ext heq ▸ hv)
    let left := A.filter (· < (u : ℝ))
    let right := A.filter ((u : ℝ) < ·)
    have hleft : left.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., u.2.1⟩⟩
    have hright : right.Nonempty := ⟨t, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), u.2.2⟩⟩
    let a := left.max' hleft
    let b := right.min' hright
    obtain ⟨ha, hau⟩ := Finset.mem_filter.mp (left.max'_mem hleft)
    obtain ⟨hb, hub⟩ := Finset.mem_filter.mp (right.min'_mem hright)
    obtain ⟨z, hz⟩ := (compose a u b hau hub (X a) (X b)).2
    let p := V a + landscapeValue L a u hau (X a) z
    have hab := hV a ha b hb (hau.trans hub)
    have hz' : landscapeValue L u b hub z (X b) = V b - p := by
      dsimp [p]
      linarith only [hz, hab]
    have before {v : ℝ} (hv : v ∈ A) (hvu : v < u) :
        landscapeValue L v u hvu (X v) z = p - V v := by
      have hva := left.le_max' v (Finset.mem_filter.mpr ⟨hv, hvu⟩)
      rcases hva.lt_or_eq with hva | hva_eq
      · have lower := (compose v a u hva hau (X v) z).1 (X a)
        have upper := (compose v u b hvu hub (X v) (X b)).1 z
        dsimp only at lower upper
        rw [hV v hv a ha hva] at lower
        rw [hV v hv b hb (hvu.trans hub), hz'] at upper
        dsimp [p] at *
        linarith only [lower, upper]
      · change v = a at hva_eq
        subst v
        dsimp [p]
        ring
    have after {v : ℝ} (hv : v ∈ A) (huv : u < v) :
        landscapeValue L u v huv z (X v) = V v - p := by
      have hbv := right.min'_le v (Finset.mem_filter.mpr ⟨hv, huv⟩)
      rcases hbv.lt_or_eq with hbv | hbv_eq
      · have lower := (compose u b v hub hbv z (X v)).1 (X b)
        have upper := (compose a u v hau huv (X a) (X v)).1 z
        dsimp only at lower upper
        rw [hV b hb v hv hbv, hz'] at lower
        rw [hV a ha v hv (hau.trans huv)] at upper
        dsimp [p] at *
        linarith only [lower, upper]
      · change b = v at hbv_eq
        subst v
        exact hz'
    refine ⟨fun v => if v = u then z else X v, fun v => if v = u then p else V v,
      ?_, ?_, ?_⟩
    · simp only [ite_eq_right u.2.1.ne, hXs]
    · simp only [ite_eq_right u.2.2.ne', hXt]
    have mem {v : ℝ} (hv : v ∈ insert s (insert t ((insert u F).image Subtype.val))) :
        v = (u : ℝ) ∨ v ∈ A := by
      simp only [Finset.image_insert, Finset.mem_insert, A] at hv ⊢
      tauto
    intro v hv w hw hvw
    rcases mem hv with rfl | hv <;> rcases mem hw with rfl | hw
    · exact (lt_irrefl _ hvw).elim
    · simpa only [ite_true, eq_self, ite_eq_right hvw.ne'] using after hw hvw
    · simpa only [ite_true, eq_self, ite_eq_right hvw.ne] using before hv hvw
    · have hvu : v ≠ (u : ℝ) := fun h => hn (h ▸ hv)
      have hwu : w ≠ (u : ℝ) := fun h => hn (h ▸ hw)
      simpa only [ite_eq_right hvu, ite_eq_right hwu] using hV v hv w hw hvw

private theorem kinetic_le {L : Landscape} {s t a b C : ℝ} (hab : a < b)
    (hx : s ≤ a) (hy : b ≤ t) (x y : Plane)
    (bound : ∀ (u v : ℝ) (huv : u < v), s ≤ u → v ≤ t → ∀ p q,
      |landscapeGain L u v huv p q| ≤ C * (1 + ‖p‖ + ‖q‖)) :
    ‖x - y‖ ^ 2 / (2 * (b - a)) ≤
      C * (1 + ‖x‖ + ‖y‖) - landscapeValue L a b hab x y := by
  have h := (le_abs_self _).trans (bound a b hab hx hy x y)
  unfold landscapeGain at h
  linarith only [h]

private theorem node_bound {L : Landscape} {s t C : ℝ} (hst : s < t) (hC : 0 ≤ C)
    (x y : Plane)
    (bound : ∀ (u v : ℝ) (huv : u < v), s ≤ u → v ≤ t → ∀ p q,
      |landscapeGain L u v huv p q| ≤ C * (1 + ‖p‖ + ‖q‖)) :
    ∃ R : ℝ, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧ ∀ u (hsu : s < u) (hut : u < t) (z : Plane),
      landscapeValue L s u hsu x z + landscapeValue L u t hut z y =
        landscapeValue L s t hst x y → ‖z‖ ≤ R := by
  let D := 2 * (t - s)
  let A := C * (2 + ‖x‖ + ‖y‖) + |landscapeValue L s t hst x y|
  have hD : 0 < D := by dsimp [D]; linarith only [hst]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := D * (A + 2 * C * ‖x‖)
  let E := 2 * D * C
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨‖x‖ + ‖y‖ + 1 + B + E, ?_, ?_, ?_⟩
  · linarith only [norm_nonneg y, hB, hE]
  · linarith only [norm_nonneg x, hB, hE]
  intro u hsu hut z heq
  have h₁ := kinetic_le hsu le_rfl hut.le x z bound
  have h₂ := kinetic_le hut hsu.le le_rfl z y bound
  have hn := div_nonneg (sq_nonneg ‖z - y‖) (by linarith only [hut] : 0 ≤ 2 * (t - u))
  have hshort : ‖x - z‖ ^ 2 / (2 * (u - s)) ≤ A + 2 * C * ‖z‖ := by
    dsimp [A]
    linarith only [h₁, h₂, hn, heq, neg_le_abs (landscapeValue L s t hst x y)]
  have hlong : ‖x - z‖ ^ 2 / D ≤ A + 2 * C * ‖z‖ :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (by linarith only [hsu])
      (by dsimp [D]; linarith only [hut])).trans hshort
  have hsq := (div_le_iff₀ hD).mp hlong
  have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
    have h := norm_add_le (-(x - z)) x
    rw [norm_neg, neg_sub, sub_add_cancel] at h
    exact h
  by_contra! hlarge
  let d := ‖z‖ - ‖x‖
  have hd : 1 + B + E < d := by
    dsimp [d]
    linarith only [hlarge, norm_nonneg y]
  have hd0 : 0 ≤ d := by linarith only [hd, hB, hE]
  have hd2 : d ^ 2 ≤ ‖x - z‖ ^ 2 := by
    gcongr
    linarith only [htri]
  have hupper : d ^ 2 ≤ B + E * d := by
    calc
      _ ≤ (A + 2 * C * ‖z‖) * D := hd2.trans hsq
      _ = _ := by dsimp [B, E, d]; ring
  have hprod := mul_pos (show 0 < d - (B + E) by linarith only [hd])
    (show 0 < d by linarith only [hd, hB, hE])
  have hprod' := mul_nonneg (show 0 ≤ d - 1 by linarith only [hd, hB, hE]) hB
  nlinarith only [hprod, hprod', hupper]

private theorem continuous_landscape_nodes {ι : Type} {L : Landscape} {s t : ℝ}
    (hst : s < t) (a b : ι) :
    Continuous (fun X : ι → Plane => landscapeValue L s t hst (X a) (X b)) :=
  L.continuous.comp (continuous_const.prodMk ((continuous_apply a).prodMk (continuous_apply b)))

private theorem compatible_all {L : Landscape}
    (compose : ∀ (s u t : ℝ) (hsu : s < u) (hut : u < t), HasMaxCompositionAt L s u t hsu hut)
    {s t C : ℝ} (hst : s < t) (hC : 0 ≤ C) (x y : Plane)
    (bound : ∀ (u v : ℝ) (huv : u < v), s ≤ u → v ≤ t → ∀ p q,
      |landscapeGain L u v huv p q| ≤ C * (1 + ‖p‖ + ‖q‖)) :
    ∃ (R : ℝ) (X : Icc s t → Plane) (V : Icc s t → ℝ),
      X ⟨s, le_rfl, hst.le⟩ = x ∧ X ⟨t, hst.le, le_rfl⟩ = y ∧ (∀ u, ‖X u‖ ≤ R) ∧
      ∀ (u v : Icc s t) (huv : (u : ℝ) < v),
        landscapeValue L u v huv (X u) (X v) = V v - V u := by
  classical
  obtain ⟨R, hxR, hyR, hR⟩ := node_bound hst hC x y bound
  let S : Icc s t := ⟨s, le_rfl, hst.le⟩
  let T : Icc s t := ⟨t, hst.le, le_rfl⟩
  let V (X : Icc s t → Plane) (u : Icc s t) : ℝ :=
    if h : s < u then landscapeValue L s u h (X S) (X u) else 0
  have hV (u : Icc s t) : Continuous (fun X => V X u) := by
    by_cases h : s < u
    · simpa only [V, dite_eq_left h] using continuous_landscape_nodes (L := L) h S u
    · simp only [V, dite_eq_right h, continuous_const]
  let box : Set (Icc s t → Plane) := univ.pi (fun _ => Metric.closedBall 0 R)
  let A (F : Finset (Ioo s t)) := insert s (insert t (F.image Subtype.val))
  let constraints (F : Finset (Ioo s t)) : Set (Icc s t → Plane) :=
    {X | X S = x} ∩ {X | X T = y} ∩
      ⋂ (u : Icc s t) (_ : (u : ℝ) ∈ A F) (v : Icc s t) (_ : (v : ℝ) ∈ A F)
        (huv : (u : ℝ) < v),
        {X | landscapeValue L u v huv (X u) (X v) = V X v - V X u}
  have closed (F) : IsClosed (constraints F) := by
    apply ((isClosed_eq (continuous_apply S) continuous_const).inter
      (isClosed_eq (continuous_apply T) continuous_const)).inter
    refine isClosed_iInter fun u => isClosed_iInter fun _ =>
      isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_iInter fun huv => ?_
    exact isClosed_eq (continuous_landscape_nodes huv u v) ((hV v).sub (hV u))
  have compact : IsCompact box := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have memS (F) : s ∈ A F := Finset.mem_insert_self ..
  have memT (F) : t ∈ A F := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
  have witness (F) : (box ∩ constraints F).Nonempty := by
    obtain ⟨X, P, hXₛ, hXₜ, hP⟩ := compatible_finite compose hst x y F
    let Y (u : Icc s t) := if (u : ℝ) ∈ A F then X u else 0
    have onA (u : Icc s t) (hu : (u : ℝ) ∈ A F) : Y u = X u := ite_eq_left hu
    refine ⟨Y, ?_, ⟨(onA S (memS F)).trans hXₛ, (onA T (memT F)).trans hXₜ⟩, ?_⟩
    · intro u _
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hu : (u : ℝ) ∈ A F
      · rw [onA u hu]
        rcases u.2.1.eq_or_lt with heq | hsu
        · rw [← heq, hXₛ]
          exact hxR
        rcases u.2.2.lt_or_eq with hut | heq
        · apply hR u hsu hut
          have hsu' := hP s (memS F) u hu hsu
          have hut' := hP u hu t (memT F) hut
          have hst' := hP s (memS F) t (memT F) hst
          rw [hXₛ] at hsu' hst'
          rw [hXₜ] at hut' hst'
          linarith only [hsu', hut', hst']
        · rw [heq, hXₜ]
          exact hyR
      · simpa only [Y, ite_eq_right hu, norm_zero] using (norm_nonneg x).trans hxR
    have hpot (u : Icc s t) (hu : (u : ℝ) ∈ A F) : V Y u = P u - P s := by
      rcases u.2.1.eq_or_lt with heq | hsu
      · have hu' : u = S := Subtype.ext heq.symm
        subst u
        simp only [V, S, lt_irrefl, dite_false, sub_self]
      · rw [show V Y u = landscapeValue L s u hsu (Y S) (Y u) from dite_eq_left hsu,
          onA S (memS F), onA u hu]
        exact hP s (memS F) u hu hsu
    refine mem_iInter.mpr fun u => mem_iInter.mpr fun hu => mem_iInter.mpr fun v =>
      mem_iInter.mpr fun hv => mem_iInter.mpr fun huv => ?_
    change landscapeValue L u v huv (Y u) (Y v) = V Y v - V Y u
    rw [onA u hu, onA v hv, hP u hu v hv huv, hpot v hv, hpot u hu]
    ring
  have enlarge {F G : Finset (Ioo s t)} (hFG : F ⊆ G) : A F ⊆ A G :=
    Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image hFG))
  have antitoneConstraints {F G : Finset (Ioo s t)} (hFG : F ⊆ G) :
      box ∩ constraints G ⊆ box ∩ constraints F := by
    intro X ⟨hbox, he, hc⟩
    refine ⟨hbox, he, mem_iInter.mpr fun u => mem_iInter.mpr fun hu =>
      mem_iInter.mpr fun v => mem_iInter.mpr fun hv => mem_iInter.mpr fun huv => ?_⟩
    exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hc u)
      (enlarge hFG hu)) v) (enlarge hFG hv)) huv
  obtain ⟨X, hX⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun F => box ∩ constraints F)
    (fun F G => ⟨F ∪ G, antitoneConstraints Finset.subset_union_left,
      antitoneConstraints Finset.subset_union_right⟩) witness
    (fun F => compact.inter_right (closed F)) (fun F => compact.isClosed.inter (closed F))
  obtain ⟨hXbox, ⟨hXS, hXT⟩, _⟩ := mem_iInter.mp hX ∅
  refine ⟨R, X, V X, hXS, hXT, fun u => ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hXbox u (mem_univ u)
  intro u v huv
  have included (w : Icc s t) : ∃ F, (w : ℝ) ∈ A F := by
    rcases w.2.1.eq_or_lt with heq | hsw
    · exact ⟨∅, heq ▸ memS ∅⟩
    rcases w.2.2.lt_or_eq with hwt | heq
    · refine ⟨{⟨w, hsw, hwt⟩}, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
    · exact ⟨∅, heq.symm ▸ memT ∅⟩
  obtain ⟨F, hu⟩ := included u
  obtain ⟨G, hv⟩ := included v
  have hc := (mem_iInter.mp hX (F ∪ G)).2.2
  exact mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hc u)
    (enlarge Finset.subset_union_left hu)) v) (enlarge Finset.subset_union_right hv)) huv

private theorem continuous_of_compatible {L : Landscape} {s t C R : ℝ} (hst : s < t)
    (hC : 0 ≤ C) (hR : 0 ≤ R) {X : Icc s t → Plane} {V : Icc s t → ℝ}
    (hX : ∀ u, ‖X u‖ ≤ R)
    (hV : ∀ (u v : Icc s t) (huv : (u : ℝ) < v),
      landscapeValue L u v huv (X u) (X v) = V v - V u)
    (bound : ∀ (u v : ℝ) (huv : u < v), s ≤ u → v ≤ t → ∀ p q,
      |landscapeGain L u v huv p q| ≤ C * (1 + ‖p‖ + ‖q‖)) : Continuous X := by
  let S : Icc s t := ⟨s, le_rfl, hst.le⟩
  let T : Icc s t := ⟨t, hst.le, le_rfl⟩
  let B := C * (1 + R + R)
  let K := 2 * (3 * B + |V T - V S|)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have gainBound (u v : Icc s t) : C * (1 + ‖X u‖ + ‖X v‖) ≤ B := by
    apply mul_le_mul_of_nonneg_left _ hC
    linarith only [hX u, hX v]
  have inc (u v : Icc s t) (huv : u ≤ v) : V v - V u ≤ B := by
    rcases huv.lt_or_eq with huv | rfl
    · have h := (kinetic_le huv u.2.1 v.2.2 (X u) (X v) bound)
      rw [hV u v huv] at h
      have hn : 0 ≤ ‖X u - X v‖ ^ 2 / (2 * ((v : ℝ) - u)) :=
        div_nonneg (sq_nonneg _) (by linarith only [show (u : ℝ) < v from huv])
      linarith only [gainBound u v, hn.trans h]
    · rwa [sub_self]
  have ordered (u v : Icc s t) (huv : u < v) : dist (X u) (X v) ^ 2 ≤ K * dist u v := by
    have h := kinetic_le huv u.2.1 v.2.2 (X u) (X v) bound
    rw [hV u v huv] at h
    have h' : ‖X u - X v‖ ^ 2 / (2 * ((v : ℝ) - u)) ≤ 3 * B + |V T - V S| := by
      linarith only [h, gainBound u v, inc S u u.2.1, inc v T v.2.2, neg_le_abs (V T - V S)]
    have hp : 0 < 2 * ((v : ℝ) - u) := by linarith only [show (u : ℝ) < v from huv]
    rw [dist_eq_norm (X u) (X v)]
    change ‖X u - X v‖ ^ 2 ≤ K * |(u : ℝ) - v|
    rw [abs_of_nonpos (sub_nonpos.mpr (show (u : ℝ) ≤ v from huv.le))]
    calc
      _ ≤ (3 * B + |V T - V S|) * (2 * ((v : ℝ) - u)) := (div_le_iff₀ hp).mp h'
      _ = _ := by dsimp [K]; ring
  have estimate (u v : Icc s t) : dist (X u) (X v) ^ 2 ≤ K * dist u v := by
    rcases lt_trichotomy u v with h | rfl | h
    · exact ordered u v h
    · simp only [dist_self, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · simpa only [dist_comm] using ordered v u h
  apply Metric.continuous_iff.mpr
  intro u ε hε
  have hk : 0 < K + 1 := by linarith only [hK]
  refine ⟨ε ^ 2 / (K + 1), div_pos (sq_pos_of_pos hε) hk, fun v hv => ?_⟩
  have hsmall := (lt_div_iff₀ hk).mp hv
  have hd : 0 ≤ dist v u := dist_nonneg
  have himage := estimate v u
  nlinarith only [hsmall, himage, hd, dist_nonneg (x := X v) (y := X u), hε]

public theorem exists_optimal_path_of_max_composition_holds :
    exists_optimal_path_of_max_composition.Stmt := by
  intro L compose windows s t hst x y
  obtain ⟨j, hj⟩ := exists_nat_ge (max (-s) t)
  obtain ⟨C, hC, bound⟩ := windows j
  have hs : -(j : ℝ) ≤ s := by linarith only [(le_max_left (-s) t).trans hj]
  have ht := (le_max_right (-s) t).trans hj
  have localBound (u v : ℝ) (huv : u < v) (hu : s ≤ u) (hv : v ≤ t) (p q : Plane) :=
    bound u v huv (hs.trans hu) (hv.trans ht) p q
  obtain ⟨R, X, V, hXS, hXT, hX, hV⟩ := compatible_all compose hst hC x y localBound
  let clamp (u : ℝ) : Icc s t :=
    ⟨max s (min t u), le_max_left .., max_le hst.le (min_le_left ..)⟩
  have hclamp : Continuous clamp := by
    apply Continuous.subtype_mk
    exact continuous_const.max (continuous_const.min continuous_id)
  have fixed (u : Icc s t) : clamp u = u :=
    Subtype.ext (by change max s (min t _) = _; rw [min_eq_right u.2.2, max_eq_right u.2.1])
  let Y : Path := ⟨fun u => X (clamp u), (continuous_of_compatible hst hC
    ((norm_nonneg _).trans (hX ⟨s, le_rfl, hst.le⟩)) hX hV localBound).comp hclamp⟩
  have hY (u : Icc s t) : Y u = X u := congrArg X (fixed u)
  refine ⟨Y, (hY ⟨s, le_rfl, hst.le⟩).trans hXS, (hY ⟨t, hst.le, le_rfl⟩).trans hXT, ?_⟩
  intro n u hu hfirst hlast
  let w (i : Fin (n + 2)) : Icc s t := ⟨u i,
    hfirst ▸ hu.monotone (Fin.zero_le i), hlast ▸ hu.monotone (Fin.le_last i)⟩
  have hw₀ : w 0 = ⟨s, le_rfl, hst.le⟩ := Subtype.ext hfirst
  have hw₁ : w (Fin.last (n + 1)) = ⟨t, hst.le, le_rfl⟩ := Subtype.ext hlast
  calc
    landscapeValue L s t hst (Y s) (Y t) =
        V ⟨t, hst.le, le_rfl⟩ - V ⟨s, le_rfl, hst.le⟩ := by
      rw [hY ⟨s, le_rfl, hst.le⟩, hY ⟨t, hst.le, le_rfl⟩]
      exact hV ⟨s, le_rfl, hst.le⟩ ⟨t, hst.le, le_rfl⟩ hst
    _ = ∑ i : Fin (n + 1), (V (w i.succ) - V (w i.castSucc)) := by
      rw [KPZ.sum_fin_succ_sub (n + 1) (fun i => V (w i)), hw₀, hw₁]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hY (w i.castSucc), hY (w i.succ)]
      exact (hV (w i.castSucc) (w i.succ) (hu Fin.castSucc_lt_succ)).symm

end KPZ
