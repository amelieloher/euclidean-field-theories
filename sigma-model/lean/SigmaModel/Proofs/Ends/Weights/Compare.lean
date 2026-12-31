module

public import SigmaModel.Proofs.Ends.Weights.Energy
public import SigmaModel.Defs.Moves.Increment
public import SigmaModel.Proofs.Ends.Availability
public import SigmaModel.Proofs.Ends.Geometry
public import SigmaModel.Proofs.Moves.InitialSelectors.MixtureGeometry

/-!
# `CompactReplacementWeights`: nearby fields (P2:L1726–1747)

The computed increment of nearby fields is close to the change of the energy. The computed increment
reads only the sites near the square, so only these sites of the field are changed: the comparison
stays in the chart also when other chords are close to its edge.
-/

public section

open SigmaModel.Compact SigmaModel.Replace Set

namespace SigmaModel.CompactReplacementWeights

variable {R n : ℕ} [NeZero R]

/-! ### Chords and counting -/

omit [NeZero R] in
theorem chord_le_two (q : Config (Site R R) n) (e : Bond R) : chord q e ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
  norm_num

omit [NeZero R] in
theorem chord_mem (q : Config (Site R R) n) (e : Bond R) : chord q e ∈ Icc (0 : ℝ) 2 :=
  ⟨norm_nonneg _, chord_le_two q e⟩

omit [NeZero R] in
theorem abs_chord_sub_le {q v : Config (Site R R) n} {b : ℝ}
    (h : ∀ x, ‖(v x : Amb n) - q x‖ ≤ b) (e : Bond R) : |chord v e - chord q e| ≤ 2 * b := by
  have h1 := chord_le_add q v e (h e.1) (h e.tip)
  have h2 := chord_le_add v q e (a := b) (b := b)
    (by rw [norm_sub_rev]; exact h _) (by rw [norm_sub_rev]; exact h _)
  rw [abs_le]
  constructor <;> linarith

theorem exists_modulus {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc (0 : ℝ) 2, ∀ t ∈ Icc (0 : ℝ) 2, |s - t| ≤ η →
      |f s - f t| ≤ ε := by
  have h := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 2) hf.continuousOn
  obtain ⟨η, hη, hh⟩ := Metric.uniformContinuousOn_iff_le.mp h ε hε
  exact ⟨η, hη, fun s hs t ht hst => hh s hs t ht hst⟩

theorem card_touching_le (P : Finset (Site R R)) : (touchingBonds P).card ≤ 4 * P.card := by
  have h : touchingBonds P ⊆ (P ×ˢ (Finset.univ : Finset (Fin 2))) ∪
      (P ×ˢ (Finset.univ : Finset (Fin 2))).image (fun e => (e.1 - step R R e.2, e.2)) := by
    intro e he
    simp only [touchingBonds, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with h | h
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(e.tip, e.2), Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩, ?_⟩)
      exact Prod.ext (add_sub_cancel_right _ _) rfl
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans ?_)
  have h2 := Finset.card_image_le (s := P ×ˢ (Finset.univ : Finset (Fin 2)))
    (f := fun e => (e.1 - step R R e.2, e.2))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2 ⊢
  omega

omit [NeZero R] in
theorem card_ball_le (y : Site R R) (r : ℕ) : (ball y r).card ≤ (2 * r + 1) ^ 2 := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, sq]

theorem mem_ball_of_dist {x y : Site R R} {r : ℕ} (h : siteDist x y ≤ r) : y ∈ ball x r :=
  (CompactPass.mem_ball_iff x y r).mpr
    ((MovesMixture.siteMaxDist_le_siteDist x y).trans h)

theorem mem_ball_mono {y x : Site R R} {r s : ℕ} (h : r ≤ s) (hx : x ∈ ball y r) :
    x ∈ ball y s :=
  (CompactPass.mem_ball_iff y x s).mpr (((CompactPass.mem_ball_iff y x r).mp hx).trans h)

theorem nbhd_ball_subset (y : Site R R) (r k : ℕ) :
    neighbourhood (ball y r) k ⊆ ball y (r + k) := by
  intro x hx
  obtain ⟨z, hz, hd⟩ := mem_nbhd.mp hx
  rw [CompactPass.mem_ball_iff] at hz ⊢
  refine (MovesMixture.siteMaxDist_triangle y z x).trans (add_le_add hz ?_)
  rw [MovesMixture.siteMaxDist_comm']
  exact (MovesMixture.siteMaxDist_le_siteDist x z).trans hd

theorem card_nbhd_ball_le (y : Site R R) (r k : ℕ) :
    (neighbourhood (ball y r) k).card ≤ (2 * (r + k) + 1) ^ 2 :=
  (Finset.card_le_card (nbhd_ball_subset y r k)).trans (card_ball_le y _)

/-! ### The computed increment -/

theorem abs_increment_sub_le {τ C c agr b : ℝ} (hC : 0 ≤ C) (hτ1 : τ < 1) {s l ρ : ℕ}
    {U : Config (Site R R) n → ℝ} (hU : IsRegularEnergy τ C c U)
    {Δ : Finset (Site R R) → Config (Site R R) n → Config (Site R R) n → ℝ}
    (hΔ : LocalIncrement τ C agr s l ρ U Δ) {A : Finset (Site R R)} {y : Site R R}
    (hA : A ⊆ ball y l) {q q' v v' : Config (Site R R) n}
    (hq' : ∀ x ∉ A, q' x = q x) (hv' : ∀ x ∉ A, v' x = v x)
    (hqc : q ∈ chart τ) (hqc' : q' ∈ chart τ)
    (hnear : ∀ e : Bond R, e.1 ∈ neighbourhood A (ρ + 1) → e.tip ∈ neighbourhood A (ρ + 1) →
      chord v e ≤ τ / 2 ∧ chord v' e ≤ τ / 2)
    (hb : b ≤ τ / 16) (hcl : ∀ x, ‖(v x : Amb n) - q x‖ ≤ b)
    (hcl' : ∀ x, ‖(v' x : Amb n) - q' x‖ ≤ b) :
    |Δ A v v' - (U q' - U q)| ≤
      C * A.card * Real.exp (-agr * s) + 4 * C * (neighbourhood A ρ).card * b := by
  set N := neighbourhood A ρ with hNdef
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hcl (0, 0))
  have hτ : 0 < τ := lt_of_le_of_lt (norm_nonneg _) (hqc ((0, 0), 0))
  have hsucc : N ⊆ neighbourhood A (ρ + 1) := nbhd_mono (Nat.le_succ ρ)
  have hadj : ∀ e : Bond R, e.1 ∈ N ∨ e.tip ∈ N →
      e.1 ∈ neighbourhood A (ρ + 1) ∧ e.tip ∈ neighbourhood A (ρ + 1) := by
    intro e he
    rcases he with h | h
    · exact ⟨hsucc h, nbhd_of_dist h (SigmaModel.siteDist_tip e).2⟩
    · exact ⟨nbhd_of_dist h (SigmaModel.siteDist_tip e).1, hsucc h⟩
  -- the fields changed on `N` only
  have key : ∀ (p u : Config (Site R R) n), p ∈ chart τ →
      (∀ e : Bond R, e.1 ∈ neighbourhood A (ρ + 1) → e.tip ∈ neighbourhood A (ρ + 1) →
        chord u e ≤ τ / 2) → (∀ x, ‖(u x : Amb n) - p x‖ ≤ b) →
      let w : Config (Site R R) n := fun x => if x ∈ N then u x else p x
      w ∈ chart τ ∧ (∀ e : Bond R, e.1 ∈ N → e.tip ∈ N → chord w e < τ) ∧
        |U w - U p| ≤ 2 * C * N.card * b := by
    intro p u hp hu hup w
    have hwin : ∀ x ∈ N, w x = u x := fun x hx => ite_eq_left hx
    have hwout : ∀ x ∉ N, w x = p x := fun x hx => ite_eq_right hx
    have hwp : ∀ x, ‖(w x : Amb n) - p x‖ ≤ b := by
      intro x
      by_cases hx : x ∈ N
      · rw [hwin x hx]
        exact hup x
      · rw [hwout x hx, sub_self, norm_zero]
        exact hb0
    have hin : ∀ e : Bond R, e.1 ∈ N → e.tip ∈ N → chord w e < τ := by
      intro e h1 h2
      have h : chord w e = chord u e := by
        unfold chord
        rw [hwin _ h1, hwin _ h2]
      rw [h]
      exact (hu e (hsucc h1) (hsucc h2)).trans_lt (by linarith)
    refine ⟨fun e => ?_, hin, ?_⟩
    · by_cases h1 : e.1 ∈ N <;> by_cases h2 : e.tip ∈ N
      · exact hin e h1 h2
      · have h := chord_le_add u w e (a := 0) (b := b) (by rw [hwin _ h1, sub_self, norm_zero])
          (by rw [hwout _ h2, norm_sub_rev]; exact hup _)
        obtain ⟨a1, a2⟩ := hadj e (Or.inl h1)
        linarith [hu e a1 a2]
      · have h := chord_le_add u w e (a := b) (b := 0)
          (by rw [hwout _ h1, norm_sub_rev]; exact hup _)
          (by rw [hwin _ h2, sub_self, norm_zero])
        obtain ⟨a1, a2⟩ := hadj e (Or.inr h2)
        linarith [hu e a1 a2]
      · have h : chord w e = chord p e := by
          unfold chord
          rw [hwout _ h1, hwout _ h2]
        rw [h]
        exact hp e
    · refine abs_energy_sub_le hC hU hwout (hb.trans (by linarith)) hwp hp fun e he => ?_
      have he' : e.1 ∈ N ∨ e.tip ∈ N := by simpa [touchingBonds] using he
      obtain ⟨a1, a2⟩ := hadj e he'
      have h := chord_le_add u p e (a := b) (b := b)
        (by rw [norm_sub_rev]; exact hup _) (by rw [norm_sub_rev]; exact hup _)
      linarith [hu e a1 a2]
  obtain ⟨hwc, hwin, hwU⟩ := key q v hqc (fun e h1 h2 => (hnear e h1 h2).1) hcl
  obtain ⟨hwc', hwin', hwU'⟩ := key q' v' hqc' (fun e h1 h2 => (hnear e h1 h2).2) hcl'
  set w : Config (Site R R) n := fun x => if x ∈ N then v x else q x with hw
  set w' : Config (Site R R) n := fun x => if x ∈ N then v' x else q' x with hw'
  have hww : ∀ x ∉ A, w x = w' x := by
    intro x hx
    by_cases h : x ∈ N
    · simp only [hw, hw', h, ite_true, hv' x hx]
    · simp only [hw, hw', h, ite_false, hq' x hx]
  have hpairs : (v, v') ∈ IncrementPairs τ A ρ :=
    ⟨fun x hx => (hv' x hx).symm, fun e h1 h2 => by
      obtain ⟨a, a'⟩ := hnear e (hsucc h1) (hsucc h2)
      exact ⟨by change chord v e < τ; linarith, by change chord v' e < τ; linarith⟩⟩
  have hpairs' : (w, w') ∈ IncrementPairs τ A ρ :=
    ⟨hww, fun e h1 h2 => ⟨hwin e h1 h2, hwin' e h1 h2⟩⟩
  have hloc : Δ A v v' = Δ A w w' :=
    (hΔ A y hA).1 (v, v') hpairs (w, w') hpairs' fun x (hx : x ∈ N) =>
      ⟨by simp only [hw, hx, ite_true], by simp only [hw', hx, ite_true]⟩
  have happ := (hΔ A y hA).2.2.2 w hwc w' hwc' hww
  rw [hloc]
  have h1 := abs_le.mp happ
  have h2 := abs_le.mp hwU
  have h3 := abs_le.mp hwU'
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end SigmaModel.CompactReplacementWeights
