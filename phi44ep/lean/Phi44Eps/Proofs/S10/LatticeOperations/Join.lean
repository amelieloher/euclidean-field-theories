module

public import Phi44Eps.Statements.S10.LatticeOperations
public import Phi44Eps.Proofs.S10.LatticeOperations.Pinned
import Phi44Eps.Proofs.S10.LatticeOperations.Integrals
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel

/-!
# The join on the lattice

Paper `paper/phi44eps.tex`, lines 1807–1812: two configurations are placed such that `b - a = v`, where `v` has the law `K_R`, and the points `a` and `b` are removed.
-/

noncomputable section

open Finset MeasureTheory

namespace Phi44Eps.Proofs.LatticeOps

variable {n : ℕ}

/-- The number of the label `i` in `S`. -/
private def place (S : Finset (Fin n)) (i : Fin n) : ℕ := #{j ∈ S | j < i}

private theorem place_lt {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : place S i < #S :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl i⟩)

private theorem place_orderIso (S : Finset (Fin n)) (k : Fin #S) : place S (S.orderIsoOfFin rfl k) = k := by
  have h : ({j ∈ S | j < S.orderEmbOfFin rfl k} : Finset (Fin n)) = (Finset.Iio k).map (S.orderEmbOfFin rfl).toEmbedding := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨l, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact h1
      exact ⟨l, (S.orderEmbOfFin rfl).lt_iff_lt.1 h2, rfl⟩
    · rintro ⟨l, h1, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem _ _ _, (S.orderEmbOfFin rfl).lt_iff_lt.2 h1⟩
  rw [Finset.coe_orderIsoOfFin_apply, place, h, Finset.card_map, Fin.card_Iio]

private theorem orderIso_place {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) : (S.orderIsoOfFin rfl ⟨place S i, place_lt hi⟩ : Fin n) = i := by
  obtain ⟨k, hk⟩ := (S.orderIsoOfFin rfl).surjective ⟨i, hi⟩
  have h : (S.orderIsoOfFin rfl k : Fin n) = i := congrArg Subtype.val hk
  have h2 : (⟨place S i, place_lt hi⟩ : Fin #S) = k := Fin.ext (by rw [← place_orderIso S k, h])
  rw [h2, h]

/-! ### The configurations of the two factors -/

/-- The points of `x` with labels in `S`, and the point `a` at the end. -/
private def side (S : Finset (Fin n)) (x : Fin n → Site) (a : Site) : Fin (#S + 1) → Site := listSubset S rfl (attachSite (fun i : S => x i) a)

private theorem side_castSucc (S : Finset (Fin n)) (x : Fin n → Site) (a : Site) (k : Fin #S) : side S x a k.castSucc = x (S.orderIsoOfFin rfl k) := by
  have h : (k.castSucc : Fin (#S + 1)).val < #S := k.isLt
  rw [side, listSubset, dite_eq_left h]
  rfl

private theorem side_last (S : Finset (Fin n)) (x : Fin n → Site) (a : Site) : side S x a (Fin.last _) = a := by
  have h : ¬(Fin.last #S).val < #S := lt_irrefl _
  rw [side, listSubset, dite_eq_right h]
  rfl

private theorem side_place {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Fin n → Site) (a : Site) : side S x a (⟨place S i, place_lt hi⟩ : Fin #S).castSucc = x i := by
  rw [side_castSucc, orderIso_place hi]

private theorem side_add (S : Finset (Fin n)) (x : Fin n → Site) (a c : Site) : side S (fun i => x i + c) (a + c) = fun k => side S x a k + c := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [side_last]
  · simp only [side_castSucc]

/-- The points of the join, for sites. -/
private def joinSites (B : Finset (Fin n)) (y : Fin (#B + 1) → Site) (y' : Fin (#Bᶜ + 1) → Site) (v : Site) : Fin n → Site := fun i =>
  if h : i ∈ B then y (⟨place B i, place_lt h⟩ : Fin #B).castSucc - y (Fin.last _)
  else v + (y' (⟨place Bᶜ i, place_lt (Finset.mem_compl.2 h)⟩ : Fin #Bᶜ).castSucc - y' (Fin.last _))

private theorem joinPoints_scaled (R : ℝ) (B : Finset (Fin n)) (y : Fin (#B + 1) → Site) (y' : Fin (#Bᶜ + 1) → Site) (v : Site) :
    joinPoints B (fun k => scaledSite R (y k)) (fun k => scaledSite R (y' k)) (scaledSite R v) = fun i => scaledSite R (joinSites B y y' v i) := by
  have hl {l : ℕ} (z : Fin (l + 1) → Space) : pointAt z (l + 1 - 1) = z (Fin.last _) := dite_eq_left (Nat.lt_succ_self l)
  have hp {l k : ℕ} (z : Fin (l + 1) → Space) (h : k < l) : pointAt z k = z (⟨k, h⟩ : Fin l).castSucc := dite_eq_left (h.trans (Nat.lt_succ_self l))
  funext i
  by_cases hi : i ∈ B
  · have h1 : #{j ∈ B | j < i} < #B := place_lt hi
    simp only [joinPoints, joinSites, hi, ite_true, dite_true, hl, scaledSite_sub]
    rw [hp _ h1]
    rfl
  · have h1 : #{j ∈ Bᶜ | j < i} < #Bᶜ := place_lt (Finset.mem_compl.2 hi)
    simp only [joinPoints, joinSites, hi, ite_false, dite_false, hl, scaledSite_sub, scaledSite_add]
    rw [hp _ h1]
    rfl

private theorem side_join_left (B : Finset (Fin n)) (y : Fin (#B + 1) → Site) (y' : Fin (#Bᶜ + 1) → Site) (v c : Site) :
    side B (fun i => joinSites B y y' v i + c) c = fun k => y k + (c - y (Fin.last _)) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [side_last]; abel
  · have h : (B.orderIsoOfFin rfl k : Fin n) ∈ B := (B.orderIsoOfFin rfl k).2
    rw [side_castSucc, joinSites, dite_eq_left h]
    simp only [place_orderIso]
    abel

private theorem side_join_right (B : Finset (Fin n)) (y : Fin (#B + 1) → Site) (y' : Fin (#Bᶜ + 1) → Site) (v c : Site) :
    side Bᶜ (fun i => joinSites B y y' v i + c) (v + c) = fun k => y' k + (v + c - y' (Fin.last _)) := by
  funext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [side_last]; abel
  · have h : (Bᶜ.orderIsoOfFin rfl k : Fin n) ∉ B := Finset.mem_compl.1 (Bᶜ.orderIsoOfFin rfl k).2
    rw [side_castSucc, joinSites, dite_eq_right h]
    simp only [place_orderIso]
    abel

private theorem join_sides (B : Finset (Fin n)) (x : Fin n → Site) (a b : Site) (i : Fin n) :
    joinSites B (pinSite (side B x a)).1 (pinSite (side Bᶜ x b)).1 (b - a) i = x i + -a := by
  unfold joinSites
  split_ifs with hi
  · simp only [pinSite_apply, side_last]
    rw [side_place hi]
    abel
  · simp only [pinSite_apply, side_last]
    rw [side_place (Finset.mem_compl.2 hi)]
    abel

/-! ### The bijection -/

variable {m : ℕ}

/-- The displacement `v` and the two configurations, against the points of the join and the positions of the removed points `a` and `b`. -/
private def joinEquiv (B : Finset (Fin (m + 1))) :
    Site × (PinnedFamily Site (#B + 1) × PinnedFamily Site (#Bᶜ + 1)) ≃ PinnedFamily Site (m + 1) × (Site × Site) where
  toFun k := (pinSite (joinSites B k.2.1.1 k.2.2.1 k.1), (-joinSites B k.2.1.1 k.2.2.1 k.1 0, k.1 - joinSites B k.2.1.1 k.2.2.1 k.1 0))
  invFun k := (k.2.2 - k.2.1, (pinSite (side B k.1.1 k.2.1), pinSite (side Bᶜ k.1.1 k.2.2)))
  left_inv := by
    rintro ⟨v, y, y'⟩
    have h : (pinSite (joinSites B y.1 y'.1 v)).1 = fun i => joinSites B y.1 y'.1 v i + -joinSites B y.1 y'.1 v 0 := by
      funext i
      rw [pinSite_apply, sub_eq_add_neg]
    refine Prod.ext ?_ (Prod.ext (pinSite_eq (-joinSites B y.1 y'.1 v 0 - y.1 (Fin.last _)) fun k => ?_)
      (pinSite_eq (v + -joinSites B y.1 y'.1 v 0 - y'.1 (Fin.last _)) fun k => ?_))
    · dsimp only; abel
    · dsimp only; rw [h, side_join_left]
    · dsimp only; rw [h, sub_eq_add_neg v, side_join_right]
  right_inv := by
    rintro ⟨x, a, b⟩
    refine Prod.ext (pinSite_eq (-a) (join_sides B x.1 a b)) (Prod.ext ?_ ?_)
    · dsimp only; rw [join_sides, pinned_zero]; abel
    · dsimp only; rw [join_sides, pinned_zero]; abel

private theorem smoothingKernel_neg (R : ℝ) (x : Site) : smoothingKernel R (-x) = smoothingKernel R x := by
  have h (p : Space) : momentumDot p (-x) = -momentumDot p x := by simp [momentumDot]
  simp only [smoothingKernel, heatKernel, laplaceKernel, h, Real.cos_neg]

private theorem join_operation_aux (R : ℝ) (B : Finset (Fin (m + 1))) (w : (Fin (#B + 1) → Site) → ℝ) (w' : (Fin (#Bᶜ + 1) → Site) → ℝ) (hw : IsShapeWeight w)
    (hw' : IsShapeWeight w') :
    IsShapeWeight (joinShape R B (fun x => w (listSubset B rfl x)) fun x => w' (listSubset Bᶜ rfl x)) ∧
      latticeMeasure R (joinShape R B (fun x => w (listSubset B rfl x)) fun x => w' (listSubset Bᶜ rfl x)) =
        (signedJoin (latticeHeatLaw R) B (latticeMeasure R w) (latticeMeasure R w')).map pinConfig := by
  have hs := summable_mul_abs (summable_smoothingKernel R) (summable_mul_abs hw.2 hw'.2)
  have h1 : signedJoin (latticeHeatLaw R) B (latticeMeasure R w) (latticeMeasure R w') = _ := atoms_join R B hw.2 hw'.2 (fun y k => scaledSite R (y.1 k)) fun y k => scaledSite R (y.1 k)
  rw [h1, atoms_map hs _ measurable_pinConfig]
  refine operation_eq R (fun x (p : Site × Site) => smoothingKernel R (p.1 - p.2) * (w (side B x p.1) * w' (side Bᶜ x p.2)))
    (fun c => ⟨(Equiv.addRight c).prodCongr (Equiv.addRight c), fun x p => ?_⟩) hs _ (joinEquiv B) (fun k => ?_) fun k => ?_
  · simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.coe_addRight, add_sub_add_right_eq_sub, side_add, hw.1, hw'.1]
  · have h := (joinEquiv B).symm_apply_apply k
    have e1 : ((joinEquiv B) k).2.2 - ((joinEquiv B) k).2.1 = k.1 := congrArg Prod.fst h
    have e2 : pinSite (side B ((joinEquiv B) k).1.1 ((joinEquiv B) k).2.1) = k.2.1 := congrArg (fun p => p.2.1) h
    have e3 : pinSite (side Bᶜ ((joinEquiv B) k).1.1 ((joinEquiv B) k).2.2) = k.2.2 := congrArg (fun p => p.2.2) h
    rw [← shift_pinSite hw.1 (side B _ _), ← shift_pinSite hw'.1 (side Bᶜ _ _), e2, e3, ← smoothingKernel_neg R (_ - _), neg_sub, e1]
  · rw [joinPoints_scaled]
    exact pinConfig_scaled R _

public theorem join_operation (R : ℝ) {l l' : ℕ} (B : Finset (Fin (m + 1))) (h : #B + 1 = l) (h' : #Bᶜ + 1 = l') (w : (Fin l → Site) → ℝ) (w' : (Fin l' → Site) → ℝ)
    (hw : IsShapeWeight w) (hw' : IsShapeWeight w') :
    IsShapeWeight (joinShape R B (fun x => w (listSubset B h x)) fun x => w' (listSubset Bᶜ h' x)) ∧
      latticeMeasure R (joinShape R B (fun x => w (listSubset B h x)) fun x => w' (listSubset Bᶜ h' x)) =
        (signedJoin (latticeHeatLaw R) B (latticeMeasure R w) (latticeMeasure R w')).map pinConfig := by
  subst h h'
  exact join_operation_aux R B w w' hw hw'

end Phi44Eps.Proofs.LatticeOps
