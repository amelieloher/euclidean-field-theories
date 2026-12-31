module

public import Phi44.Statements.S7b.CumulantBounds
public import Phi44.Statements.Foundations.Fnd.Cumulants
public import Phi44.Statements.Foundations.S7b.CumulantCalculus
public import Phi44.Proofs.S7.Coercive.Geometry
import Phi44.Proofs.S1011.Chains.Partitions
import Phi44.Proofs.S1011.Chains.BlockFactors
import Phi44.Proofs.S1011.Chains.BlockEnvelope
import Phi44.Proofs.S1011.Chains.PartitionEnvelope
import Phi44.Proofs.S7b.Ord5.Algebra
import Phi44.Proofs.S7b.Calc.Parameter

/-! The connected-partition estimate for triples with a product in one slot
(paper lines 3519–3523). -/

open Finset MeasureTheory Real
open scoped Matrix

namespace Phi44.Proofs

variable {b n : ℕ} [NeZero b] [NeZero n]

/-- A uniform upper bound for the number of partitions of up to six variables. -/
@[expose] public noncomputable def chainsPartitionCount : ℝ := by
  classical
  exact ∑ m ∈ range 7, (Fintype.card (Finpartition (univ : Finset (Fin m))) : ℝ)

private theorem chains_partition_count_le {m : ℕ} (hm : m ≤ 6) :
    (Fintype.card (Finpartition (univ : Finset (Fin m))) : ℝ) ≤ chainsPartitionCount := by
  classical
  unfold chainsPartitionCount
  exact single_le_sum (f := fun m => (Fintype.card (Finpartition (univ : Finset (Fin m))) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_range.mpr (by omega))

/-- The blockwise bound implies one coarse envelope for a connected cumulant
expansion. The distinguished group supplies a fixed site in every block.
If a factor is marked, its coarse site supplies the localization in the output. -/
public theorem chains_connected_envelope (hLS : LeonovShiryaev.Stmt)
    {Y : Type} [Fintype Y] {m : ℕ} (hm : m ≤ 6) {V : TorusField (b * n) → ℝ} {c r C L : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hL : 0 ≤ L)
    (β : Fin m → Fin 3)
    (hβ : ∀ i j, β i = β j → β i ≠ 0 → i = j)
    (hcard : (univ.filter (fun i => β i = 0)).card ≤ 4)
    (hProb : ∀ p : TorusField n, IsProbabilityMeasure (conditionalLaw b V p))
    (hExp : ∀ (p : TorusField n) (a : ℝ),
      Integrable (fun φ => exp (a * ‖φ‖)) (conditionalLaw b V p))
    (hEst : ∀ l k : ℕ, 1 ≤ l → l ≤ 6 → 1 ≤ k → k ≤ 5 →
      ∀ (n' : Fin l → ℕ) (e : (Σ j, Fin (n' j)) ≃ Fin k) (s : Fin l → ℝ)
      (F : (j : Fin l) → TorusField (b * n) → (Fin (n' j) → TorusSite (b * n)) → ℝ)
      (A : Fin k → Matrix (TorusSite (b * n)) (TorusSite n) ℝ),
      (∀ j, IsLocalFactor r 1 (s j) 1 (F j)) →
      (∀ i x y, |A i x y| ≤ exp (-c * torusDist x (scaleSite b y) / b)) →
      ∀ (p : TorusField n) (y : Fin k → TorusSite n),
      |jointCumulant (conditionalLaw b V p) (contractedFactor e A y F)| ≤
        C * (∏ j, s j) * envGrowth (cumulantRate c l k) 1 y p)
    (G : Y → Fin m → TorusField (b * n) → ℝ)
    (hGrowth : ∀ y i, HasExpGrowth (G y i))
    (s : Fin m → ℝ) (hs : ∀ i, 0 ≤ s i)
    (indexed : Fin m → Bool) (hind : (univ.filter (fun j => indexed j)).card ≤ 5)
    (A : Fin m → Matrix (TorusSite (b * n)) (TorusSite n) ℝ)
    (loc : Y → Fin m → TorusSite n)
    (hA : ∀ j, indexed j → ∀ x z, |A j x z| ≤ exp (-c * torusDist x (scaleSite b z) / b))
    (hField : ∀ j, indexed j → ∀ y φ, G y j φ = s j * ∑ x, φ x * A j x (loc y j))
    (hScalar : ∀ j, ¬indexed j → ∀ y,
      IsLocalFactor r 1 (s j) (1 : TorusField (b * n)) (fun φ (_ : Fin 0 → TorusSite (b * n)) => G y j φ))
    (anchor : Fin m → TorusSite n)
    (hAnchor : ∀ j, β j = 0 → indexed j ∧ ∀ y, loc y j = anchor j)
    (marked : Option (Fin m)) (markSite : Y → TorusSite n)
    (hMark : ∀ j, marked = some j → indexed j ∧ ∀ y, loc y j = markSite y)
    (hLsum : (marked = none → (Fintype.card Y : ℝ) ≤ L) ∧
      (∀ j, marked = some j → ∀ x, ∑ y, exp (-(c / 144 / 4) * torusDist x (markSite y)) ≤ L)) :
    let M := max 1 (coerciveExpMass (c / 144 / 4))
    let C' := max 1 (C * coerciveExpMass (c / 144 / 4))
    ∃ f : Y → TorusSite n → ℝ, (∀ y u, 0 ≤ f y u) ∧
      (∑ y, ∑ u, f y u) ≤ chainsPartitionCount * (C' ^ 4 * (4 * M ^ 4) * L) ∧
      ∀ y p, |jointCumulant (conditionalLaw b V p)
        (fun j : Fin 3 => fun φ => ∏ i ∈ univ.filter (fun i => β i = j), G y i φ)| ≤
        (∏ i, s i) * ∑ u, f y u * exp (4 * |p u|) := by
  classical
  let t := c / 144
  let R := coerciveExpMass (t / 4)
  let M := max 1 R
  let C' := max 1 (C * R)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : 0 < t / 4 := by positivity
  have hR : 0 < R := coerciveExpMass_pos ht'
  let PSet := (univ : Finset (Finpartition (univ : Finset (Fin m)))).filter (ConnectsGroups β)
  have hLocal (part : PSet) :
      ∃ g : Y → TorusSite n → ℝ, (∀ y u, 0 ≤ g y u) ∧
        (∑ y, ∑ u, g y u) ≤ C' ^ 4 * (4 * M ^ 4) * L ∧
        ∀ y p, |∏ P ∈ part.val.parts, jointCumulant (conditionalLaw b V p) (fun i : P => G y i)| ≤
          (∏ i, s i) * ∑ u, g y u * exp (4 * |p u|) := by
    have hp := (mem_filter.mp part.property).2
    have hm₀ : 0 < m := by
      by_contra! h
      have hm' : m = 0 := by omega
      subst m
      have hh := hp ({0} : Finset (Fin 3)) (fun P hP => Or.inl fun i _ => i.elim0)
      rcases hh with hh | hh
      · simp at hh
      · have : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) := by rw [hh]; exact mem_univ _
        simp at this
    have : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
    have ha : (univ : Finset (Fin m)) ≠ ∅ := univ_nonempty.ne_empty
    have hpart₀ := part.val.parts_nonempty ha
    have hpart₄ := (chains_connected_card_parts β 0 hβ part.val hp).trans hcard
    choose i₀ hi₀ hβ₀ using fun (P : part.val.parts) =>
      chains_connected_part β 0 hβ part.val hp P.property
    let x (P : part.val.parts) := anchor (i₀ P)
    let q (P : part.val.parts) (u : TorusSite n) := exp (-(t / 4) * torusDist (x P) u)
    let w (P : part.val.parts) (y : Y) :=
      if ∃ j ∈ P.val, marked = some j then exp (-(t / 4) * torusDist (x P) (markSite y)) else 1
    have hqM (P) : ∑ u, q P u ≤ M := (coercive_sum_exp (t / 4) ht' (x P)).trans (le_max_right _ _)
    have hw (P y) : 0 ≤ w P y := by unfold w; split_ifs <;> positivity
    have hw₁ (P y) : w P y ≤ 1 := by
      unfold w
      split_ifs
      · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht'.le)
          (coercive_dist_nonneg _ _))
      · exact le_rfl
    have hwL : ∑ y, ∏ P, w P y ≤ L := by
      cases hmk : marked with
      | none =>
        have hw' (P y) : w P y = 1 := by simp [w, hmk]
        simp only [hw', prod_const_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
        exact hLsum.1 hmk
      | some j =>
        obtain ⟨P, hP, hj⟩ := part.val.exists_mem (mem_univ j)
        let P' : part.val.parts := ⟨P, hP⟩
        refine (sum_le_sum (fun y _ => ?_)).trans (hLsum.2 j hmk (x P'))
        calc
          _ ≤ ∏ Q : part.val.parts, if Q = P' then w P' y else 1 := by
            refine prod_le_prod₀ (fun Q _ => hw Q y) (fun Q _ => ?_)
            split_ifs with h
            · rw [h]
            · exact hw₁ Q y
          _ = _ := by
            simp only [prod_ite_eq', mem_univ, ite_true]
            exact ite_eq_left ⟨j, hj, hmk⟩
    refine chains_partition_product_envelope part.val hpart₀ hpart₄ G
      (le_max_left _ _) (le_max_left _ _) hL s hs q (fun _ _ => exp_nonneg _) hqM w hw hwL ?_
    intro P y p
    have : Nonempty P.val := (part.val.nonempty_of_mem_parts P.property).to_subtype
    let indexed' (j : P.val) := indexed j
    have hi (j : P.val) (hj : indexed' j) : j.val ∈ univ.filter fun k => indexed k :=
      mem_filter.mpr ⟨mem_univ _, hj⟩
    let iP : P.val := ⟨i₀ P, hi₀ P⟩
    have hI : indexed' iP := (hAnchor (i₀ P) (hβ₀ P)).1
    have hl : 1 ≤ Fintype.card P.val := Fintype.card_pos
    have hl' : Fintype.card P.val ≤ 6 := by
      simpa only [Fintype.card_coe, card_univ, Fintype.card_fin] using
        (card_le_card (subset_univ P.val)).trans (show (univ : Finset (Fin m)).card ≤ 6 by simpa using hm)
    have hk : 1 ≤ (univ.filter (fun j : P.val => indexed' j)).card :=
      card_pos.mpr ⟨iP, mem_filter.mpr ⟨mem_univ _, hI⟩⟩
    have hk' : (univ.filter (fun j : P.val => indexed' j)).card ≤ 5 :=
      (card_le_card_of_injOn Subtype.val (fun j hj => hi j (mem_filter.mp hj).2)
        (fun _ _ _ _ he => Subtype.ext he)).trans hind
    have hmP : HasJointMoments (conditionalLaw b V p) (fun j : P.val => G y j) :=
      fun Q => calcExpGrowth_integrable (hExp p) (calcExpGrowth_prod (fun j : P.val => G y j) (fun j => hGrowth y j) Q)
    obtain ⟨ys, hys, hCumul⟩ := chains_block_local_bound p indexed'
      (fun l k hel hek n' e s F A hF hA y' =>
        hEst l k (hel.symm ▸ hl) (hel.symm ▸ hl') (hek.symm ▸ hk) (hek.symm ▸ hk')
          n' e s F A hF hA p y')
      (fun j => G y j) (fun j => s j) (fun j => hs j)
      (fun j => A j) (fun j => loc y j) (fun j hj => hA j hj)
      (fun j hj => hField j hj y) (fun j hj => hScalar j hj y)
      (hProb p) hmP
    obtain ⟨i, hi⟩ := hys iP hI
    have hxi : ys i = x P := hi.trans ((hAnchor (i₀ P) (hβ₀ P)).2 y)
    have hloc : ∃ j, exp (- (t / 4) * torusDist (ys i) (ys j)) = w P y := by
      by_cases hh : ∃ j ∈ P.val, marked = some j
      · obtain ⟨j, hj, hj'⟩ := hh
        obtain ⟨l, hl⟩ := hys ⟨j, hj⟩ (hMark j hj').1
        exact ⟨l, by rw [hxi, hl, (hMark j hj').2 y]; exact (ite_eq_left ⟨j, hj, hj'⟩).symm⟩
      · exact ⟨i, by simp only [w, ite_eq_right hh, torusDist, cdist, sub_self, ZMod.val_zero,
          min_self, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero, Real.sqrt_zero,
          mul_zero, Real.exp_zero]⟩
    obtain ⟨j, hj⟩ := hloc
    have henv := chains_block_envelope ht (chains_cumulant_rate_lower hc hl hl' hk') ys i j p
    rw [hj, hxi] at henv
    have hnon : 0 ≤ ∏ j : P.val, s j := prod_nonneg fun j _ => hs j
    refine hCumul.trans ((mul_le_mul_of_nonneg_left henv (mul_nonneg hC.le hnon)).trans ?_)
    rw [show (C * ∏ j : P.val, s j) * (R * w P y * ∑ u, q P u * exp |p u|) =
      (C * R) * (∏ j : P.val, s j) * w P y * ∑ u, q P u * exp |p u| by ring]
    have hpEq : (∏ j : P.val, s j) = ∏ j ∈ P.val, s j := prod_attach P.val s
    rw [← hpEq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 (C * R)) hnon) (hw P y))
      (sum_nonneg fun u _ => mul_nonneg (exp_nonneg _) (exp_nonneg (|p u|)))
  choose g hG₀ hGmass hGb using hLocal
  let f (y : Y) (u : TorusSite n) := ∑ part : PSet, g part y u
  refine ⟨f, fun y u => sum_nonneg fun P _ => hG₀ P y u, ?_, ?_⟩
  · have hh : ∑ y, ∑ u, f y u = ∑ P : PSet, ∑ y, ∑ u, g P y u := by
      unfold f
      calc
        _ = ∑ y, ∑ P : PSet, ∑ u, g P y u := sum_congr rfl fun _ _ => sum_comm
        _ = _ := sum_comm
    rw [hh]
    have hcard' : (Fintype.card PSet : ℝ) ≤ chainsPartitionCount := by
      rw [Fintype.card_coe]
      have hcardP : PSet.card ≤ Fintype.card (Finpartition (univ : Finset (Fin m))) := by
        unfold PSet
        exact (card_filter_le _ _).trans (by rw [card_univ])
      exact (show (PSet.card : ℝ) ≤ _ by exact_mod_cast hcardP).trans (chains_partition_count_le hm)
    exact (sum_le_sum fun P _ => hGmass P).trans (by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard' (by positivity))
  · intro y p
    have := hProb p
    rw [hLS _ (conditionalLaw b V p) m 3 (G y) β (by decide)
      (fun i => ordFive_memLp (hExp p) (hGrowth y i))]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_attach]
    calc
      _ ≤ ∑ P : PSet, (∏ i, s i) * ∑ u, g P y u * exp (4 * |p u|) :=
        sum_le_sum fun P _ => hGb P y p
      _ = _ := by simp only [f, Finset.mul_sum, Finset.sum_mul]; rw [sum_comm]

end Phi44.Proofs
