module

public import SigmaModel.Proofs.Cal.PieceGeometry.Sphere
public import SigmaModel.Proofs.Cal.PieceGeometry.Face
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# CalPieceGeometry: l.cal.sampling/fill, geometry, P2:L4567, L4596–4604

Every admissible piece boundary has a filling with room. A product of small balls around it
has weight one, which bounds `pieceZ` below. The Borel filling is the first member of a dense
sequence with positive weight.
-/

public section

open MeasureTheory Metric
open scoped NNReal

namespace SigmaModel.CalPieceGeometry

open Compact Cal ProbPath

noncomputable section

section Weight

variable {a b n : ℕ} (K : ℕ) (a₂ : ℝ) (cut : PassProfile 1 2)

private theorem pieceWeight_nonneg (q : Config (Box a b) n) : 0 ≤ pieceWeight K a₂ cut q :=
  Finset.prod_nonneg fun _ _ => (cut.bounds _).1

private theorem pieceWeight_le_one (q : Config (Box a b) n) : pieceWeight K a₂ cut q ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (cut.bounds _).1) fun _ _ => (cut.bounds _).2

private theorem continuous_weight_fill {X : Type*} [TopologicalSpace X]
    {v : X → Config (boundary a b) n} {u : X → Config (Box a b) n}
    (hv : Continuous v) (hu : Continuous u) :
    Continuous fun p => pieceWeight K a₂ cut (fill (v p) (u p)) := by
  have hfill (z : Box a b) : Continuous fun p => (fill (v p) (u p) z : Amb n) := by
    refine continuous_subtype_val.comp ?_
    by_cases h : z ∈ boundary a b
    · simp only [fill, dite_eq_left h]
      exact (continuous_apply _).comp hv
    · simp only [fill, dite_eq_right h]
      exact (continuous_apply _).comp hu
  have hc := cut.smooth.continuous
  unfold pieceWeight
  refine continuous_finsetProd _ fun e _ => hc.comp ?_
  exact (continuous_const.mul ((hfill e.1).sub (hfill e.2)).norm).div_const _

/-- A filling with room `1/K` on every bond: all nearby fields have weight one. -/
private theorem weight_eq_one (hK : 0 < K) (hd : 0 < if b = 0 then 8 else a₂)
    (v : Config (boundary a b) n) (q u : Config (Box a b) n)
    (hbd : ∀ x : boundary a b, q x.val = v x)
    (hq : ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ ((if b = 0 then 8 else a₂) - 2) / K)
    (hu : ∀ x, dist (u x) (q x) ≤ 1 / (K : ℝ)) :
    pieceWeight K a₂ cut (fill v u) = 1 := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hfill (x : Box a b) : dist (fill v u x) (q x) ≤ 1 / (K : ℝ) := by
    unfold fill
    split_ifs with h
    · rw [hbd ⟨x, h⟩, dist_self]
      positivity
    · exact hu x
  refine Finset.prod_eq_one fun e he => cut.one _ ?_
  have hedge : probRectEdge e.1 e.2 := by
    rcases (Finset.mem_filter.1 he).2.1 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.2, h.1⟩
  rw [div_le_one₀ hd]
  change (K : ℝ) * ‖(fill v u e.1 : Amb n) - (fill v u e.2 : Amb n)‖ ≤ _
  rw [← dist_eq_norm]
  change (K : ℝ) * dist (fill v u e.1) (fill v u e.2) ≤ _
  have h := dist_triangle4_right (fill v u e.1) (fill v u e.2) (q e.1) (q e.2)
  have h' : dist (fill v u e.1) (fill v u e.2) ≤ (if b = 0 then 8 else a₂) / K := by
    refine h.trans ((add_le_add (add_le_add (hfill _) (hfill _)) (hq _ _ hedge)).trans_eq ?_)
    ring
  rw [le_div_iff₀ hK'] at h'
  linarith

/-- The normaliser is bounded below by the volume of the balls around a filling with room. -/
private theorem pieceZ_lower (hn : 0 < n) (hK : 0 < K) (hd : 0 < if b = 0 then 8 else a₂)
    (v : Config (boundary a b) n) (q : Config (Box a b) n)
    (hbd : ∀ x : boundary a b, q x.val = v x)
    (hq : ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ ((if b = 0 then 8 else a₂) - 2) / K)
    {c : ℝ} (hc : 0 ≤ c) (hball : ∀ p : Sph n, c ≤ (sphUnif n).real (closedBall p (1 / K))) :
    c ^ Fintype.card (Box a b) ≤ pieceZ K a₂ cut v := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Box a b) n) := by unfold productUnif; infer_instance
  set S : Set (Config (Box a b) n) := Set.univ.pi fun x => closedBall (q x) (1 / K) with hS
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  have hcont : Continuous fun u => pieceWeight K a₂ cut (fill v u) :=
    continuous_weight_fill K a₂ cut continuous_const continuous_id
  have hint : Integrable (fun u => pieceWeight K a₂ cut (fill v u)) (productUnif (Box a b) n) :=
    ReflectionNeighbour.compact_integrable hcont
  have hSc : c ^ Fintype.card (Box a b) ≤ (productUnif (Box a b) n).real S := by
    have h : (productUnif (Box a b) n).real S =
        ∏ x, (sphUnif n).real (closedBall (q x) (1 / K)) := by
      simp only [measureReal_def, hS, productUnif, Measure.pi_pi, ENNReal.toReal_prod]
    rw [h, ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hc) fun x _ => hball _
  refine hSc.trans ?_
  rw [← integral_indicator_one hSm]
  refine integral_mono ((integrable_const 1).indicator hSm) hint fun u => ?_
  refine Set.indicator_le' (fun u hu => ?_) (fun u _ => pieceWeight_nonneg K a₂ cut _) u
  exact (weight_eq_one K a₂ cut hK hd v q u hbd hq
    fun x => mem_closedBall.1 (hu x (Set.mem_univ x))).ge

private theorem pieceZ_le_one (hn : 0 < n) (v : Config (boundary a b) n) :
    pieceZ K a₂ cut v ≤ 1 := by
  have := isProbabilityMeasure_sphUnif hn
  have : IsProbabilityMeasure (productUnif (Box a b) n) := by unfold productUnif; infer_instance
  have hcont : Continuous fun u => pieceWeight K a₂ cut (fill v u) :=
    continuous_weight_fill K a₂ cut continuous_const continuous_id
  refine (integral_mono (ReflectionNeighbour.compact_integrable hcont) (integrable_const 1)
    fun u => pieceWeight_le_one K a₂ cut _).trans_eq ?_
  simp

/-- A Borel choice of filling of positive weight, wherever a filling with room exists. -/
private theorem borel_filling (hn : 0 < n) :
    ∃ g : Config (boundary a b) n → Config (Box a b) n, Measurable g ∧
      ∀ v, (∃ u, 0 < pieceWeight K a₂ cut (fill v u)) →
        0 < pieceWeight K a₂ cut (fill v (g v)) := by
  classical
  have : Nonempty (Sph n) := ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩⟩
  set d := TopologicalSpace.denseSeq (Config (Box a b) n) with hd
  have hcont (u : Config (Box a b) n) :
      Continuous fun v : Config (boundary a b) n => pieceWeight K a₂ cut (fill v u) :=
    continuous_weight_fill K a₂ cut continuous_id continuous_const
  let P (v : Config (boundary a b) n) (k : ℕ) : Prop :=
    0 < pieceWeight K a₂ cut (fill v (d k)) ∨ ¬ ∃ j, 0 < pieceWeight K a₂ cut (fill v (d j))
  have hP (v) : ∃ k, P v k := by
    by_cases h : ∃ j, 0 < pieceWeight K a₂ cut (fill v (d j))
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl hj⟩
    · exact ⟨0, Or.inr h⟩
  have hopen (k : ℕ) :
      MeasurableSet {v : Config (boundary a b) n | 0 < pieceWeight K a₂ cut (fill v (d k))} :=
    (isOpen_lt continuous_const (hcont _)).measurableSet
  have hPm (k : ℕ) : MeasurableSet {v | P v k} := by
    refine (hopen k).union (MeasurableSet.compl ?_)
    refine Eq.subst (motive := MeasurableSet) (Set.ext fun v => ?_) (MeasurableSet.iUnion hopen)
    exact Set.mem_iUnion
  refine ⟨fun v => d (Nat.find (hP v)),
    (measurable_from_nat (f := d)).comp (measurable_find hP hPm), fun v ⟨u, hu⟩ => ?_⟩
  have hex : ∃ j, 0 < pieceWeight K a₂ cut (fill v (d j)) := by
    have hc : Continuous fun u => pieceWeight K a₂ cut (fill v u) :=
      continuous_weight_fill K a₂ cut continuous_const continuous_id
    exact (TopologicalSpace.denseRange_denseSeq _).exists_mem_open
      (isOpen_lt continuous_const hc) ⟨u, hu⟩
  exact (Nat.find_spec (hP v)).resolve_right (not_not_intro hex)

end Weight

/-- A side is filled along a great circle. -/
private theorem exists_side_filling {a n K : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (hKa : K ≤ a)
    (v : Config (boundary a 0) n) :
    ∃ q : Config (Box a 0) n, (∀ x : boundary a 0, q x.val = v x) ∧
      ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ Real.pi / K := by
  have ha : 0 < a := hK.trans_le hKa
  have h0 : ((0, 0) : Box a 0) ∈ boundary a 0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩
  have h1 : ((Fin.last a, 0) : Box a 0) ∈ boundary a 0 :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩
  obtain ⟨γ, hγ0, hγa, hγ⟩ := exists_sphere_chain hn (v ⟨_, h0⟩) (v ⟨_, h1⟩) ha
  refine ⟨fun x => γ x.1.val, ?_, fun x y hxy => ?_⟩
  · rintro ⟨⟨i, j⟩, hx⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rcases (Finset.mem_filter.1 hx).2 with h | h | h
    · obtain rfl : i = 0 := Fin.ext h
      exact hγ0
    · obtain rfl : i = Fin.last a := Fin.ext h
      exact hγa
    · exact absurd h.1 (lt_irrefl 0)
  · rcases hxy with ⟨h, -⟩ | ⟨h, -⟩
    · dsimp only
      rw [← h]
      exact (hγ _).trans (div_le_div_of_nonneg_left Real.pi_pos.le (by exact_mod_cast hK)
        (by exact_mod_cast hKa))
    · have := x.2.isLt
      have := y.2.isLt
      omega

end

end SigmaModel.CalPieceGeometry

namespace SigmaModel

open Compact Cal ProbPath CalPieceGeometry

/-- Filling with room, P2:L4596–4602. -/
theorem CalPieceGeometry.proof : CalPieceGeometry.Stmt := by
  intro n hn
  obtain ⟨B, hB, K₁, hK₁, hface⟩ := exists_face_filling n hn
  refine ⟨B + 10, by linarith, fun a₂ ha₂ => ⟨K₁, by omega, fun K hK cut => ?_⟩⟩
  have hK0 : 0 < K := by omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  have hn0 : 0 < n := by omega
  obtain ⟨c, hc, hball⟩ := exists_pos_le_sphUnif_closedBall hn0
    (r := 1 / (K : ℝ)) (by positivity)
  have := isProbabilityMeasure_sphUnif hn0
  have hc1 : c ≤ 1 :=
    (hball ⟨EuclideanSpace.single ⟨0, hn0⟩ 1, by simp⟩).trans measureReal_le_one
  refine ⟨c ^ ((2 * K + 1) * (2 * K + 1)), pow_pos hc _, fun a b hKa ha2 hb => ?_⟩
  have hd : 0 < if b = 0 then (8 : ℝ) else a₂ := by split_ifs <;> linarith
  have hfill : ∀ v : Config (Cal.boundary a b) n, boundaryAdmissible K v →
      ∃ q : Config (Box a b) n, (∀ x : Cal.boundary a b, q x.val = v x) ∧
        ∀ x y, probRectEdge x y → dist (q x) (q y) ≤ ((if b = 0 then 8 else a₂) - 2) / K := by
    intro v hv
    rcases hb with rfl | ⟨hKb, hb2⟩
    · obtain ⟨q, hbd, hq⟩ := exists_side_filling (by omega) hK0 hKa v
      refine ⟨q, hbd, fun x y h => (hq x y h).trans ?_⟩
      rw [ite_eq_left rfl]
      exact div_le_div_of_nonneg_right (by linarith [Real.pi_le_four]) hK'.le
    · have hb0 : 0 < b := by omega
      have hmem (x : Box a b) : x ∈ Cal.boundary a b ↔ probRectBoundary x := by
        simp [Cal.boundary, probRectBoundary, hb0]
      let e : Sph n := ⟨EuclideanSpace.single ⟨0, hn0⟩ 1, by simp⟩
      let w : Config (Box a b) n := fill v fun _ => e
      have hw (x : Cal.boundary a b) : w x.val = v x := dite_eq_left x.property
      obtain ⟨q, hbd, hq⟩ := hface K a b hK hKa ha2 hKb hb2 w fun x y h hx hy => by
        rw [hw ⟨x, (hmem x).2 hx⟩, hw ⟨y, (hmem y).2 hy⟩]
        change dist (v _ : Amb n) (v _ : Amb n) ≤ _
        rw [dist_eq_norm]
        refine hv _ _ ?_
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.2, h.1⟩
      refine ⟨q, fun x => (hbd _ ((hmem _).1 x.property)).trans (hw x),
        fun x y h => (hq x y h).trans ?_⟩
      rw [ite_eq_right hb0.ne']
      exact div_le_div_of_nonneg_right (by linarith) hK'.le
  refine ⟨fun v hv => ⟨?_, pieceZ_le_one K a₂ cut hn0 v⟩, ?_⟩
  · obtain ⟨q, hbd, hq⟩ := hfill v hv
    refine le_trans ?_ (pieceZ_lower K a₂ cut hn0 hK0 hd v q hbd hq hc.le hball)
    refine pow_le_pow_of_le_one hc.le hc1 ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul (by omega) (by omega)
  · obtain ⟨g, hg, hpos⟩ := borel_filling (a := a) (b := b) K a₂ cut hn0
    refine ⟨g, hg, fun v hv => hpos v ?_⟩
    obtain ⟨q, hbd, hq⟩ := hfill v hv
    refine ⟨q, ?_⟩
    rw [weight_eq_one K a₂ cut hK0 hd v q q hbd hq fun x => by rw [dist_self]; positivity]
    exact one_pos

end SigmaModel
