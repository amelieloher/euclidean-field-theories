module

public import SigmaModel.Proofs.Stiff.RegularPotentialDifference.Precision
public import SigmaModel.Proofs.Hist.PartitionSmooth.Ambient

/-! # Decomposition of the regular potential in RegularPotentialDifference (P2:L2679–2687). -/

public section

open Filter Set SigmaModel.Compact SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.RegularPotentialDifference

noncomputable section

variable {g : Grid} {d : ℕ} {D : ConditionalData g d}

abbrev Field (g : Grid) (d : ℕ) := Config g.X (d+1) × Config g.Y (d+1) → ℝ

@[expose] def lifted (T : Endpoint D) (F : Field g d) (z : EuclidCoords g.X d)
    (p : Joint g d) : ℝ :=
  normalizedExtension (fun W => D.spinLift T.V T.E F W (z+p.2)) (base T+p.1)

private theorem coarse_tendsto (T : Endpoint D) :
    Tendsto (fun p : Joint g d => base T + p.1) (𝓝 0) (𝓝 (base T)) := by
  let f := fun p : Joint g d => base T + p.1
  have hh : Continuous f := continuous_const.add continuous_fst
  have ht : Tendsto f (𝓝 0) (𝓝 (f 0)) := hh.continuousAt.tendsto
  rwa [show f 0 = base T from add_zero _] at ht

private def movingSpin (T : Endpoint D) (z : EuclidCoords g.X d) (x : g.X) (p : Joint g d) :=
  spinAt (predAmbient (D := D) x (base T+p.1)) (shiftedFrame T x p)
    (localCoord D.trunc D.tests.τ true z x p)

private theorem movingSpin_eq (T : Endpoint D) (z : EuclidCoords g.X d) (x : g.X)
    (p : Joint g d) (hn : ∀ y, (base T + p.1) y ≠ 0) :
    movingSpin T z x p =
      D.q (fun y => unitSpin ((base T+p.1) y) (hn y))
        (D.localFrame T.V T.E (fun y => unitSpin ((base T+p.1) y) (hn y))) (z+p.2) x := by
  simp only [movingSpin, ConditionalData.q, localCoord_apply]
  have hf (u : Amb d) : shiftedFrame T x p u =
      D.localFrame T.V T.E (fun y => unitSpin ((base T+p.1) y) (hn y)) x u := by
    change (fun w => ambientFrame T x w u) (base T+p.1) = _
    rw [ambientFrame_apply, normalizedExtension, dite_eq_left hn]
  change Real.sqrt (1 - ‖coord D.trunc D.tests.τ true (euclidSite (z+p.2) x)‖^2) •
    predAmbient (D := D) x (base T+p.1) + shiftedFrame T x p
      (coord D.trunc D.tests.τ true (euclidSite (z+p.2) x)) = _
  rw [hf, predAmbient, normalizedExtension, dite_eq_left hn]
  rfl

private theorem movingSpin_base (T : Endpoint D) (z : EuclidCoords g.X d) (x : g.X) :
    movingSpin T z x 0 = D.q T.V T.E z x := by
  have he : base T + (0 : Joint g d).1 = base T := add_zero _
  have hn : ∀ y, (base T+(0 : Joint g d).1) y ≠ 0 := by
    rw [he]
    exact fun y => CompactMinimumTools.spin_ne_zero (T.V y)
  rw [movingSpin_eq T z x 0 hn]
  have hV : (fun y => unitSpin ((base T+(0 : Joint g d).1) y) (hn y)) = T.V := by
    funext y
    apply Subtype.ext
    change hat ((base T+(0 : Joint g d).1) y) = _
    rw [he]
    exact CompactMinimumTools.hat_coe (T.V y)
  rw [hV, Prod.snd_zero, add_zero]
  unfold ConditionalData.q
  congr 1
  funext a
  rw [← frameMap_apply, frameMap_base]

private theorem movingSpin_smooth (T : Endpoint D) (hτ : 0 < D.tests.τ)
    (hτ₁ : D.tests.τ < 1) (z : EuclidCoords g.X d) (x : g.X) :
    ContDiffAt ℝ (⊤ : ℕ∞) (movingSpin T z x) 0 := by
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Joint g d => base T + p.1) 0 :=
    contDiffAt_const.add contDiffAt_fst
  have he : base T + (0 : Joint g d).1 = base T := add_zero _
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (predAmbient (D := D) x) (base T + (0 : Joint g d).1) :=
    he.symm ▸ predAmbient_smooth T x
  have hp := ContDiffAt.comp (f := fun p : Joint g d => base T + p.1)
    (g := predAmbient (D := D) x) 0 hs h
  have hc := (localCoord_smooth D.trunc hτ true z x).contDiffAt (x := (0 : Joint g d))
  have hpos : 0 < 1 - ‖localCoord D.trunc D.tests.τ true z x 0‖^2 := by
    rw [localCoord_apply]
    exact ConditionalConvexity.one_sub_cut_pos D.trunc hτ hτ₁ _
  exact (((contDiffAt_const.sub (hc.norm_sq ℝ)).sqrt hpos.ne').smul hp).add
    ((shiftedFrame_smooth T x).clm_apply hc)

private theorem normalize_join (F : Field g d)
    (u : g.X → Amb (d+1)) (v : Coarse g d) (hv : ∀ y, v y ≠ 0) :
    normalizedExtension (F ∘ splitState) (Sum.elim u v) =
      normalizedExtension (fun q => F (q, fun y => unitSpin (v y) (hv y))) u := by
  by_cases hu : ∀ x, u x ≠ 0
  · have h : ∀ k, Sum.elim u v k ≠ 0 := fun k => Sum.casesOn k hu hv
    rw [normalizedExtension, dite_eq_left h, normalizedExtension, dite_eq_left hu]
    rfl
  · have h : ¬∀ k, Sum.elim u v k ≠ 0 := fun h => hu (fun x => h (.inl x))
    rw [normalizedExtension, dite_eq_right h, normalizedExtension, dite_eq_right hu]

theorem lifted_smooth (T : Endpoint D) {F : Field g d} {X Y r : ℝ}
    (hF : FieldControl D.tests.τ F X Y r) (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1)
    (hV : T.V ∈ chart (2*D.tests.τ)) (z : EuclidCoords g.X d)
    (hQ : ∃ q : Config g.X (d+1), q ∈ chart D.tests.τ ∧
      ∀ x, (q x : Amb (d+1)) = D.q T.V T.E z x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (lifted T F z) 0 := by
  let φ := fun p : Joint g d => Sum.elim (fun x => movingSpin T z x p) (base T+p.1)
  have hφ : ContDiffAt ℝ (⊤ : ℕ∞) φ 0 := by
    refine contDiffAt_pi.mpr fun k => ?_
    cases k with
    | inl x => exact movingSpin_smooth T hτ hτ₁ z x
    | inr y =>
      change ContDiffAt ℝ (⊤ : ℕ∞) (fun p : Joint g d => base T y + p.1 y) 0
      exact contDiffAt_const.add ((contDiff_apply ℝ (Amb (d+1)) y).contDiffAt.comp 0 contDiffAt_fst)
  let O : Set (g.X ⊕ g.Y → Amb (d+1)) :=
    ambientChart (splitState ⁻¹' (chart D.tests.τ ×ˢ chart (4*D.tests.τ)))
  have ho : IsOpen O := HistoryPartitionSmooth.isOpen_chartSet
    ((CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _))
  obtain ⟨q, hq, he⟩ := hQ
  have hmem : φ 0 ∈ O := by
    have hB : φ 0 = fun k => (joinState (q, T.V) k : Amb (d+1)) := by
      funext k
      cases k with
      | inl x => exact (movingSpin_base T z x).trans (he x).symm
      | inr y =>
        change (base T + (0 : Joint g d).1) y = _
        rw [show base T + (0 : Joint g d).1 = base T from add_zero _]
        rfl
    rw [hB]
    have hV' : T.V ∈ chart (4*D.tests.τ) := fun e => (hV e).trans_le (by linarith)
    exact CompactLocalCentres.ambientChart_coe _ _ ⟨hq, hV'⟩
  have h := (hF.1.contDiffAt (ho.mem_nhds hmem)).comp 0 hφ
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(coarse_tendsto T).eventually (eventually_nonzero T)] with p hp
  rw [lifted, normalizedExtension, dite_eq_left hp]
  change _ = normalizedExtension (F ∘ splitState) (φ p)
  rw [show φ p = Sum.elim (fun x => movingSpin T z x p) (base T+p.1) from rfl,
    normalize_join F _ _ hp]
  unfold ConditionalData.spinLift
  congr 1
  funext x
  exact (movingSpin_eq T z x p hp).symm

private theorem quadTerm_eq (T : Endpoint D) (b : Bool) (z : EuclidCoords g.X d)
    (p : Joint g d) (hn : ∀ y, (base T+p.1) y ≠ 0) :
    let W := fun y => unitSpin ((base T+p.1) y) (hn y)
    quadTerm T b z p =
      D.quad (D.localFrame T.V T.E W)
        (fun x => coord D.trunc D.tests.τ b (euclidSite (z+p.2) x)) := by
  intro W
  have hf (x : g.X) (u : Amb d) : shiftedFrame T x p u = D.localFrame T.V T.E W x u := by
    change (fun w => ambientFrame T x w u) (base T+p.1) = _
    rw [ambientFrame_apply, normalizedExtension, dite_eq_left hn]
  unfold quadTerm ConditionalData.quad
  simp only [pairDot, hf, localCoord_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- Subtract the two regular potentials at common increments. The area term cancels. -/
theorem jet_decomposition (T₀ T₁ : Endpoint D) (hτ : 0 < D.tests.τ) (hτ₁ : D.tests.τ < 1)
    (z : EuclidCoords g.X d) {m : ℕ} (I : Fin m → g.X ⊕ g.Y)
    (v : Fin m → Amb d × Amb (d+1))
    (hs₀ : ContDiffAt ℝ m (lifted T₀ (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) z) 0)
    (hs₁ : ContDiffAt ℝ m (lifted T₁ (fun r => D.incoming.U r.1 + g.Wzero D.φ r.1 r.2) z) 0) :
    let F := fun r : Config g.X (d+1) × Config g.Y (d+1) =>
      D.incoming.U r.1 + g.Wzero D.φ r.1 r.2
    let u := fun i => direction (I i) (v i)
    conditionalJet (D.family T₁.V T₁.E none) T₁.V z I v -
      conditionalJet (D.family T₀.V T₀.E none) T₀.V z I v =
      (conditionalJet (D.spinLift T₁.V T₁.E F) T₁.V z I v -
        conditionalJet (D.spinLift T₀.V T₀.E F) T₀.V z I v) +
      iteratedFDeriv ℝ m (quadTerm T₁ false z - quadTerm T₀ false z) 0 u -
      iteratedFDeriv ℝ m (quadTerm T₁ true z - quadTerm T₀ true z) 0 u := by
  intro F u
  let P := fun (T : Endpoint D) (p : Joint g d) =>
    normalizedExtension (fun W => D.family T.V T.E none W (z+p.2)) (base T+p.1)
  let A := fun p : Joint g d =>
    (∑ x, Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite (z+p.2) x)‖^2)) / (2*D.b)
  have hp (T : Endpoint D) : P T =ᶠ[𝓝 0]
      (lifted T F z + quadTerm T false z - quadTerm T true z) + A := by
    filter_upwards [(coarse_tendsto T).eventually (eventually_nonzero T)] with p hp
    dsimp only [P, Pi.add_apply, Pi.sub_apply]
    rw [lifted, normalizedExtension, dite_eq_left hp, normalizedExtension, dite_eq_left hp,
      quadTerm_eq T false z p hp, quadTerm_eq T true z p hp]
    rfl
  have ha : ContDiffAt ℝ m A 0 := by
    have h (x : g.X) := (localCoord_smooth D.trunc hτ true z x).contDiffAt (x := (0 : Joint g d))
    have hpos (x : g.X) : 0 < 1 - ‖localCoord D.trunc D.tests.τ true z x 0‖^2 := by
      rw [localCoord_apply]
      exact ConditionalConvexity.one_sub_cut_pos D.trunc hτ hτ₁ _
    have hs (x : g.X) : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun p => Real.log (1 - ‖localCoord D.trunc D.tests.τ true z x p‖^2)) 0 :=
      (contDiffAt_const.sub ((h x).norm_sq ℝ)).log (hpos x).ne'
    have hs' (x : g.X) : ContDiffAt ℝ m
        (fun p : Joint g d =>
          Real.log (1 - ‖cutCoord D.trunc D.tests.τ (euclidSite (z+p.2) x)‖^2)) 0 := by
      simpa only [localCoord_apply, coord, ↓reduceIte] using (hs x).of_le (show
        (m : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
    exact (ContDiffAt.sum fun x _ => hs' x).div_const _
  have hq (T : Endpoint D) (b : Bool) : ContDiffAt ℝ m (quadTerm T b z) 0 :=
    (quadTerm_smooth T hτ b z).of_le (by simp)
  have hn (T : Endpoint D) (hs : ContDiffAt ℝ m (lifted T F z) 0) :
      iteratedFDeriv ℝ m (P T) 0 u =
        iteratedFDeriv ℝ m (lifted T F z) 0 u +
        iteratedFDeriv ℝ m (quadTerm T false z) 0 u -
        iteratedFDeriv ℝ m (quadTerm T true z) 0 u + iteratedFDeriv ℝ m A 0 u := by
    have hsa : ContDiffAt ℝ m (lifted T F z + quadTerm T false z) 0 := hs.add (hq T false)
    have hsb : ContDiffAt ℝ m (lifted T F z + quadTerm T false z - quadTerm T true z) 0 :=
      hsa.sub (hq T true)
    rw [((hp T).iteratedFDeriv ℝ m).eq_of_nhds,
      iteratedFDeriv_add_apply hsb ha,
      iteratedFDeriv_sub_apply hsa (hq T true),
      iteratedFDeriv_add_apply hs (hq T false), add_apply, sub_apply, add_apply]
  rw [conditionalJet_shift T₁, conditionalJet_shift T₀, conditionalJet_shift T₁,
    conditionalJet_shift T₀]
  change iteratedFDeriv ℝ m (P T₁) 0 u - iteratedFDeriv ℝ m (P T₀) 0 u =
    iteratedFDeriv ℝ m (lifted T₁ F z) 0 u - iteratedFDeriv ℝ m (lifted T₀ F z) 0 u +
      iteratedFDeriv ℝ m (quadTerm T₁ false z - quadTerm T₀ false z) 0 u -
      iteratedFDeriv ℝ m (quadTerm T₁ true z - quadTerm T₀ true z) 0 u
  rw [hn T₀ hs₀, hn T₁ hs₁, iteratedFDeriv_sub_apply (hq T₁ false) (hq T₀ false),
    iteratedFDeriv_sub_apply (hq T₁ true) (hq T₀ true), sub_apply, sub_apply]
  ring

end
end SigmaModel.RegularPotentialDifference

