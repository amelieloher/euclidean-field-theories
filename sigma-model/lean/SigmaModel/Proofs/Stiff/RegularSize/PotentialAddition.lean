module

public import SigmaModel.Proofs.Stiff.RegularFamily.Coordinates
public import SigmaModel.Proofs.Stiff.RegularSize.QuadraticModel
import SigmaModel.Proofs.Stiff.RegularFamily.Quadratic

/-! # Decomposing potential jets for RegularSizeEstimate (P2:L2643–2666) -/

public section

namespace SigmaModel.RegularSizeEstimate

open Compact Stiff Set

/-- Smoothness in the scalar coordinates implies smoothness in the ambient
form used by the labelled jets. -/
theorem ambient_family_smooth {g : Grid} {d : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : Option ℕ)
    {U : Set (g.Y × Fin (d+1) → ℝ)} {γ : ℝ} (hV : fieldCoord V ∈ U)
    (hW : EuclidFamily U (D.ambientFamily V E N) γ) (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.family V E N V' p.2) p.1)
      (fun Y => (V Y : Amb (d+1)), z) := by
  let L := (RegularFamily.flatMap g.Y (d+1)).prodMap
    (ContinuousLinearMap.id ℝ (EuclidCoords g.X d))
  let p := ((fun Y => (V Y : Amb (d+1))), z)
  have hLp : L p = (fieldCoord V, z) := rfl
  have h : L p ∈ U ×ˢ (univ : Set (EuclidCoords g.X d)) := ⟨hV, trivial⟩
  exact (hW.1.2.1.contDiffAt ((hW.1.1.prod isOpen_univ).mem_nhds h)).comp p
    L.contDiff.contDiffAt

/-- Subtraction commutes with taking a mixed jet of a smooth family. -/
theorem conditionalJet_sub {g : Grid} {d k : ℕ}
    (F G : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (z : EuclidCoords g.X d)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (hF : ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => F V' p.2) p.1) (fun y => (V y : Amb (d+1)), z))
    (hG : ContDiffAt ℝ k (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => G V' p.2) p.1) (fun y => (V y : Amb (d+1)), z)) :
    conditionalJet (F-G) V z I v = conditionalJet F V z I v - conditionalJet G V z I v := by
  have he (p : (g.Y → Amb (d+1)) × EuclidCoords g.X d) :
      normalizedExtension (fun V' => (F - G) V' p.2) p.1 =
        normalizedExtension (fun V' => F V' p.2) p.1 -
        normalizedExtension (fun V' => G V' p.2) p.1 := by
    unfold normalizedExtension
    by_cases h : ∀ y, p.1 y ≠ 0
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
      rfl
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, sub_self]
  unfold conditionalJet
  rw [funext he]
  let w (i : Fin k) : (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
    match I i with
    | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
    | .inr Y => (Pi.single Y (v i).2, 0)
  exact congrArg (fun T => T w) (iteratedFDeriv_sub_apply hF hG)

/-- Smoothness of the regular potential uses the fine-field domain and the
incoming energy. The history is absent from this potential. -/
theorem ambient_regular_smooth {g : Grid} {d : ℕ} (D : ConditionalData g d)
    {V : Config g.Y (d+1)} (hV : V ∈ chart (2*D.tests.τ))
    (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    (hτ : 0 < D.tests.τ) (hτ' : D.tests.τ < 1)
    (hU : ContDiffOn ℝ (↑(⊤ : ENat)) (normalizedExtension D.incoming.U)
      (ambientChart (chart D.tests.τ)))
    (hdom : ∀ V' ∈ chart (2*D.tests.τ), ∀ E', Stiff.IsFrame (D.pred V') E' →
      ∀ z, ∃ q : Config g.X (d+1), (∀ x, (q x : Amb (d+1)) = D.q V' E' z x) ∧
        q ∈ chart (D.tests.τ/2) ∧ ∀ Y, g.mean D.φ q Y ≠ 0)
    (z : EuclidCoords g.X d) :
    ContDiffAt ℝ (↑(⊤ : ENat)) (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z) := by
  let D₁ : ConditionalData g d := { D with Z := fun _ => 1 }
  have hE₁ : Stiff.IsFrame (D₁.pred V) E := hE
  obtain ⟨S⟩ := RegularFamily.local_chart D₁ hV hpred hE₁
  have hFine : S.FineDomain E := by
    intro t ht u
    exact hdom (RegularFamily.read V t)
      (RegularFamily.read_mem V (S.subset_fieldDomain ht))
      (D.localFrame V E (RegularFamily.read V t)) (S.frame hE₁ ht) u
  have hZ : Hist.SmoothOn D₁.Z D₁.HistoryDomain := by
    unfold Hist.SmoothOn
    apply (contDiffOn_const (c := (1 : ℝ))).congr
    intro w hw
    rw [normalizedExtension, dite_eq_left hw.1]
    rfl
  have hpZ : ∀ r ∈ D₁.HistoryDomain, 0 < D₁.Z r := fun _ _ => one_pos
  have hc := S.core_smooth hE₁ none hτ hτ' hFine hU hZ hpZ
  have hq := S.quad_smooth hE₁
  have hs : ContDiffOn ℝ (↑(⊤ : ENat)) (Function.uncurry (D₁.ambientFamily V E none))
      (S.U ×ˢ univ) := by
    refine (hc.add hq).congr fun p hp => ?_
    change D₁.ambientFamily V E none p.1 p.2 =
      RegularFamily.core D₁ V E none p.1 (RegularFamily.cutField D₁ p.2) +
        RegularFamily.familyQuad D₁ V E p.1 p.2
    rw [RegularFamily.family_decomposition S E none hp.1]
    exact add_zero _
  let L := (RegularFamily.flatMap g.Y (d+1)).prodMap
    (ContinuousLinearMap.id ℝ (EuclidCoords g.X d))
  let base := ((fun y => (V y : Amb (d+1))), z)
  have hL : L base = (fieldCoord V, z) := rfl
  have hbase : L base ∈ S.U ×ˢ (univ : Set (EuclidCoords g.X d)) := ⟨S.base_mem, trivial⟩
  exact (hs.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds hbase)).comp base
    L.contDiff.contDiffAt

/-- Ambient subtraction distributes over normalization of the coarse field. -/
theorem family_ambient_sub {g : Grid} {d : ℕ}
    (F G : Config g.Y (d+1) → EuclidCoords g.X d → ℝ) :
    (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
      normalizedExtension (fun V' => (F-G) V' p.2) p.1) =
      (fun p => normalizedExtension (fun V' => F V' p.2) p.1) -
      (fun p => normalizedExtension (fun V' => G V' p.2) p.1) := by
  funext p
  unfold normalizedExtension
  by_cases h : ∀ Y, p.1 Y ≠ 0
  · simp only [Pi.sub_apply, dite_eq_left h]
  · simp only [Pi.sub_apply, dite_eq_right h, sub_self]

/-- For two smooth families the jet of their difference is smooth in the
fine coordinates at a frozen coarse field. -/
theorem conditionalJet_continuous {g : Grid} {d k : ℕ}
    (F : Config g.Y (d+1) → EuclidCoords g.X d → ℝ)
    (V : Config g.Y (d+1)) (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (hf : ∀ z, ContDiffAt ℝ (↑(⊤ : ENat))
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => F V' p.2) p.1) (fun y => (V y : Amb (d+1)), z)) :
    Continuous (fun z => conditionalJet F V z I v) := by
  have h (z : EuclidCoords g.X d) := (hf z).continuousAt_iteratedFDeriv
    (show (k : WithTop ENat) ≤ (↑(⊤ : ENat) : WithTop ENat) by simp)
  apply continuous_iff_continuousAt.mpr
  intro z
  unfold conditionalJet
  have hg : Continuous (fun z : EuclidCoords g.X d => ((fun y => (V y : Amb (d+1))), z)) :=
    continuous_const.prodMk continuous_id
  let w (i : Fin k) : (g.Y → Amb (d+1)) × EuclidCoords g.X d :=
    match I i with
    | .inl x => (0, fun c => if c.1 = x then (v i).1 c.2 else 0)
    | .inr Y => (Pi.single Y (v i).2, 0)
  exact ((ContinuousMultilinearMap.apply ℝ _ ℝ w).continuous.continuousAt.comp
    ((h z).comp hg.continuousAt))

/-- The regular jet and the added wall jet sum to the modified jet. -/
theorem modified_jet_eq_add {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (N : ℕ) (z : EuclidCoords g.X d)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (hW : ContDiffAt ℝ k
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (hWM : ContDiffAt ℝ k
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E (some N) V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z)) :
    conditionalJet (D.family V E (some N)) V z I v =
      conditionalJet (D.family V E none) V z I v +
        conditionalJet (fun V' => D.J V' (D.localFrame V E V') N) V z I v := by
  have he : (fun V' => D.J V' (D.localFrame V E V') N) =
      D.family V E (some N) - D.family V E none := by
    funext V' z
    exact (add_sub_cancel_left _ _).symm
  rw [he, conditionalJet_sub _ _ V z I v hWM hW, add_sub_cancel]

/-- Replacing the incoming energy by its quadratic leaves exactly the lifted
incoming remainder in the difference of regular jets. -/
theorem regular_jet_eq_add {g : Grid} {d k : ℕ} (D : ConditionalData g d)
    (V : Config g.Y (d+1)) (E : Frame d g.X) (z : EuclidCoords g.X d)
    (I : Fin k → g.X ⊕ g.Y) (v : Fin k → Amb d × Amb (d+1))
    (hW : ContDiffAt ℝ k
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => D.family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z))
    (hW₀ : ContDiffAt ℝ k
      (fun p : (g.Y → Amb (d+1)) × EuclidCoords g.X d =>
        normalizedExtension (fun V' => (withQuadratic D).family V E none V' p.2) p.1)
      (fun y => (V y : Amb (d+1)), z)) :
    conditionalJet (D.family V E none) V z I v =
      conditionalJet ((withQuadratic D).family V E none) V z I v +
        conditionalJet (D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1))
          V z I v := by
  have he : D.spinLift V E (fun r => remainder D.incoming.K D.incoming.U r.1) =
      D.family V E none - (withQuadratic D).family V E none := by
    funext V' z
    exact (family_sub_quadratic D V E V' z).symm
  rw [he, conditionalJet_sub _ _ V z I v hW hW₀, add_sub_cancel]

end SigmaModel.RegularSizeEstimate
