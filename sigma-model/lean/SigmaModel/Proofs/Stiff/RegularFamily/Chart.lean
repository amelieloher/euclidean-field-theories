module

public import SigmaModel.Proofs.Stiff.RegularFamily.Coordinates
public import SigmaModel.Proofs.Stiff.FrameTransport.Main
public import SigmaModel.Proofs.Compact.Minimum.Chart
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-! # Local frame chart for RegularFamily (P2:L2465–2467, P2:L2643). -/

public section

open Set Filter SigmaModel.Compact SigmaModel.Stiff
open SigmaModel.CompactLocalCentres

namespace SigmaModel.RegularFamily

noncomputable section

variable {g : Grid} {d : ℕ}

local notation "P" => (g.Y × Fin (d+1) → ℝ)

@[expose] def read (V : Config g.Y (d+1)) (t : P) : Config g.Y (d+1) :=
  if h : ∀ Y, coordField t Y ≠ 0 then fun Y => unitSpin (coordField t Y) (h Y) else V

theorem read_eq {V : Config g.Y (d+1)} {t : P} (h : ∀ Y, coordField t Y ≠ 0) (Y : g.Y) :
    (read V t Y : Amb (d+1)) = hat (coordField t Y) := by
  rw [read, dite_eq_left h]
  rfl

theorem read_base (V : Config g.Y (d+1)) : read V (fieldCoord V) = V := by
  have h : ∀ Y, coordField (fieldCoord V) Y ≠ 0 :=
    fun Y => spin_ne_zero (V Y)
  rw [read, dite_eq_left h]
  funext Y
  apply Subtype.ext
  change hat (coordField (fieldCoord V) Y) = (V Y : Amb (d+1))
  rw [coordField_fieldCoord, CompactMinimumTools.hat_coe]

@[expose] def fieldDomain (g : Grid) (d : ℕ) (τ : ℝ) : Set (g.Y × Fin (d+1) → ℝ) :=
  coarseMap g.Y (d+1) ⁻¹' ambientChart (chart (2*τ))

theorem fieldDomain_open (g : Grid) (d : ℕ) (τ : ℝ) : IsOpen (fieldDomain g d τ) :=
  (isOpen_ambientChart _ (isOpen_chart _)).preimage (coarseMap g.Y (d+1)).continuous

theorem fieldDomain_ne {τ : ℝ} {t : P} (ht : t ∈ fieldDomain g d τ) :
    ∀ Y, coordField t Y ≠ 0 :=
  ht.1

theorem read_mem {τ : ℝ} (V : Config g.Y (d+1)) {t : P} (ht : t ∈ fieldDomain g d τ) :
    read V t ∈ chart (2*τ) := by
  obtain ⟨h, hV⟩ := ht
  have hh : ∀ Y, coordField t Y ≠ 0 := h
  rw [read, dite_eq_left hh]
  exact hV

theorem read_smooth {τ : ℝ} (V : Config g.Y (d+1)) (Y : g.Y) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => (read V t Y : Amb (d+1))) (fieldDomain g d τ) := by
  apply (fieldDomain_open g d τ).contDiffOn_iff.mpr
  intro t ht
  have hs := ((ContinuousLinearMap.proj Y).comp (coarseMap g.Y (d+1))).contDiff
    (n := (⊤ : ℕ∞))
  have hhat := CompactMinimumTools.hat_contDiffAt (fieldDomain_ne ht Y)
  refine (hhat.comp t hs.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(fieldDomain_open g d τ).mem_nhds ht] with s hs
  exact read_eq (fieldDomain_ne hs) Y

/-- A parameter chart with the non-antipodal conditions for all frame transports. -/
structure LocalChart (D : ConditionalData g d) (V : Config g.Y (d+1)) where
  U : Set P
  isOpen : IsOpen U
  base_mem : fieldCoord V ∈ U
  subset_fieldDomain : U ⊆ fieldDomain g d D.tests.τ
  predict_ne : ∀ t ∈ U, ∀ x, g.predict D.φ D.incoming.K (read V t) x ≠ 0
  transport_ne : ∀ t ∈ U, ∀ x, 1 + inner ℝ (D.pred V x) (D.pred (read V t) x) ≠ 0

theorem local_chart (D : ConditionalData g d) {V : Config g.Y (d+1)}
    (hV : V ∈ chart (2*D.tests.τ)) (hpred : ∀ x, g.predict D.φ D.incoming.K V x ≠ 0)
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) : Nonempty (LocalChart D V) := by
  let A := fieldDomain g d D.tests.τ
  let p := fun (x : g.X) t => g.predict D.φ D.incoming.K (read V t) x
  let B := A ∩ ⋂ x : g.X, (p x) ⁻¹' {0}ᶜ
  have hA : IsOpen A := fieldDomain_open _ _ _
  have hp (x : g.X) : ContDiffOn ℝ (⊤ : ℕ∞) (p x) A := by
    exact ContDiffOn.sum fun Y _ => (read_smooth V Y).const_smul _
  have heq : B = ⋂ x : g.X, A ∩ (p x) ⁻¹' {0}ᶜ := by
    ext t
    simp only [B, mem_inter_iff, mem_iInter]
    exact ⟨fun h x => ⟨h.1, h.2 x⟩, fun h => ⟨(h 0).1, fun x => (h x).2⟩⟩
  have hB : IsOpen B := heq ▸ isOpen_iInter_of_finite
    (fun x => (hp x).continuousOn.isOpen_inter_preimage hA isOpen_compl_singleton)
  have hne (t : P) (ht : t ∈ B) (x : g.X) : p x t ≠ 0 := mem_iInter.mp ht.2 x
  let den := fun (x : g.X) t => 1 + inner ℝ (D.pred V x) (D.pred (read V t) x)
  have hden (x : g.X) : ContDiffOn ℝ (⊤ : ℕ∞) (den x) B := by
    apply hB.contDiffOn_iff.mpr
    intro t ht
    have hraw := (hp x).contDiffAt (hA.mem_nhds ht.1)
    have h := (CompactMinimumTools.hat_contDiffAt (hne t ht x)).comp t hraw
    exact contDiffAt_const.add (contDiffAt_const.inner ℝ h)
  let U := B ∩ ⋂ x : g.X, (den x) ⁻¹' {0}ᶜ
  have hUeq : U = ⋂ x : g.X, B ∩ (den x) ⁻¹' {0}ᶜ := by
    ext t
    simp only [U, mem_inter_iff, mem_iInter]
    exact ⟨fun h x => ⟨h.1, h.2 x⟩, fun h => ⟨(h 0).1, fun x => (h x).2⟩⟩
  have hU : IsOpen U := hUeq ▸ isOpen_iInter_of_finite
    (fun x => (hden x).continuousOn.isOpen_inter_preimage hB isOpen_compl_singleton)
  refine ⟨⟨U, hU, ⟨⟨ambientChart_coe _ V hV, mem_iInter.mpr fun x => ?_⟩,
    mem_iInter.mpr fun x => ?_⟩, fun _ ht => ht.1.1,
    fun t ht x => hne t ht.1 x, fun _ ht x => mem_iInter.mp ht.2 x⟩⟩
  · change p x (fieldCoord V) ≠ 0
    simpa only [p, read_base] using hpred x
  · change den x (fieldCoord V) ≠ 0
    dsimp only [den]
    rw [read_base, real_inner_self_eq_norm_sq, (hE x).1]
    norm_num

namespace LocalChart

variable {D : ConditionalData g d} {V : Config g.Y (d+1)} (S : LocalChart D V)

theorem nonzero {t : P} (ht : t ∈ S.U) : ∀ Y, coordField t Y ≠ 0 :=
  fieldDomain_ne (S.subset_fieldDomain ht)

theorem read_chart {t : P} (ht : t ∈ S.U) : read V t ∈ chart (2*D.tests.τ) :=
  read_mem V (S.subset_fieldDomain ht)

theorem pred_smooth (x : g.X) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => D.pred (read V t) x) S.U := by
  apply S.isOpen.contDiffOn_iff.mpr
  intro t ht
  have hp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun t => g.predict D.φ D.incoming.K (read V t) x) S.U :=
    ContDiffOn.sum fun Y _ => ((read_smooth V Y).mono S.subset_fieldDomain).const_smul _
  exact (CompactMinimumTools.hat_contDiffAt (S.predict_ne t ht x)).comp t
    (hp.contDiffAt (S.isOpen.mem_nhds ht))

theorem norm_pred {t : P} (ht : t ∈ S.U) (x : g.X) : ‖D.pred (read V t) x‖ = 1 := by
  unfold ConditionalData.pred Grid.T hat
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (S.predict_ne t ht x))]

theorem frame {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E)
    {t : P} (ht : t ∈ S.U) :
    Stiff.IsFrame (D.pred (read V t)) (D.localFrame V E (read V t)) := by
  intro x
  obtain ⟨e, he⟩ := (hE x).2.1
  let T := D.pred V x
  let T' := D.pred (read V t) x
  have horth (a : Amb d) : inner ℝ T (e a) = 0 := he ▸ (hE x).2.2 a
  have h := S.transport_ne t ht x
  refine ⟨S.norm_pred ht x, ⟨((ConditionalFrameTransport.transportLinear T T').comp
    e.toLinearMap).isometryOfInner fun a b => ?_, ?_⟩, fun a => ?_⟩
  · simp only [LinearMap.comp_apply, ConditionalFrameTransport.transportLinear_apply,
      LinearIsometry.coe_toLinearMap]
    exact (ConditionalFrameTransport.inner_transport_transport (hE x).1 (S.norm_pred ht x)
      h (horth a) (horth b)).trans (e.inner_map_map a b)
  · funext a
    change transport T T' (E x a) =
      ((ConditionalFrameTransport.transportLinear T T').comp e.toLinearMap) a
    simp only [LinearMap.comp_apply, ConditionalFrameTransport.transportLinear_apply,
      LinearIsometry.coe_toLinearMap, he]
  · exact ConditionalFrameTransport.inner_transport_base (S.norm_pred ht x) h (E x a)

/-- Inserting any smooth coordinate into the moving frame is smooth on the chart. -/
theorem frame_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {E : Frame d g.X} (hE : Stiff.IsFrame (D.pred V) E) (x : g.X)
    {K : Set A} {p : A → P} {z : A → Amb d}
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) p K) (hz : ContDiffOn ℝ (⊤ : ℕ∞) z K)
    (hm : MapsTo p K S.U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => D.localFrame V E (read V (p v)) x (z v)) K := by
  obtain ⟨e, he⟩ := (hE x).2.1
  have hw : ContDiffOn ℝ (⊤ : ℕ∞) (fun v => E x (z v)) K := by
    rw [he]
    exact e.toContinuousLinearMap.contDiff.comp_contDiffOn hz
  have ht := (S.pred_smooth x).comp hp hm
  exact hw.sub (((ht.inner ℝ hw).div (contDiffOn_const.add
    (contDiffOn_const.inner ℝ ht)) (fun v hv => S.transport_ne _ (hm hv) x)).smul
      (contDiffOn_const.add ht))

theorem ambientFamily_apply {E : Frame d g.X} (N : Option ℕ) {t : P} (ht : t ∈ S.U)
    (z : EuclidCoords g.X d) :
    D.ambientFamily V E N t z = D.family V E N (read V t) z := by
  rw [ConditionalData.ambientFamily, normalizedExtension, dite_eq_left (S.nonzero ht),
    read, dite_eq_left (S.nonzero ht)]

end LocalChart

end
end SigmaModel.RegularFamily

