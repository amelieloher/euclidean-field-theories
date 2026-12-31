module

public import SigmaModel.Statements.Stiff.RegularJets
public import SigmaModel.Proofs.Stiff.SpinLiftJets.Spins
public import SigmaModel.Proofs.Compact.LocalCentres.Pullback

/-!
# The composite of SpinLiftJets as a function of all spins (P2:L2465, L2643)

Near the base point the composite with `q(V', z)` is the ambient extension of `F` evaluated at the
fields `Phi`. Here are this identity, the point of the domain of `F` at which the derivatives of
`F` are read, the bounds for the block derivatives of `Phi`, and the choice of the scale.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix

namespace SigmaModel.SpinLiftJets

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.ConditionalTaylor
open SigmaModel.ConditionalTaylor (JetData)

variable {K : Consts} {d : ℕ} (P : Pt K d)

/-- All spins, as ambient fields on the fine and coarse sites. -/
noncomputable def Phi (p : P.Par) : P.g.X ⊕ P.g.Y → Amb (d+1) :=
  Sum.elim (fun x => P.qx x p) p.1

theorem q_unit_eq (p : P.Par) (hV : ∀ Y, p.1 Y ≠ 0) (x : P.g.X) :
    P.D.q (fun Y => unitSpin (p.1 Y) (hV Y))
      (P.D.localFrame P.V P.E (fun Y => unitSpin (p.1 Y) (hV Y))) p.2 x = P.qx x p := by
  change _ = P.hh x p • P.Th x p + transport (P.T0 x) (P.Th x p) (P.frameMap x (P.uu x p))
  rw [← P.E_eq]
  rfl

theorem spinLift_eq (F : Config P.g.X (d+1) × Config P.g.Y (d+1) → ℝ) {p : P.Par}
    (hp : p ∈ P.Q.U) :
    normalizedExtension (fun V' => P.D.spinLift P.V P.E F V' p.2) p.1 =
      normalizedExtension (F ∘ splitState) (Phi P p) := by
  have hV := P.V_ne hp
  have hq (x : P.g.X) : P.qx x p ≠ 0 := by
    rw [← norm_ne_zero_iff, P.norm_qx hp]
    exact one_ne_zero
  have hΦ : ∀ s, Phi P p s ≠ 0 := by
    rintro (x | Y)
    · exact hq x
    · exact hV Y
  have he : P.D.q (fun Y => unitSpin (p.1 Y) (hV Y))
      (P.D.localFrame P.V P.E (fun Y => unitSpin (p.1 Y) (hV Y))) p.2 =
      fun x => P.qx x p := funext (q_unit_eq P p hV)
  rw [normalizedExtension, dite_eq_left hV, ConditionalData.spinLift, he, normalizedExtension,
    dite_eq_left hq, normalizedExtension, dite_eq_left hΦ]
  rfl

/-- The jet of the statement is the jet of the composite along the directions of the point. -/
theorem conditionalJet_eq (F : Config P.g.X (d+1) × Config P.g.Y (d+1) → ℝ) :
    conditionalJet (P.D.spinLift P.V P.E F) P.V P.z P.I P.v =
      iteratedFDeriv ℝ P.m (normalizedExtension (F ∘ splitState) ∘ Phi P) P.p₀
        (fun i => P.dir i) := by
  have he : (fun p : P.Par => normalizedExtension
        (fun V' => P.D.spinLift P.V P.E F V' p.2) p.1) =ᶠ[𝓝 P.p₀]
      normalizedExtension (F ∘ splitState) ∘ Phi P := by
    filter_upwards [P.Q.isOpen.mem_nhds P.Q.mem] with p hp
    exact spinLift_eq P F hp
  rw [← (he.iteratedFDeriv ℝ P.m).self_of_nhds]
  unfold conditionalJet
  change iteratedFDeriv ℝ P.m _ P.p₀ _ = iteratedFDeriv ℝ P.m _ P.p₀ _
  congr 1
  funext i
  change _ = P.dir i
  unfold Pt.dir
  rcases hi : P.I i with x | Y
  · rfl
  · rfl

/-- The fields at the base point form a point of the domain of `F`, near which its ambient
extension is smooth. -/
theorem base_point {F : Config P.g.X (d+1) × Config P.g.Y (d+1) → ℝ} {X Y rate : ℝ}
    (hF : FieldControl P.D.tests.τ F X Y rate) :
    ∃ r₀ ∈ (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ) :
        Set (Config P.g.X (d+1) × Config P.g.Y (d+1))),
      Phi P P.p₀ = (fun s => (joinState r₀ s : Amb (d+1))) ∧
      ContDiffAt ℝ P.m (normalizedExtension (F ∘ splitState)) (Phi P P.p₀) := by
  have hτ : 0 < P.D.tests.τ := P.τ_pos
  have hqn (x : P.g.X) : ‖P.qx x P.p₀‖ = 1 := P.norm_qx (p := P.p₀) P.Q.mem x
  let q₀ : Config P.g.X (d+1) := fun x => ⟨P.qx x P.p₀, by simpa using hqn x⟩
  have hq₀ : q₀ ∈ chart (P.D.tests.τ / 2) :=
    (P.chart_and_means P.z q₀ fun x => P.qx_base x).1
  have hr₀ : (q₀, P.V) ∈ (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ) :
      Set (Config P.g.X (d+1) × Config P.g.Y (d+1))) := by
    refine ⟨fun e => lt_of_lt_of_le (hq₀ e) (by linarith), fun e => ?_⟩
    exact lt_of_lt_of_le (P.chartV e) (by linarith)
  have hΦ₀ : Phi P P.p₀ = fun s => (joinState (q₀, P.V) s : Amb (d+1)) := by
    funext s
    rcases s with x | Y' <;> rfl
  have hO : IsOpen (ambientChart (splitState ⁻¹'
      (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ) :
        Set (Config P.g.X (d+1) × Config P.g.Y (d+1))))) := by
    refine CompactLocalCentres.isOpen_ambientChart _ (IsOpen.preimage ?_
      ((CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _)))
    unfold splitState
    fun_prop
  refine ⟨(q₀, P.V), hr₀, hΦ₀, ?_⟩
  have hmem : Phi P P.p₀ ∈ ambientChart (splitState ⁻¹'
      (chart P.D.tests.τ ×ˢ chart (4 * P.D.tests.τ) :
        Set (Config P.g.X (d+1) × Config P.g.Y (d+1)))) := by
    rw [hΦ₀]
    exact CompactLocalCentres.ambientChart_coe _ _ hr₀
  exact (hF.1.contDiffAt (hO.mem_nhds hmem)).of_le
    (by exact_mod_cast le_top (a := (P.m : ℕ∞)))

theorem Phi_smooth {C : ℝ} {σ : ℝ} (hσ : Adm P σ)
    (hq : ∀ x, (Qs P hσ).Bd (P.g.index x) 8 (P.qx x) 0 C 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Phi P) P.Q.U := by
  refine contDiffOn_pi.mpr fun s => ?_
  rcases s with x | Y
  · exact (hq x).smooth
  · exact (read_field_bd P hσ Y).smooth

/-- Each component of a block derivative of the spins has the envelope of its block. -/
theorem block_bd {C : ℝ} {σ : ℝ} (hσ : Adm P σ) (hm8 : P.m ≤ 8)
    (hq : ∀ x, (Qs P hσ).Bd (P.g.index x) 8 (P.qx x) 0 C 0)
    (c : OrderedFinpartition P.m) (b : Fin c.length) (s : P.g.X ⊕ P.g.Y) :
    ‖iteratedFDeriv ℝ (c.partSize b) (Phi P) P.p₀ (fun k => P.dir (c.emb b k)) s‖ ≤
      (Qs P hσ).env (blockLabel P.g s) 0 (max C 1) 0 (c.emb b) := by
  have hcoord : (Qs P hσ).Bd (blockLabel P.g s) 8 (fun p => Phi P p s) 0 (max C 1) 0 := by
    rcases s with x | Y
    · exact (hq x).mono le_rfl le_rfl (le_max_left _ _)
    · exact (read_field_bd P hσ Y).mono le_rfl le_rfl (le_max_right _ _)
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : P.g.X ⊕ P.g.Y => Amb (d+1))
    s).iteratedFDeriv_comp_left
      (JetData.contDiffAt_of (Q := Qs P hσ) (Phi_smooth P hσ hq) (c.partSize b))
      (le_refl (c.partSize b : WithTop ℕ∞))
  have h' := hcoord.bound (c.partSize b) ((c.partSize_le b).trans hm8) (c.emb b)
  exact le_of_eq_of_le (congrArg (fun T => ‖T (fun k => P.dir (c.emb b k))‖) h).symm h'

/-- The factor `cutLoss` is the power of an admissible scale. -/
theorem exists_scale : ∃ σ, Adm P σ ∧ cutLoss P.D.tests.τ P.z P.I = (σ ^ P.m)⁻¹ := by
  have hτ : 0 < P.D.tests.τ := P.τ_pos
  have hτ1 : P.D.tests.τ ≤ 1 := P.τ_le.trans (by norm_num)
  by_cases hbad : ∃ x, (∃ i, P.I i = .inl x) ∧ P.D.tests.τ / 32 ≤ ‖euclidSite P.z x‖
  · refine ⟨P.D.tests.τ, ⟨hτ, hτ1, fun _ _ _ => Or.inl rfl⟩, ?_⟩
    rw [cutLoss, ite_eq_left hbad]
  · refine ⟨1, ⟨one_pos, le_rfl, fun x i hi => Or.inr ⟨rfl, ?_⟩⟩, ?_⟩
    · exact lt_of_not_ge fun h => hbad ⟨x, ⟨i, hi⟩, h⟩
    · rw [cutLoss, ite_eq_right hbad, one_pow, inv_one]

end SigmaModel.SpinLiftJets
