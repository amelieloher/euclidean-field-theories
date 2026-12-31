module

public import SigmaModel.Proofs.Ends.ObservedReplacement.Rotation
public import SigmaModel.Proofs.Moves.ObservationSelectors.Transport
public import SigmaModel.Defs.Moves.Rules
public import SigmaModel.Defs.Moves.Families

/-!
# The map of `CompactObservedReplacement` (P2:L1708–1714)

For rotation fields `a` on the fine sites and `b` on the observations: every fine spin is turned
by `a`, every observation is turned by `b` and then carried by the mean transport from the turned
old block mean to the new block mean. The map is triangular and invertible for all fields.
-/

@[expose] public section

open MeasureTheory SigmaModel.Compact SigmaModel.Bg.HaarAverage

namespace SigmaModel.CompactObservedReplacement

noncomputable section

/-- The mean transport of P2:L1710–1714. -/
def transport : CompactObservationSelectors.MeanTransport 3 :=
  Classical.choice (CompactObservationSelectors.meanTransport_nonempty le_rfl)

variable {g : Grid}

/-- Turn every fine spin. -/
def fineRot (a : g.X → G) : Config g.X 3 ≃ Config g.X 3 :=
  Equiv.piCongrRight fun x => turnSpin (a x)

theorem fineRot_apply (a : g.X → G) (q : Config g.X 3) (x : g.X) :
    fineRot a q x = turnSpin (a x) (q x) := rfl

theorem fineRot_symm (a : g.X → G) : (fineRot a).symm = fineRot fun x => (a x)⁻¹ :=
  Equiv.ext fun _ => rfl

variable (φ : ℝ → ℝ)

/-- Turn every observation, then carry it from the turned old mean to the new mean. -/
def obsRot (a : g.X → G) (b : g.Y → G) (q : Config g.X 3) : Config g.Y 3 ≃ Config g.Y 3 :=
  Equiv.piCongrRight fun Y => (turnSpin (b Y)).trans
    (transport.spin (op (b Y) (g.mean φ q Y)) (g.mean φ (fineRot a q) Y))

theorem obsRot_apply (a : g.X → G) (b : g.Y → G) (q : Config g.X 3) (V : Config g.Y 3)
    (Y : g.Y) : obsRot φ a b q V Y =
      transport.spin (op (b Y) (g.mean φ q Y)) (g.mean φ (fineRot a q) Y)
        (turnSpin (b Y) (V Y)) := rfl

theorem obsRot_val (a : g.X → G) (b : g.Y → G) (q : Config g.X 3) (V : Config g.Y 3) (Y : g.Y) :
    (obsRot φ a b q V Y : E) =
      transport.T (op (b Y) (g.mean φ q Y), g.mean φ (fineRot a q) Y) (op (b Y) (V Y)) := rfl

/-- The joint map. -/
def jointRot (a : g.X → G) (b : g.Y → G) :
    (Config g.X 3 × Config g.Y 3) ≃ (Config g.X 3 × Config g.Y 3) :=
  triangular (fineRot a) (obsRot φ a b)

theorem jointRot_apply (a : g.X → G) (b : g.Y → G) (s : Config g.X 3 × Config g.Y 3) :
    jointRot φ a b s = (fineRot a s.1, obsRot φ a b s.1 s.2) := rfl

theorem jointRot_symm_apply (a : g.X → G) (b : g.Y → G) (s : Config g.X 3 × Config g.Y 3) :
    (jointRot φ a b).symm s = (fineRot (fun x => (a x)⁻¹) s.1,
      (obsRot φ a b (fineRot (fun x => (a x)⁻¹) s.1)).symm s.2) := rfl

theorem obsRot_symm_val (a : g.X → G) (b : g.Y → G) (q : Config g.X 3) (V : Config g.Y 3)
    (Y : g.Y) : ((obsRot φ a b q).symm V Y : E) =
      op (b Y)⁻¹ (transport.T (g.mean φ (fineRot a q) Y, op (b Y) (g.mean φ q Y)) (V Y)) := rfl

/-! ### Means -/

theorem mean_block {q q' : Config g.X 3} {Y : g.Y} (h : ∀ x, g.index x = Y → q x = q' x) :
    g.mean φ q Y = g.mean φ q' Y :=
  CompactObservationSelectors.MeanTransport.mean_eq_of_block φ h

theorem mean_fineRot_block {a a' : g.X → G} {q q' : Config g.X 3} {Y : g.Y}
    (ha : ∀ x, g.index x = Y → a x = a' x) (h : ∀ x, g.index x = Y → q x = q' x) :
    g.mean φ (fineRot a q) Y = g.mean φ (fineRot a' q') Y :=
  mean_block φ fun x hx => by rw [fineRot_apply, fineRot_apply, ha x hx, h x hx]

theorem continuous_mean (Y : g.Y) : Continuous fun q : Config g.X 3 => g.mean φ q Y :=
  continuous_finsetSum _ fun x _ =>
    (continuous_subtype_val.comp (continuous_apply x)).const_smul (g.Q φ Y x)

theorem mean_rotConfig (r : E ≃ₗᵢ[ℝ] E) (q : Config g.X 3) (Y : g.Y) :
    g.mean φ (rotConfig r q) Y = r (g.mean φ q Y) := by
  simp only [Grid.mean, map_sum, map_smul]
  rfl

/-- An observation is unchanged if its block is not turned and its mark is trivial. -/
theorem obsRot_eq_self {a : g.X → G} {b : g.Y → G} {Y : g.Y}
    (ha : ∀ x, g.index x = Y → a x = 1) (hb : b Y = 1) (q : Config g.X 3) (V : Config g.Y 3) :
    obsRot φ a b q V Y = V Y := by
  have h : g.mean φ (fineRot a q) Y = g.mean φ q Y :=
    mean_block φ fun x hx => by rw [fineRot_apply, ha x hx, turnSpin_one]
  rw [obsRot_apply, hb, op_one, turnSpin_one, h, transport.spin_self]

/-! ### Blocks -/

theorem jointRot_blockwise (a : g.X → G) (b : g.Y → G) :
    Blockwise g.index id (jointRot φ a b) := by
  intro o r r' h1 h2
  refine ⟨fun x hx => ?_, fun Y hY => ?_⟩
  · change turnSpin (a x) (r.1 x) = turnSpin (a x) (r'.1 x)
    rw [h1 x hx]
  · change Y = o at hY
    subst hY
    change obsRot φ a b r.1 r.2 Y = obsRot φ a b r'.1 r'.2 Y
    rw [obsRot_apply, obsRot_apply, mean_block φ h1,
      mean_fineRot_block φ (fun _ _ => rfl) h1, h2 Y rfl]

theorem jointRot_symm_blockwise (a : g.X → G) (b : g.Y → G) :
    Blockwise g.index id (jointRot φ a b).symm := by
  intro o r r' h1 h2
  have h : ∀ x, g.index x = o →
      fineRot (fun x => (a x)⁻¹) r.1 x = fineRot (fun x => (a x)⁻¹) r'.1 x := fun x hx => by
    rw [fineRot_apply, fineRot_apply, h1 x hx]
  refine ⟨h, fun Y hY => ?_⟩
  change Y = o at hY
  subst hY
  change (obsRot φ a b (fineRot (fun x => (a x)⁻¹) r.1)).symm r.2 Y =
    (obsRot φ a b (fineRot (fun x => (a x)⁻¹) r'.1)).symm r'.2 Y
  apply Subtype.ext
  rw [obsRot_symm_val, obsRot_symm_val, mean_block φ h,
    mean_fineRot_block φ (fun _ _ => rfl) h, h2 Y rfl]

/-! ### Continuity -/

theorem continuous_fineRot {Z : Type*} [TopologicalSpace Z] {a : Z → g.X → G}
    {q : Z → Config g.X 3} (ha : ∀ x, Continuous fun z => a z x) (hq : Continuous q) :
    Continuous fun z => fineRot (a z) (q z) :=
  continuous_pi fun x => continuous_turnSpin.comp
    ((ha x).prodMk ((continuous_apply x).comp hq))

theorem continuous_transport {Z : Type*} [TopologicalSpace Z] {m m' v : Z → E}
    (hm : Continuous m) (hm' : Continuous m') (hv : Continuous v) :
    Continuous fun z => transport.T (m z, m' z) (v z) :=
  (transport.smooth.continuous.comp (hm.prodMk hm')).clm_apply hv

theorem continuous_jointRot {Z : Type*} [TopologicalSpace Z] {a : Z → g.X → G}
    {b : Z → g.Y → G} {s : Z → Config g.X 3 × Config g.Y 3}
    (ha : ∀ x, Continuous fun z => a z x) (hb : ∀ Y, Continuous fun z => b z Y)
    (hs : Continuous s) : Continuous fun z => jointRot φ (a z) (b z) (s z) := by
  have h1 : Continuous fun z => fineRot (a z) (s z).1 :=
    continuous_fineRot ha (continuous_fst.comp hs)
  refine h1.prodMk (continuous_pi fun Y => Continuous.subtype_mk ?_ _)
  refine continuous_transport ?_ ?_ ?_
  · exact (continuous_op.comp (hb Y)).clm_apply
      ((continuous_mean φ Y).comp (continuous_fst.comp hs))
  · exact (continuous_mean φ Y).comp h1
  · exact (continuous_op.comp (hb Y)).clm_apply
      (continuous_subtype_val.comp ((continuous_apply Y).comp (continuous_snd.comp hs)))

theorem continuous_jointRot_symm {Z : Type*} [TopologicalSpace Z] {a : Z → g.X → G}
    {b : Z → g.Y → G} {s : Z → Config g.X 3 × Config g.Y 3}
    (ha : ∀ x, Continuous fun z => a z x) (hb : ∀ Y, Continuous fun z => b z Y)
    (hs : Continuous s) : Continuous fun z => (jointRot φ (a z) (b z)).symm (s z) := by
  have h1 : Continuous fun z => fineRot (fun x => (a z x)⁻¹) (s z).1 :=
    continuous_fineRot (fun x => (ha x).inv) (continuous_fst.comp hs)
  refine h1.prodMk (continuous_pi fun Y => Continuous.subtype_mk ?_ _)
  refine (continuous_op.comp (hb Y).inv).clm_apply (continuous_transport ?_ ?_ ?_)
  · exact (continuous_mean φ Y).comp (continuous_fineRot ha h1)
  · exact (continuous_op.comp (hb Y)).clm_apply ((continuous_mean φ Y).comp h1)
  · exact continuous_subtype_val.comp ((continuous_apply Y).comp (continuous_snd.comp hs))

/-! ### Orthogonal covariance -/

theorem fineRot_conj (r : E ≃ₗᵢ[ℝ] E) (a : g.X → G) (q : Config g.X 3) :
    fineRot (fun x => conj r (a x)) (rotConfig r q) = rotConfig r (fineRot a q) :=
  funext fun x => Subtype.ext (op_conj_apply r (a x) (q x : E))

theorem jointRot_conj (r : E ≃ₗᵢ[ℝ] E) (a : g.X → G) (b : g.Y → G)
    (s : Config g.X 3 × Config g.Y 3) :
    jointRot φ (fun x => conj r (a x)) (fun Y => conj r (b Y))
        (rotConfig r s.1, rotConfig r s.2) =
      (rotConfig r (jointRot φ a b s).1, rotConfig r (jointRot φ a b s).2) := by
  refine Prod.ext (fineRot_conj r a s.1) (funext fun Y => Subtype.ext ?_)
  change (obsRot φ (fun x => conj r (a x)) (fun Y => conj r (b Y)) (rotConfig r s.1)
      (rotConfig r s.2) Y : E) = r (obsRot φ a b s.1 s.2 Y : E)
  rw [obsRot_val, obsRot_val, fineRot_conj, mean_rotConfig, mean_rotConfig, op_conj_apply]
  change transport.T (r _, r _) (op (conj r (b Y)) (r (s.2 Y : E))) = _
  rw [op_conj_apply, transport.equivariant]

end

end SigmaModel.CompactObservedReplacement
