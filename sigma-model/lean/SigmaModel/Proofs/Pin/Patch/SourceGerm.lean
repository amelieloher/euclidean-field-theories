module

public import SigmaModel.Proofs.Pin.Patch.SourceSmooth
public import SigmaModel.Proofs.Pin.Patch.UncutExtension
public import SigmaModel.Proofs.Lift.Uncut.WordGerm
public import SigmaModel.Proofs.Lift.Growth.Fields

/-! PinPatchTensor, L4400–L4411: the bracket only reads the germ of its uncut lift
before the clipped chart is substituted. -/

public section

namespace SigmaModel.PinPatch

open Bg Filter
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}

theorem basisDeriv_congr {f g : Config X n → ℝ} (a : LiftLabel X n) (q : Config X n)
    (h : f =ᶠ[𝓝 q] g) : liftBasisDeriv a f q = liftBasisDeriv a g q := by
  classical
  let w : LocWord X n := [(a.1, planeGenerator a.2)]
  have hw : w.IsUnit := by
    intro b hb
    rw [List.mem_singleton.mp hb]
    exact LiftGrowth.plane_unit a.2
  let ψ := fun t => locSpinFlow w t q
  have hψA : Continuous (fun t => ambientConfig (ψ t)) := by
    simp only [ψ, LocNear.spin_flow_ambient w hw]
    exact (LocNear.smooth_ambient_flow w 0).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hψ : Continuous ψ := by
    refine continuous_pi fun i => continuous_induced_rng.mpr ?_
    exact (continuous_apply i).comp hψA
  have h0 : ψ 0 = q := by
    funext i
    exact Subtype.ext (congrFun (LocNear.zero_ambient_flow w hw q) i)
  have ht : Tendsto ψ (𝓝 0) (𝓝 q) := h0 ▸ hψ.continuousAt.tendsto
  have he := (h.comp_tendsto ht).iteratedFDeriv ℝ w.length
  exact congrArg (fun A => A (fun j => Pi.single j 1)) he.eq_of_nhds

theorem source_congr {U W : LiftKernel X Y n} (q : Config X n) (V : Config Y n)
    (h : (fun p : Config X n × Config Y n => U p.1 p.2) =ᶠ[𝓝 (q,V)]
      (fun p => W p.1 p.2)) (S : PinSource Y n) :
    pinSource U q V S = pinSource W q V S := by
  have h0 : U q V = W q V := h.eq_of_nhds
  cases S with
  | inl a => simp only [pinSource, h0]
  | inr ab =>
    obtain ⟨a,b⟩ := ab
    have hAlong (A B : LiftLabel Y n → ℝ) (x : LiftLabel X n) :
        liftAlong U A (fun r Z => (U r Z *ᵥ B) x) q V =
          liftAlong W A (fun r Z => (W r Z *ᵥ B) x) q V := by
      have hleft : (fun r : Config X n => (U r V *ᵥ B) x) =ᶠ[𝓝 q]
          (fun r => (W r V *ᵥ B) x) := by
        have hm : Continuous (fun r : Config X n => (r,V)) :=
          continuous_id.prodMk continuous_const
        filter_upwards [h.comp_tendsto hm.continuousAt] with r hr
        change U r V = W r V at hr
        rw [hr]
      have hright : (fun Z : Config Y n => (U q Z *ᵥ B) x) =ᶠ[𝓝 V]
          (fun Z => (W q Z *ᵥ B) x) := by
        have hm : Continuous (fun Z : Config Y n => (q,Z)) :=
          continuous_const.prodMk continuous_id
        filter_upwards [h.comp_tendsto hm.continuousAt] with Z hZ
        change U q Z = W q Z at hZ
        rw [hZ]
      unfold liftAlong
      rw [h0]
      simp_rw [basisDeriv_congr _ _ hleft, basisDeriv_congr _ _ hright]
    funext x
    simp only [pinSource, pinBracket, h0, hAlong]

open LiftFlatScore LiftUncutSmoothProof

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L}

theorem source_extension (H : AnalyticData D) (e : Sph n) (S : PinSource (Coarse D) n) :
    ∃ G : ((Fine D → Amb n) × (Coarse D → Amb n)) → LiftLabel (Fine D) n → ℝ,
      ContDiff ℝ (⊤ : ENat) G ∧
      ∀ q V, ambientConfig (Sum.elim q V) ∈ chartCompact (D := D) e →
        G (ambientConfig q, ambientConfig V) = pinSource D.uncut q V S := by
  classical
  have h := uncut_extension H e
  choose F hF he using h
  let M : ((Fine D → Amb n) × (Coarse D → Amb n)) →
      Matrix (LiftLabel (Fine D) n) (LiftLabel (Coarse D) n) ℝ :=
    fun p => Matrix.of fun a b => F a b (Sum.elim p.1 p.2)
  have hsum : ContDiff ℝ (⊤ : ENat)
      (fun p : (Fine D → Amb n) × (Coarse D → Amb n) => Sum.elim p.1 p.2) := by
    apply contDiff_pi.mpr
    intro x
    cases x with
    | inl x => exact (contDiff_apply ℝ _ x).comp contDiff_fst
    | inr x => exact (contDiff_apply ℝ _ x).comp contDiff_snd
  have hM : ContDiff ℝ (⊤ : ENat) M :=
    contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => (hF a b).comp hsum
  let U : LiftKernel (Fine D) (Coarse D) n := fun q V => M (ambientConfig q, ambientConfig V)
  obtain ⟨G,hG,hsource⟩ := source_smooth (U := U) ⟨M,hM,fun _ _ => rfl⟩ S
  refine ⟨G,hG,fun q V hK => ?_⟩
  rw [hsource]
  apply source_congr q V
  have hpair : Continuous (fun p : Config (Fine D) n × Config (Coarse D) n =>
      Sum.elim p.1 p.2) := by
    apply continuous_pi
    intro x
    cases x with
    | inl x => exact (continuous_apply x).comp continuous_fst
    | inr x => exact (continuous_apply x).comp continuous_snd
  have hcell a b : ∀ᶠ v in 𝓝 (Sum.elim q V),
      F a b (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) a b :=
    he a b _ hK
  have hall : ∀ᶠ v in 𝓝 (Sum.elim q V), ∀ a b,
      F a b (ambientConfig v) = D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) a b :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => hcell a b
  filter_upwards [hpair.continuousAt.tendsto.eventually hall] with p hp
  funext a b
  have heq : ambientConfig (Sum.elim p.1 p.2) =
      Sum.elim (ambientConfig p.1) (ambientConfig p.2) := by
    funext x
    cases x <;> rfl
  change F a b (Sum.elim (ambientConfig p.1) (ambientConfig p.2)) = _
  rw [← heq]
  exact hp a b

end

end SigmaModel.PinPatch
