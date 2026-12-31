/-
Uses OpenAI's library (`YM`, Apache License 2.0, commit 3456e5e7).
-/
import YMFlowBridge.Statements.Average

/-!
# Proof of T6a

Sample the site tags first, then the link tags. Joint measurability of
the connector and prediction follows from their measurable finite tag sections.
-/

noncomputable section

namespace Bridge.T6a

open YMFlow MeasureTheory YM.RG YM.RG.Supply

local instance orderMeasurable : MeasurableSpace YM.Lattice.Order := ⊤
local instance orderSingleton : MeasurableSingletonClass YM.Lattice.Order := ⟨fun _ => trivial⟩

private theorem sample_meas {X A ι : Type} [MeasurableSpace X] [MeasurableSpace A]
    [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (hq : QuantileMeas.Stmt) (m : A → ι → ℝ) (hm : ∀ t, Measurable fun a => m a t)
    {a : X → A} {u : X → unitInterval} (ha : Measurable a) (hu : Measurable u) :
    Measurable fun x => quantile (m (a x)) (u x : ℝ) :=
  (hq A ι m hm).comp (ha.prodMk hu)

private theorem choices_meas {Gg : YM.Gauge} {c f : ℕ+} (S : StepData c f)
    (branches : S.patch.Branches S.kernel Gg) (hq : QuantileMeas.Stmt) :
    Measurable fun x : YM.Wilson.Config Gg f × Ω c => choicesOf S x.1 x.2 := by
  let sites (x : YM.Wilson.Config Gg f × Ω c) : S.SitesChoice := fun y =>
    quantile (S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) x.1))
      (x.2 (Sum.inl y) : ℝ)
  have hs : Measurable sites := by
    refine measurable_pi_lambda _ fun y => ?_
    have hexpand : Continuous fun U : YM.Wilson.Config Gg f =>
        YM.Lattice.expandAt (S.ratio.embed y) U := by
      unfold YM.Lattice.expandAt
      fun_prop
    change Measurable fun x : YM.Wilson.Config Gg f × Ω c =>
      quantile (S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) x.1))
        (x.2 (Sum.inl y) : ℝ)
    have hu : Measurable fun x : YM.Wilson.Config Gg f × Ω c => x.2 (Sum.inl y) :=
      (measurable_pi_apply (Sum.inl y)).comp measurable_snd
    exact sample_meas hq
      (fun U t => S.patch.frameMass S.kernel (YM.Lattice.expandAt (S.ratio.embed y) U) t)
      (fun t => (S.patch.frameMass_meas t).comp hexpand.measurable) measurable_fst hu
  have hb : Measurable fun x : YM.Wilson.Config Gg f × Ω c => (x.1, sites x) :=
    measurable_fst.prodMk hs
  refine hs.prodMk (measurable_pi_lambda _ fun e => ?_)
  have hc : Measurable fun p : YM.Wilson.Config Gg f × S.SitesChoice =>
      S.connector p.1 p.2 e :=
    measurable_from_prod_countable_left (fun t => S.connector_meas branches t e)
  have hm := hq (YM.Wilson.Config Gg f × S.SitesChoice) S.patch.Points
    (fun p => S.patch.predictorMass S.kernel (S.connector p.1 p.2 e))
    (fun t => (S.patch.predictorMass_meas t).comp hc)
  have hu : Measurable fun x : YM.Wilson.Config Gg f × Ω c => x.2 (Sum.inr e) :=
    (measurable_pi_apply (Sum.inr e)).comp measurable_snd
  have h4 := hm.comp (hb.prodMk hu)
  exact h4

local instance nativeMeasurable (n : ℕ) : MeasurableSpace (G n).El := (G n).elMeasurableSpace
local instance nativeBorel (n : ℕ) : BorelSpace (G n).El := (G n).elBorelSpace

private theorem read_meas {R : Type} {n : ℕ} : Measurable (@read R n) := by
  have hc : Continuous (@toEl n) :=
    (continuous_subtype_val.subtype_mk _).subtype_mk _
  exact measurable_pi_lambda _ fun e => hc.measurable.comp (measurable_pi_apply e)

private theorem unread_meas {R : Type} {n : ℕ} : Measurable (@unread R n) := by
  have hc : Continuous (@fromEl n) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact measurable_pi_lambda _ fun e => hc.measurable.comp (measurable_pi_apply e)

theorem proof (n : ℕ) (hq : QuantileMeas.Stmt) : T6a.Stmt n := by
  intro p b hb3 ho c f h
  let S := stepData p.kernel b hb3 ho h
  have branches : S.patch.Branches S.kernel (G n) := p.has S.patch
  have hp : Measurable fun x : YM.Wilson.Config (G n) f × S.Choices =>
      S.prediction x.1 x.2 :=
    measurable_from_prod_countable_left (fun t => S.prediction_meas branches t)
  have ht : Measurable fun x : YM.Wilson.Config (G n) f × Ω c =>
      (x.1, choicesOf S x.1 x.2) :=
    measurable_fst.prodMk (choices_meas S branches hq)
  have hr : Measurable fun x : Field (Torus f) (SU (n + 2)) × Ω c =>
      (read (n := n) x.1, x.2) :=
    ((read_meas (n := n)).comp measurable_fst).prodMk measurable_snd
  have h1 := hp.comp ht
  have h2 := h1.comp hr
  have h3 := (unread_meas (n := n)).comp h2
  exact h3

end Bridge.T6a
