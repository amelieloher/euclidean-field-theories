import Cut
import Rotate
import Modulus

/-!
A gauge-invariant test for a neighborhood of one magnetic orbit.
Each test is chosen from the schedule and desired log accuracy alone.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native Weak Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {a : Levels G} {R : Recipe a} {v N k i : ℕ} {T : Trail a v}
  {ε : ℝ} {X : Config G (a.S.side i v)}

def center (a : Levels G) (v i : ℕ) (X : Config G (a.S.side i v)) : Prop :=
  face X = 0 ∧ ∀ p, G.chord (faceValue X p) < (a.budget i).threshold

structure Localized (a : Levels G) (v i : ℕ) (X : Config G (a.S.side i v))
    (ε : ℝ) (P : Test G (a.S.side i v)) : Prop where
  invariant : GaugeInvariant P.f
  positive : 0 < P.f X
  nonneg : 0 ≤ P.f
  support (Y) : P.f Y ≠ 0 → ∃ t, Lattice.gauge t Y ∈ near a v i X ε
  separated (Y) : P.f Y ≠ 0 → face Y < level G/2
  clean (Y) : P.f Y ≠ 0 → flags (a.budget i).threshold Y = ∅

theorem localize (hx : center a v i X) (he : 0 < ε) :
    ∃ P, Localized a v i X ε P := by
  let W := {Y : Config G (a.S.side i v) | face Y < level G/2 ∧
    ∀ p, G.chord (faceValue Y p) < (a.budget i).threshold}
  have hw : W ∈ 𝓝 X := by
    have hc (p : Face (Per (a.S.side i v))) :
        Continuous (fun Y : Config G (a.S.side i v) => G.chord (faceValue Y p)) := by
      unfold faceValue
      fun_prop
    exact (continuous_face.continuousAt.eventually (gt_mem_nhds
        (show face X < level G/2 by rw [hx.1]; exact half_pos (level_pos _)))).and
      (eventually_all.mpr fun p => (hc p).continuousAt.eventually (gt_mem_nhds (hx.2 p)))
  obtain ⟨P,hP,hpos,hs⟩ := local_test X (inter_mem (neighborhood X he) hw)
  refine ⟨P.average,P.invariant,P.average_pos hpos (by rw [hP]; exact one_ne_zero),
    P.average_nonneg hpos,?_,?_,?_⟩
  · intro Y hy
    obtain ⟨t,ht⟩ := P.average_support hy
    exact ⟨t,(hs ht).1⟩
  · intro Y hy
    obtain ⟨t,ht⟩ := P.average_support hy
    rw [← face_gauge_invariant Y t]
    exact (hs ht).2.1
  intro Y hy
  obtain ⟨t,ht⟩ := P.average_support hy
  rw [← gauge_flags (a.budget i).threshold Y t]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨p,_,hp⟩ := (flags_spec _ _ _).mp hz
  exact hp.not_ge ((hs ht).2.2 p).le

def probe (a : Levels G) (v i : ℕ) (ε : ℝ) (X : Config G (a.S.side i v)) :
    Test G (a.S.side i v) := by
  classical
  exact if h : ∃ P, Localized a v i X ε P then h.choose else elementary G _

theorem local_spec (hx : center a v i X) (he : 0 < ε) :
    Localized a v i X ε (probe a v i ε X) := by
  classical
  have h := localize hx he
  rw [probe,dif_pos h]
  exact h.choose_spec

variable {P : Test G (a.S.side i v)} (h : Localized a v i X ε P)

namespace Localized

include h

theorem haar_mass : 0 < ∫ Y, P.f Y ∂prior G (a.S.side i v) := by
  haveI : (prior G (a.S.side i v)).IsOpenPosMeasure := by unfold prior; infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero P.cont (Weak.integrable P.cont)
    h.nonneg h.positive.ne'

theorem true_mass (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    0 < ∫ Y, P.f Y ∂law (T i) :=
  mean_positive (Native.positive trial i hk hn) h.nonneg h.positive

theorem evaluation (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    0 < ∫ Y, P.f Y * (T i).eval Y ∂prior G (a.S.side i v) := by
  have e := h.true_mass trial hk hn
  have g := (native trial _ hk hn).1
  rw [g.formula] at e
  exact (div_pos_iff_of_pos_right g.mass_pos).mp e

theorem value (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    Within ε (∫ Y, P.f Y * (T i).eval Y ∂prior G (a.S.side i v))
      ((∫ Y, P.f Y ∂prior G (a.S.side i v)) * (T i).eval X) := by
  rw [← integral_mul_const]
  apply Within.integrate (Weak.integrable (P.cont.mul (continuous_eval trial i hk hn)))
    (Weak.integrable (P.cont.mul continuous_const))
  intro Y
  by_cases hy : P.f Y = 0
  · simp [hy,Within]
  obtain ⟨t,ht⟩ := h.support Y hy
  have h' := stability trial hk hn ht
  rw [Flux.invariant trial hk hn t Y] at h'
  exact h'.mul (h.nonneg Y)

theorem gap (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    |Real.log (∫ Y, P.f Y * (T i).eval Y ∂prior G (a.S.side i v)) -
      Real.log (∫ Y, P.f Y ∂prior G (a.S.side i v)) - Real.log ((T i).eval X)| ≤ ε := by
  have hp := (native trial i hk hn).1.pos X
  rw [sub_sub,← Real.log_mul h.haar_mass.ne' hp.ne']
  exact (h.value trial hk hn).gap (h.evaluation trial hk hn) (mul_pos h.haar_mass hp)

end Localized

#print axioms localize
#print axioms Localized.gap

end YM.HS.Flux
