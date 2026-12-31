import Inverse
import Ambient

/-!
The continuous scalar density of the inverse response to one elementary
plaquette differential. At the three magnetic backgrounds the plaquette
is flat. The common factor is strictly positive.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side}

private theorem determines {s t : Config G m → ℝ} (hs : Continuous s) (ht : Continuous t)
    (tests : ∀ P : Test G m, (∫ X, s X * P.f X ∂prior G m) = ∫ X, t X * P.f X ∂prior G m) :
    s ≤ t := by
  intro X
  by_contra! h
  haveI : (prior G m).IsOpenPosMeasure := by unfold prior; infer_instance
  obtain ⟨P,hP,hpos,hW⟩ := local_test X ((isOpen_lt ht hs).mem_nhds h)
  let F (Y) := s Y * P.f Y - t Y * P.f Y
  have nonneg : 0 ≤ F := by
    intro Y
    change 0 ≤ s Y * P.f Y - t Y * P.f Y
    by_cases hz : P.f Y = 0
    · simp [hz]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (show t Y < s Y from hW hz).le (hpos _))
  have ne : F X ≠ 0 := by simpa [F,hP] using sub_ne_zero.mpr h.ne'
  have hc : Continuous F := (hs.mul P.cont).sub (ht.mul P.cont)
  have he := integral_pos_of_integrable_nonneg_nonzero (μ:=prior G m) hc
    (integrable hc) nonneg ne
  unfold F at he
  rw [integral_sub (integrable (f:=fun X => s X * P.f X) (hs.mul P.cont))
      (integrable (f:=fun X => t X * P.f X) (ht.mul P.cont)),tests,sub_self] at he
  exact he.false

/-- All information about the measure in the readout enters via
the action of the weak inverse on one fixed source. The sign makes
the response density positive at the flat field. -/
def Signal (μ : Measure (Config G m)) [IsFiniteMeasure μ] (s : Config G m → ℝ) : Prop :=
  Continuous s ∧ ∃ u, Inverse μ (elementary G m) u ∧
    ∀ P : Test G m, (∫ X, s X * P.f X ∂prior G m) = -⟪u,grad μ P⟫_ℝ

/-- This extra value outside the domain of the theorem has no role
in the recovered stiffness. -/
def signal (μ : Measure (Config G m)) : Config G m → ℝ := by
  classical
  exact if _ : IsFiniteMeasure μ then (if a : ∃ s, Signal μ s then a.choose else 0) else 0

def read (μ : Measure (Config G m)) (c : Clip) (u : G.El) :=
  Flux.stiffness (signal μ) c u

theorem signal_spec {μ : Measure (Config G m)} [IsFiniteMeasure μ]
    {s : Config G m → ℝ} (h : Signal μ s) : Signal μ (signal μ) := by
  classical
  have h' : ∃ s, Signal μ s := ⟨s,h⟩
  unfold signal
  rw [dif_pos (inferInstance : IsFiniteMeasure μ),dif_pos h']
  exact h'.choose_spec

variable {r : Rep G m} [PreconnectedSpace G.El] (g : Positive r)
    [IsProbabilityMeasure (law r)]

include g
private theorem has_signal : Signal (law r)
    (fun X => (Native.mean r - Native.face X) * Flux.density r X) := by
  obtain ⟨u,hu,_⟩ := unique_inverse g (elementary G m)
  refine ⟨(continuous_const.sub continuous_face).mul g.continuous_density,u,hu,fun P => ?_⟩
  rw [((characterization g _ _).mp hu).2 P,g.integrate,← integral_neg]
  apply integral_congr_ae
  filter_upwards with X
  have e : (elementary G m).f = Native.face := funext elementary_value
  rw [centered,e]
  unfold Native.mean
  ring

theorem signal_exists : Signal (law r) (signal (law r)) :=
  signal_spec (has_signal g)

theorem signal_value : signal (law r) =
    fun X => (Native.mean r - Native.face X) * Flux.density r X := by
  obtain ⟨u,_,only⟩ := unique_inverse g (elementary G m)
  have he := has_signal g
  obtain ⟨hc,w,hw,h⟩ := signal_spec he
  rw [only w hw] at h
  obtain ⟨hd,z,hz,h'⟩ := he
  rw [only z hz] at h'
  exact le_antisymm (determines hc hd (fun P => (h P).trans (h' P).symm))
    (determines hd hc (fun P => (h' P).trans (h P).symm))

omit [PreconnectedSpace G.El] in
theorem mean_pos (hG : G.Simple) (hm : 1 < m.val) : 0 < Native.mean r := by
  have nn : 0 ≤ (Native.face : Config G m → ℝ) := fun _ => (G.price_range _).1
  refine lt_of_le_of_ne (integral_nonneg nn) (fun h => ?_)
  have hf := (integral_eq_zero_iff_of_nonneg nn
    (integrable (μ:=law r) continuous_face)).mp h.symm
  have hv := g.toGenuine.variance_pos hG hm
  exact hv.ne' (integral_eq_zero_of_ae (by
    filter_upwards [hf] with X hx
    change Native.face X = 0 at hx
    simp [hx,← h]))

theorem cancels (hG : G.Simple) (hm : 1 < m.val)
    (c : Clip) (u : G.El) :
    read (law r) c u = Flux.stiffness (Flux.density r) c u := by
  have hn := (mean_pos g hG hm).ne'
  have he (v : G.El) : Native.face (Flux.field (G:=G) m v) = 0 := by
    simp [Native.face,Flux.field,Flux.shear,faceValue,square,travel,
      show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide]
  have h₀ : Native.face (1 : Config G m) = 0 := by rw [← Flux.one_field G m,he]
  have eq (v : G.El) : Flux.logRatio (signal (law r)) v = Flux.logRatio (Flux.density r) v := by
    rw [signal_value g,Flux.logRatio,Flux.logRatio,h₀,he,sub_zero,
        mul_div_mul_left _ _ hn]
  rw [read,Flux.stiffness,eq,eq,Flux.stiffness]

theorem elementary_inverse :
    ∃! u, Inverse (law r) (elementary G m) u ∧
      ⟪u,grad (law r) (elementary G m)⟫_ℝ = Native.variance r := by
  obtain ⟨u,h,unique⟩ := unique_inverse g (elementary G m)
  refine ⟨u,⟨h,?_⟩,fun w hw => unique _ hw.1⟩
  rw [hs_diag g h]
  have e : (elementary G m).f = Native.face := funext elementary_value
  simp only [centered,e,Native.variance,Native.mean]

#print axioms elementary_inverse
#print axioms cancels

end YM.HS.Weak
