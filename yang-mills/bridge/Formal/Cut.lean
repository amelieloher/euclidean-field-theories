import Signal

/-!
One local, nonnegative source for all gauge-invariant tests in the
finite measurement. The cutoff is independent of every RG parameter.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Weak

open Filter MeasureTheory Lattice Wilson RG Native
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology ContDiff

variable {G : Gauge} {m : Side}

def Test.applyReal (P : Test G m) (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) : Test G m where
  f X := b (P.f X)
  d X := deriv b (P.f X) • P.d X
  cont := hb.continuous.comp P.cont
  first := ((hb.continuous_deriv le_rfl).comp P.cont).smul P.first
  along X A := by
    let q (t : ℝ) := P.f (stepExp (t • A) * X)
    have h := ((hb.differentiable (by simp)) (q 0)).hasDerivAt.scomp (h:=q) 0 (P.along X A)
    have e : q 0 = P.f X := by simp [q]
    rw [e,smul_eq_mul,mul_comm] at h
    rw [real_inner_smul_left]
    exact h

def level (G : Gauge) : ℝ := by
  classical
  exact if h : G.Simple then G.price (price_positive h).choose else 1

theorem level_pos (G : Gauge) : 0 < level G := by
  unfold level
  split
  next h => exact (price_positive h).choose_spec
  exact one_pos

def mask (G : Gauge) : ContDiffBump (level G) :=
  ⟨level G/4,level G/2,by have := level_pos G; positivity,by linarith [level_pos G]⟩

def source (G : Gauge) (m : Side) : Test G m :=
  (elementary G m).applyReal (mask G) (mask G).contDiff

theorem source_eq (X : Config G m) : (source G m).f X = mask G (face X) := by
  simp only [source,Test.applyReal,elementary_value]

theorem source_invariant : GaugeInvariant (source G m).f := by
  intro t X
  rw [source_eq,Native.face_gauge_invariant,source_eq]

theorem source_nonneg : 0 ≤ (source G m).f := by
  intro X
  rw [source_eq]
  exact (mask G).nonneg

theorem source_flat {X : Config G m} (h : face X < level G/2) :
    (source G m).f X = 0 := by
  rw [source_eq]
  by_contra he
  have he' : face X ∈ Function.support (mask G) := he
  rw [(mask G).support_eq,Metric.mem_ball,Real.dist_eq] at he'
  change |face X - level G| < level G/2 at he'
  linarith [abs_lt.mp he']

theorem source_peak (hG : G.Simple) (hm : 1 < m.val) : ∃ X, (source G m).f X = 1 := by
  obtain ⟨X,hX⟩ := realize hm (price_positive hG).choose
  refine ⟨X,?_⟩
  have eq : face X = level G := by rw [level,dif_pos hG,hX]
  rw [source_eq,eq]
  exact (mask G).one_of_mem_closedBall (Metric.mem_closedBall_self (mask G).rIn_pos.le)

variable {r : Rep G m}

theorem mean_positive (g : Positive r) {P : Test G m}
    (hp : 0 ≤ P.f) {X : Config G m} (hx : 0 < P.f X) :
    0 < ∫ Y, P.f Y ∂law r := by
  haveI : (prior G m).IsOpenPosMeasure := by unfold prior; infer_instance
  rw [g.integrate]
  have hc : Continuous (fun Y => P.f Y * Flux.density r Y) := P.cont.mul g.continuous_density
  exact integral_pos_of_integrable_nonneg_nonzero hc (integrable hc)
    (fun Y => mul_nonneg (hp _) (g.density_pos _).le) (mul_pos hx (g.density_pos X)).ne'

variable [PreconnectedSpace G.El] [IsProbabilityMeasure (law r)]

theorem separated (g : Positive r) (P : Test G m)
    (sep : ∀ X, P.f X ≠ 0 → Native.face X < level G/2)
    {u : Forms (law r)} (hu : Inverse (law r) (source G m) u) :
    -⟪u,grad (law r) P⟫_ℝ =
      (∫ X, (source G m).f X ∂law r) * (∫ X, P.f X ∂law r) := by
  rw [((characterization g _ _).mp hu).2 P,← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  filter_upwards with X
  by_cases h : P.f X = 0
  · simp [h]
  rw [centered,source_flat (sep X h),zero_sub,neg_mul,neg_neg]

#print axioms source_invariant
#print axioms separated

end YM.HS.Weak
