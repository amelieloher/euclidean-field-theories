import Neighborhood

/-!
Measurement by three scalar entries of the same inverse.
The local source and all three testing differentials are invariant.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native Weak Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side}

namespace Weak

def solution (μ : Measure (Config G m)) [IsFiniteMeasure μ] (F : Test G m) : Forms μ := by
  classical
  exact if h : ∃ u, Inverse μ F u then h.choose else 0

def output (μ : Measure (Config G m)) (P : Test G m) : ℝ := by
  classical
  exact if _ : IsFiniteMeasure μ then
    -⟪solution μ (source G m), grad μ P⟫_ℝ else 0

theorem solved [PreconnectedSpace G.El] {r : Rep G m} (g : Positive r)
    [IsProbabilityMeasure (law r)] :
    Inverse (law r) (source G m) (solution (law r) (source G m)) ∧ ∀ P,
      output (law r) P = -⟪solution (law r) (source G m), grad (law r) P⟫_ℝ := by
  classical
  have h := (unique_inverse g (source G m)).exists
  constructor
  · rw [solution,dif_pos h]
    exact h.choose_spec
  intro P
  rw [output,dif_pos (inferInstance : IsFiniteMeasure (law r))]

def logOutput (μ : Measure (Config G m)) (P : Test G m) :=
  Real.log (output μ P) - Real.log (∫ Y, P.f Y ∂prior G m)

end Weak

namespace Flux

def unnormalized (r : Rep G m) (P : Test G m) :=
  Real.log (∫ Y, P.f Y * r.eval Y ∂prior G m) - Real.log (∫ Y, P.f Y ∂prior G m)

def offset (r : Rep G m) := Real.log (∫ Y, (Weak.source G m).f Y ∂law r) - Real.log (mass r)

variable {a : Levels G} {R : Recipe a} {v N k i : ℕ} {T : Trail a v}
  {ε : ℝ} {X : Config G (a.S.side i v)} {P : Test G (a.S.side i v)}

theorem admissible (a : Levels G) (i v : ℕ) : 1 < (a.S.side i v).val :=
  lt_of_lt_of_le (by decide : 1<4)
    (Nat.le_of_dvd (a.S.side i v).property (a.S.side_four i v))

theorem Localized.output_eq [PreconnectedSpace G.El] (h : Localized a v i X ε P)
    (hG : G.Simple) (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N) :
    0 < output (law (T i)) P ∧
      logOutput (law (T i)) P = unnormalized (T i) P + offset (T i) := by
  have g := Native.positive trial i hk hn
  haveI := g.toGenuine.probability
  have u := Weak.solved g
  have e := (u.2 P).trans (Weak.separated g P h.separated u.1)
  obtain ⟨Y,hY⟩ := source_peak hG (admissible a i v)
  have hp := mean_positive g (P:=Weak.source G _) source_nonneg
    (X:=Y) (by rw [hY]; exact one_pos)
  rw [logOutput,e]
  refine ⟨mul_pos hp (h.true_mass trial hk hn),?_⟩
  rw [Real.log_mul hp.ne' (h.true_mass trial hk hn).ne',g.toGenuine.formula P.f,
    Real.log_div (h.evaluation trial hk hn).ne' g.mass_pos.ne',unnormalized,offset]
  ring

def loc (a : Levels G) (i v : ℕ) (u : G.El) (η : ℝ) :=
  η * (volume (a.S.side i v)*weight (G:=G) (a.params i).clip u) / 4

def testing (a : Levels G) (i v : ℕ) (u : G.El) (η : ℝ) :=
  probe a v i (loc a i v u η)

def triple (a : Levels G) (i v : ℕ) (u : G.El) (η : ℝ)
    (f : Test G (a.S.side i v) → ℝ) :=
  let p := testing a i v u η
  (2*f (p 1) - f (p (field _ u)) - f (p (field _ u⁻¹))) /
    (volume (a.S.side i v)*weight (G:=G) (a.params i).clip u)

/-- Only three numbers depend on the probability law. -/
def observeThree (a : Levels G) (i v : ℕ) (u : G.El) (η : ℝ)
    (μ : Measure (Config G (a.S.side i v))) :=
  triple a i v u η (logOutput μ)

variable {u : G.El} {η : ℝ}

structure Tested (a : Levels G) (i v : ℕ) (u : G.El) (η : ℝ) : Prop where
  positive : 0 < volume (a.S.side i v)*weight (G:=G) (a.params i).clip u
  flat : Localized a v i 1 (loc a i v u η) (testing a i v u η 1)
  plus : Localized a v i (field _ u) (loc a i v u η) (testing a i v u η (field _ u))
  minus : Localized a v i (field _ u⁻¹) (loc a i v u η) (testing a i v u η (field _ u⁻¹))

private lemma centered_field (hu : u^(a.S.side i v).val=1)
    (ht : G.chord u < (a.budget i).threshold) :
    center a v i (field _ u) := by
  constructor
  · simp [Native.face,field,shear,faceValue,square,travel,
      show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide]
  obtain ⟨q,w,hw,h,_⟩ := channels hu 1
  have e : pull 1 0 (field (G:=G) (a.S.side i v) u) = field _ u := by
    rw [pull_one]
    funext j
    simp [translate]
  rw [e] at h
  exact fun z => lt_of_le_of_lt (h.chord z) (by rcases hw with rfl|rfl <;> simpa using ht)

theorem tested (trial : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N)
    (hu : Fit a i u v) (hr : rate a i ≤ 1/4) (he : 0 < η) : Tested a i v u η := by
  have hpath := (trial.prices i hk hn).1.valid.paths
  rw [(trial.prices i hk hn).1.clip] at hpath
  have hd := (pow_pos (rate_pos a i) 21).trans_le hu.2.1
  have hp := mul_pos (volume_pos (a.S.side i v))
    ((mul_pos (a.params i).clip.quadratic_pos (sq_pos_of_pos hd)).trans_le (weight_ge hpath u))
  have hs : 0 < loc a i v u η := div_pos (mul_pos he hp) (by norm_num)
  have ht : G.chord u < (a.budget i).threshold := by
    have hm : 1 ≤ a.clock.monitor i := Real.one_le_exp (sq_nonneg _)
    apply lt_of_le_of_lt hu.2.2
    change 2*rate a i^21 < a.clock.threshold i
    rw [Calendar.threshold,coupling,pow_succ,mul_left_comm]
    exact mul_lt_mul_of_pos_left (by linarith) (pow_pos (rate_pos ..) _)
  have z : center a v i 1 := by
    rw [← one_field G (a.S.side i v)]
    exact centered_field (one_pow _) (by rw [Gauge.chord_one]; exact (a.budget i).threshold_pos)
  refine ⟨hp,local_spec z hs,local_spec (centered_field hu.1 ht) hs,?_⟩
  exact local_spec (centered_field (by rw [inv_pow,hu.1,inv_one])
    (by rwa [Gauge.chord_inv])) hs

namespace Tested

variable [PreconnectedSpace G.El] (tests : Tested a i v u η)

include tests

theorem computation (hG : G.Simple) (trial : Competes R v N k T)
    (hk : k ≤ i) (hn : i ≤ N) :
    observeThree a i v u η (law (T i)) = triple a i v u η (unnormalized (T i)) := by
  simp only [observeThree,triple]
  rw [(tests.flat.output_eq hG trial hk hn).2,(tests.plus.output_eq hG trial hk hn).2,
    (tests.minus.output_eq hG trial hk hn).2]
  ring

theorem accuracy (hG : G.Simple) (trial : Competes R v N k T)
    (hk : k ≤ i) (hn : i ≤ N) :
    |observeThree a i v u η (law (T i)) -
      stiffness (density (T i)) (a.params i).clip u| ≤ η := by
  have g := (native trial _ hk hn).1
  rw [tests.computation hG trial hk hn]
  have hz (w : G.El) : logRatio (density (T i)) w =
      Real.log ((T i).eval 1) - Real.log ((T i).eval (field _ w)) := by
    rw [logRatio,density,density,div_div_div_cancel_right₀ g.mass_pos.ne',
      Real.log_div (g.pos _).ne' (g.pos _).ne']
  have h (Y : Config G (a.S.side i v))
      (hs : Localized a v i Y (loc a i v u η) (testing a i v u η Y)) :
      |unnormalized (T i) (testing a i v u η Y) - Real.log ((T i).eval Y)| ≤ loc a i v u η :=
    hs.gap trial hk hn
  have x := abs_le.mp (h 1 tests.flat)
  have y := abs_le.mp (h _ tests.plus)
  have z := abs_le.mp (h _ tests.minus)
  unfold loc at x y z
  simp only [triple,stiffness,hz,← sub_div]
  rw [abs_div,abs_of_pos tests.positive,div_le_iff₀ tests.positive,abs_le]
  constructor <;> linarith

end Tested

#print axioms Localized.output_eq
#print axioms tested
#print axioms Tested.accuracy

end Flux
end YM.HS
