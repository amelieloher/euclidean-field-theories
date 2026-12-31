import Readings

/-!
A one-loop response on one fixed, varying-stage schedule. There is
a single local source and three gauge-invariant tests, each supported
near a magnetic orbit. At each site count we use the same rule for all
bare depths and all trials in the band.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {a : Levels G} {R : Recipe a}

def rotor (a : Levels G) (v i : ℕ) : G.El := by
  classical
  exact if h : ∃ u, Fit a i u v then h.choose else 1

/-- Only the law and the schedule enter. -/
def observe (a : Levels G) (v i : ℕ) (μ : Measure (Config G (a.S.side i v))) : ℝ :=
  observeThree a i v (rotor a v i) (rate a i/2) μ

abbrev Z {v : ℕ} (T : Trail a v) (i : ℕ) :=
  observe a v i (law (T i))

lemma fit_chosen {i v} (h : ∃ u, Fit a i u v) : Fit a i (rotor a v i) v := by
  classical
  rw [rotor,dif_pos h]
  exact h.choose_spec

theorem side_gt (a : Levels G) (i v : ℕ) : 1 < (a.S.side i v).val :=
  lt_of_lt_of_le (by decide : 1<4)
    (Nat.le_of_dvd (a.S.side i v).property (a.S.side_four i v))

theorem realized [PreconnectedSpace G.El] {v N k : ℕ} {T : Trail a v}
    (trial : Competes R v N k T) (i : ℕ) (hk : k ≤ i) (hn : i ≤ N) :
    ∃ hp : IsProbabilityMeasure (law (T i)),
      letI := hp
      Weak.Signal (law (T i)) (Weak.signal (law (T i))) ∧
      ∃! u, Weak.Inverse (law (T i)) (Weak.elementary G (a.S.side i v)) u ∧
        ⟪u,Weak.grad (law (T i)) (Weak.elementary G (a.S.side i v))⟫_ℝ =
          Native.variance (T i) := by
  have g := Native.positive trial i hk hn
  haveI := g.toGenuine.probability
  exact ⟨inferInstance, Weak.signal_exists g,Weak.elementary_inverse g⟩

theorem read_equal [PreconnectedSpace G.El] (hG : G.Simple)
    {v N k : ℕ} {T : Trail a v} (trial : Competes R v N k T)
    (i : ℕ) (hk : k ≤ i) (hn : i ≤ N) :
    Weak.read (law (T i)) (a.params i).clip (rotor a v i) =
      stiffness (density (T i)) (a.params i).clip (rotor a v i) := by
  have g := Native.positive trial i hk hn
  haveI := g.toGenuine.probability
  exact Weak.cancels g hG (side_gt a i v) _ _

/-- Per-level availability and uniform comparison, with no limit in
the period index or in the number of preceding blockings. -/
def Accurate (R : Recipe a) (i : ℕ) : Prop :=
  rate a i ≤ 1/4 ∧ (∀ v, Fit a i (rotor a v i) v) ∧
  ∀ v N k (T : Trail a v), Competes R v N k T → k ≤ i → i ≤ N →
    |Z T i - (T i).beta| ≤ rate a i

lemma measured [PreconnectedSpace G.El] (hG : G.Simple) (hd : Delayed a)
    {v N k i : ℕ} {T : Trail a v} (h : Competes R v N k T) (hk : k ≤ i) (hn : i ≤ N)
    (hr : rate a i ≤ 1/4) (hu : Fit a i (rotor a v i) v) :
    |Z T i - (T i).beta| ≤ rate a i := by
  have hc := (tested h hk hn hu hr (half_pos (rate_pos a i))).accuracy hG h hk hn
  have hp := (compare h hk hn (by linarith) hu).trans (cost_fits hd i)
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hp).trans (by linarith))

theorem accurate {n : ℕ} {b : Levels (SU.group n)} (R : Recipe b) (h : Delayed b) :
    ∀ᶠ i in atTop, Accurate R i := by
  haveI := SU.connected n
  filter_upwards [Special.available b] with i hi
  refine ⟨hi.1,fun v => fit_chosen (hi.2 v),fun v N k T ht hk hn => ?_⟩
  exact measured (SU.simple n) h ht hk hn hi.1 (fit_chosen (hi.2 v))

variable {α : Type*} {l : Filter α} {i : α → ℕ}

private theorem close (hG : G.Simple) (h : ∀ᶠ j in atTop, Accurate R j)
    (hi : Tendsto i l atTop) {N p k : α → ℕ} (T : ∀ x, Trail a (p x))
    (hT : ∀ x, Competes R (p x) (N x) (k x) (T x))
    (hk : ∀ x, k x ≤ i x) (hn : ∀ x, i x ≤ N x) :
    Tendsto (fun x => Z (T x) (i x) - (T x (i x)).beta) l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) _ ((rate_zero hG a).comp hi)
  filter_upwards [hi.eventually h] with x hx
  exact hx.2.2 _ _ _ (T x) (hT x) (hk x) (hn x)

theorem slope (hG : G.Simple) (h : ∀ᶠ j in atTop, Accurate R j)
    (hi : Tendsto i l atTop) {N p k : α → ℕ} (T : ∀ x, Trail a (p x))
    (hT : ∀ x, Competes R (p x) (N x) (k x) (T x))
    (hk : ∀ x, k x ≤ i x) (hn : ∀ x, i x < N x) :
    (∀ᶠ x in l, 0 < Z (T x) (i x) ∧ Z (T x) (i x) < Z (T x) (i x+1)) ∧
    Tendsto (fun x => (Z (T x) (i x+1) - Z (T x) (i x))/width a (i x))
      l (𝓝 G.slopeConstant) ∧
    Tendsto (fun x => (g (Z (T x) (i x))-g (Z (T x) (i x+1))) /
      (width a (i x)*g (Z (T x) (i x+1))^3)) l (𝓝 (G.slopeConstant/2)) :=
  one_loop hG hi T hT hk hn
    (close hG h hi T hT hk (fun x => (hn x).le))
    (close hG h ((tendsto_add_atTop_nat 1).comp hi) T hT
      (fun x => (hk x).trans (Nat.le_succ _)) hn)

def GoodStep (a : Levels G) (ε : ℝ) (i : ℕ) (x y : ℝ) : Prop :=
  0 < x ∧ x < y ∧
  |(y-x)/width a i-G.slopeConstant| < ε ∧
  |(g x-g y)/(width a i*g y^3)-G.slopeConstant/2| < ε

/-- Uniform in depth, period, and the admitted trial. -/
theorem every_step (hG : G.Simple) (h : ∀ᶠ j in atTop, Accurate R j)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ p N k (T : Trail a p), Competes R p N k T →
      k ≤ j → j < N → GoodStep a ε j (Z T j) (Z T (j+1)) := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose i hi p N k T ht h₁ h₂ bad using hn
  have lim : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨increasing,linear,cubic⟩ := slope hG h lim T ht h₁ h₂
  obtain ⟨x,⟨a₁,a₂⟩,b,c⟩ := (increasing.and
      ((Metric.tendsto_nhds.mp linear ε he).and (Metric.tendsto_nhds.mp cubic ε he))).exists
  rw [Real.dist_eq] at b c
  exact bad x ⟨a₁,a₂,b,c⟩

#print axioms realized
#print axioms accurate
#print axioms slope
#print axioms every_step

end YM.HS.Flux
