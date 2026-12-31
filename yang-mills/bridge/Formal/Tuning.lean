import Response

/-!
Continuity of the magnetic measurement on the native shooting interval.
The invariant tests are supported in the clean region. In particular
the definition of a curve never has to control the forced gas away
from its own domain.
-/

set_option autoImplicit false
noncomputable section

namespace YM.HS.Flux

open Filter MeasureTheory Lattice Wilson RG RG.Shoot Native Set
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {G : Gauge} {m : Side}

private theorem diff {A B : Activities G m} {p : BudgetPoint} {δ w ε : ℝ}
    (hA : A.Valid p δ w) (hB : B.Valid p δ w)
    (h : deviation p A B ε) {U : Config G m} (hu : flags p.threshold U = ∅) :
    |A.additive p U - B.additive p U| ≤ ε := by
  obtain ⟨c,_,hb,_,hc,_⟩ := h
  let f (i) := A.regularOccurrence p i U
  let g (i) := B.regularOccurrence p i U
  have hf : Summable f := summable_norm_iff.mp ((Activities.ESeries hA).absolute U)
  have hg : Summable g := summable_norm_iff.mp ((Activities.ESeries hB).absolute U)
  have bound (i) : ‖f i-g i‖ ≤ p.mass (A.reg i).support (c i) := by
    have a (P : Support m) : Healthy p.threshold P U := by simp [Healthy,hu]
    unfold f g Activities.regularOccurrence
    rw [masked_eq _ _ _ _ (a _),masked_eq _ _ _ _ (a _)]
    exact ((hb i).2 U (a _) [] (by simp) (by simp)).trans (p.loMass _ _ (hb i).1)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound hc.2.1
  change |(∑' i, f i) - ∑' i, g i| ≤ ε
  rw [← hf.tsum_sub hg,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum bound hc.2.1).trans hc.2.2)

variable {a : Levels G} {R : Recipe a} {v N k : ℕ}
    {X : Set ℝ} {T : ℝ → Trail a v}

private theorem continuous_regular (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    {U : Config G (a.S.side k v)} (hu : flags (a.budget k).threshold U = ∅) :
    ContinuousOn (fun x => (T x k).activities.additive (a.budget k) U) X := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hc.continuous _ (half_pos he) x hx,self_mem_nhdsWithin] with y hy hY
  have h₀ (s) (hs : s ∈ X) := ((h s hs).prices k le_rfl hk).1
  have ha := (h₀ x hx).valid.labels
  have hb := (h₀ y hY).valid.labels
  rw [(h₀ x hx).point] at ha
  rw [(h₀ y hY).point] at hb
  rw [dist_comm,Real.dist_eq]
  exact (diff ha hb hy hu).trans_lt (half_lt_self he)

private theorem continuous_paths (J : PathData G) (c : Clip) (p : BudgetPoint)
    (U : Config G m) : Continuous (fun β => J.inChannels c p β U) := by
  unfold PathData.inChannels PathData.principal
  apply Continuous.const_mul
  refine continuous_finsetSum _ (fun _ _ => ?_)
  exact ((continuous_id.mul continuous_const).add continuous_const)

private theorem continuous_log (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    {u : G.El} (hu : u^(a.S.side k v).val=1) (ht : G.chord u ≤ (a.budget k).threshold) :
    ContinuousOn (fun x => logRatio (density (T x k)) u) X := by
  have H := continuous_paths (R.path N k) (a.params k).clip (a.budget k) (field (a.S.side k v) u)
  have hE := continuous_regular h hk hc (clean hu ht)
  apply ((H.comp_continuousOn hc.beta).add hE).congr
  intro x hx
  obtain ⟨hl,lo,_⟩ := (h x hx).prices k le_rfl hk
  have hb : 0 ≤ (T x k).beta := (half_pos (zero_lt_one.trans (a.fits.delayed k))).le.trans lo
  have ht' : G.chord u ≤ (T x k).p.threshold := by rwa [hl.point]
  dsimp only [Pi.add_apply,Function.comp_apply]
  rw [identity (native (h x hx) _ le_rfl hk).1 hl.valid hb hu ht',
    hl.point,hl.clip,hl.path]

theorem curve_ideal [PreconnectedSpace G.El] (hG : G.Simple)
    (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    (ha : Accurate R k) : ContinuousOn (fun x => Weak.read (law (T x k)) (a.params k).clip (rotor a v k)) X := by
  have hu := ha.2.1 v
  have ht : G.chord (rotor a v k) ≤ (a.budget k).threshold :=
    hu.2.2.trans (small (ha.1.trans (by norm_num)))
  have hi : (rotor a v k)⁻¹^(a.S.side k v).val=1 := by rw [inv_pow,hu.1,inv_one]
  have ht' : G.chord (rotor a v k)⁻¹ ≤ (a.budget k).threshold := by rwa [Gauge.chord_inv]
  apply (((continuous_log h hk hc hu.1 ht).add (continuous_log h hk hc hi ht')).div_const
    (volume (a.S.side k v)*weight (G:=G) (a.params k).clip (rotor a v k))).congr
  intro x hx
  exact read_equal hG (h x hx) k le_rfl hk

private theorem continuous_entry (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    {Y : Config G (a.S.side k v)} (hy : flags (a.budget k).threshold Y = ∅) :
    ContinuousOn (fun x => (T x k).eval Y) X := by
  let V : ℝ := Fintype.card (Site (a.S.side k v))
  have p := continuous_paths (R.path N k) (a.params k).clip (a.budget k) Y
  have E := continuous_regular h hk hc hy
  apply (Real.continuous_exp.comp_continuousOn (((hc.v.mul (continuousOn_const (c:=V))).sub (p.comp_continuousOn hc.beta)).sub E)).congr
  intro x hx
  have hl := ((h x hx).prices _ le_rfl hk).1
  simp only [Rep.eval,Rep.exponent,hl.point,Activities.gas_one _ _ hy,mul_one,hl.clip,hl.path]
  rfl

private theorem local_integral (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    {Y : Config G (a.S.side k v)} {ε : ℝ} {P : Weak.Test G (a.S.side k v)}
    (hp : Localized a v k Y ε P) :
    ContinuousOn (fun x => ∫ U, P.f U * (T x k).eval U ∂prior G (a.S.side k v)) X := by
  intro x hx
  let C := (T x k).eval Y + 1
  have he : ∀ᶠ z in 𝓝[X] x, (T z k).eval Y < C :=
    (continuous_entry h hk hc (hp.clean _ hp.positive.ne') x hx).eventually
      (gt_mem_nhds (lt_add_one _))
  let F (z : ℝ) (U) := P.f U * (T z k).eval U
  refine tendsto_integral_filter_of_dominated_convergence (F:=F)
    (fun U => P.f U * (Real.exp ε * C)) ?_ ?_ (Weak.integrable (P.cont.mul continuous_const)) ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact (P.cont.mul (continuous_eval (h z hz) _ le_rfl hk)).aestronglyMeasurable
  · filter_upwards [he,self_mem_nhdsWithin] with z hz hZ
    filter_upwards with U
    have hu := (native (h z hZ) _ le_rfl hk).1.pos U
    change ‖P.f U * (T z k).eval U‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hp.nonneg _) hu.le)]
    by_cases hw : P.f U = 0
    · simp [hw]
    obtain ⟨t,ht⟩ := hp.support U hw
    have hh := (stability (h z hZ) le_rfl hk ht).1
    rw [invariant (h z hZ) le_rfl hk t U] at hh
    exact mul_le_mul_of_nonneg_left
      (hh.trans (mul_le_mul_of_nonneg_left hz.le (Real.exp_pos _).le)) (hp.nonneg _)
  filter_upwards with U
  by_cases hw : P.f U = 0
  · simp [F,hw]; exact tendsto_const_nhds
  exact tendsto_const_nhds.mul (continuous_entry h hk hc (hp.clean U hw) x hx)

theorem local_log (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    {Y : Config G (a.S.side k v)} {ε : ℝ} {P : Weak.Test G (a.S.side k v)}
    (hp : Localized a v k Y ε P) :
    ContinuousOn (fun x => unnormalized (T x k) P) X :=
  ((local_integral h hk hc hp).log fun x hx =>
    (hp.evaluation (h x hx) le_rfl hk).ne').sub continuousOn_const

theorem curve [PreconnectedSpace G.El] (hG : G.Simple)
    (h : ∀ x ∈ X, Competes R v N k (T x))
    (hk : k ≤ N) (hc : Curve (a.budget k) (fun x => T x k) X)
    (ha : Accurate R k) : ContinuousOn (fun x => Z (T x) k) X := by
  rcases X.eq_empty_or_nonempty with hX | ⟨x,hx⟩
  · rw [hX]; exact continuousOn_empty _
  have j := tested (h x hx) le_rfl hk (ha.2.1 v) ha.1 (half_pos (rate_pos a k))
  have a₀ := local_log h hk hc j.flat
  have a₁ := local_log h hk hc j.plus
  have a₂ := local_log h hk hc j.minus
  have good : ContinuousOn (fun z =>
      triple a k v (rotor a v k) (rate a k/2) (unnormalized (T z k))) X :=
    ((((continuousOn_const (c:=(2:ℝ))).mul a₀).sub a₁).sub a₂).div_const _
  exact good.congr fun z hz => j.computation hG (h z hz) le_rfl hk

/-- At every depth and every volume one can prescribe the same physical
response at the terminal mesh. Here the top Wilson parameter is selected. -/
theorem shoot [PreconnectedSpace G.El] (hG : G.Simple) (hd : Drifting a)
    (ready : ∀ N v, R.Issues N v) (ha : Accurate R k) (hk : k ≤ N)
    (v : ℕ) {z : ℝ}
    (low : floorBeta a k + rate a k ≤ z) (high : z ≤ ceilBeta a k-rate a k) :
    ∃ T : Trail a v, Competes R v N k T ∧ Z T k = z := by
  obtain ⟨l,u,hlu,F,hF,hc,hl,hu⟩ := steps v N (ready N v) hG hd k hk
  have left := left_mem_Icc.mpr hlu
  have right := right_mem_Icc.mpr hlu
  have h₁ := abs_le.mp (ha.2.2 v N k _ (hF l left) le_rfl hk)
  have h₂ := abs_le.mp (ha.2.2 v N k _ (hF u right) le_rfl hk)
  have h₃ : z ∈ Icc (Z (F l) k) (Z (F u) k) := by constructor <;> linarith
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hlu (curve hG hF hk hc ha) h₃
  exact ⟨F x,hF x hx,he⟩

#print axioms curve
#print axioms shoot

end YM.HS.Flux
