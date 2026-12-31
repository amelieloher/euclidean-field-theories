module

public import YMFlow.M1.Defs.Event
public import YMFlow.M1.Defs.Derivs
public import YMFlow.Lib.Critical.Critical05
public import YMFlow.Lib.Resolvent.Resolvent03
public import YMFlow.Lib.SUChart.SUChart06
public import YMFlow.Lib.SUChart.SUChart07
public import YMFlow.Lib.Critical.RAC1
public import YMFlow.Lib.Graphs.RAA1

/-!
# l.fieldenergy, stage A2: derivatives along a finite slice near the flat field

For a function `F` of the fields whose chart `A ↦ F(exp(A)U)` on the bounded fields (`ℓ^∞`) is `C^n` at `A = 0`
with derivatives at most `M`, at every field `U` with plaquettes at most `δ`, the slice
`t ↦ F(exp(Σ_r t_r Y_r at e_r))` is `C^n` on a ball around `0` with derivatives at most `m! M D^m`; the radius and
`D` depend on the slice and the Haar chart only, not on `F`. The proof changes the base point: near `t`,
`exp(B(t + s)) = exp(ψ_t(s)) exp(B(t))` link by link with `ψ_t(s) = inv(exp(B(t+s)) exp(-B(t)))`, the smooth inverse
`inv` of the Haar chart, and Faà di Bruno's bound.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Topology Matrix.Norms.Frobenius
open Filter

namespace YMFlow.M3.Proofs.FieldEnergyS

variable {N : ℕ} {R : Type} [CommRing R] [DecidableEq R]

/-- The chart `A ↦ F(exp(A)U)` on the bounded fields. -/
def chartB (F : Field R (SU N) → ℝ) (U : Field R (SU N)) (A : Lib.Graphs.AF R N) : ℝ := F (expMul (fun e => A e) U)

omit [CommRing R] in
theorem slE_eq_zero {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) {e : Link R}
    (he : e ∉ Finset.univ.image es) (t : Fin k → ℝ) : YMFlow.Lib.Critical.slE es Ys e t = 0 := by
  rw [YMFlow.Lib.Critical.slE_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hne : e ≠ es r := fun h => he (Finset.mem_image.2 ⟨r, Finset.mem_univ _, h.symm⟩)
  simp [atLink, Pi.single_eq_of_ne hne]

/-- The base change element `exp(B(t+s)) exp(-B(t))` at `e`, in `SU(N)`. -/
def bcSU {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (e : Link R) (p : (Fin k → ℝ) × (Fin k → ℝ)) : SU N :=
  expSU (YMFlow.Lib.Critical.slE es Ys e (p.1 + p.2)) * expSU (-(YMFlow.Lib.Critical.slE es Ys e p.1))

/-- The base change `ψ_t(s)` as a bounded field. -/
def bcPsi (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    Lib.Graphs.AF R N :=
  ∑ e ∈ Finset.univ.image es, lp.singleContinuousLinearMap ℝ (fun _ : Link R => Lie N) ∞ e
    (H.inv ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ))

omit [CommRing R] in
theorem contDiff_bcSU {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (e : Link R) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : (Fin k → ℝ) × (Fin k → ℝ) => ((bcSU es Ys e p : SU N) : YMFlow.Lib.SUChart.Mat N) := by
  have h1 := YMFlow.Lib.Critical.contDiff_expMat (N := N) (n := n)
    ((YMFlow.Lib.Critical.slE es Ys e).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ) +
      ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ)))
  have h2 := YMFlow.Lib.Critical.contDiff_expMat (N := N) (n := n)
    (-(YMFlow.Lib.Critical.slE es Ys e).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ)))
  have e : (fun p : (Fin k → ℝ) × (Fin k → ℝ) => ((bcSU es Ys e p : SU N) : YMFlow.Lib.SUChart.Mat N)) =
      fun p => ((expSU (((YMFlow.Lib.Critical.slE es Ys e).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ) +
        ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin k → ℝ))) p) : SU N) : YMFlow.Lib.SUChart.Mat N) *
        ((expSU ((-(YMFlow.Lib.Critical.slE es Ys e).comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin k → ℝ))) p) : SU N) :
          YMFlow.Lib.SUChart.Mat N) := by
    funext p
    simp [bcSU]
  rw [e]
  exact h1.mul h2

omit [CommRing R] in
theorem bcSU_zero_right {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (e : Link R) (t : Fin k → ℝ) :
    bcSU es Ys e (t, 0) = 1 := by
  simp only [bcSU, add_zero]
  rw [YMFlow.Lib.SUChart.expSU_neg]
  exact mul_inv_cancel _

omit [CommRing R] in
theorem bcPsi_zero_right (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) (t : Fin k → ℝ) :
    bcPsi H es Ys (t, 0) = 0 := by
  have h0 : H.inv ((expSU (0 : Lie N) : SU N) : Matrix (Fin N) (Fin N) ℂ) = 0 :=
    H.inv_left 0 (Metric.mem_ball_self H.r_pos)
  rw [YMFlow.Lib.SUChart.expSU_zero'] at h0
  simp only [bcPsi, bcSU_zero_right, h0, map_zero, Finset.sum_const_zero]

omit [CommRing R] in
theorem contDiffAt_bcPsi (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bcPsi H es Ys) 0 := by
  unfold bcPsi
  refine ContDiffAt.sum fun e _ => ?_
  refine (lp.singleContinuousLinearMap ℝ (fun _ : Link R => Lie N) ∞ e).contDiff.contDiffAt.comp _ ?_
  have hinv := H.inv_smooth 0 (Metric.mem_ball_self H.r_pos)
  rw [YMFlow.Lib.SUChart.expSU_zero'] at hinv
  have h0 : ((bcSU es Ys e 0 : SU N) : Matrix (Fin N) (Fin N) ℂ) = ((1 : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
    have : (0 : (Fin k → ℝ) × (Fin k → ℝ)) = (0, 0) := rfl
    rw [this, bcSU_zero_right]
  rw [← h0] at hinv
  exact ContDiffAt.comp (g := H.inv) (f := fun p => ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ))
    (0 : (Fin k → ℝ) × (Fin k → ℝ)) hinv (contDiff_bcSU es Ys e).contDiffAt

omit [CommRing R] in
/-- Near `0`, the base change element lies in the image of the ball of the chart, where `exp ∘ inv = id`. -/
theorem eventually_exp_inv (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) :
    ∀ᶠ p in 𝓝 (0 : (Fin k → ℝ) × (Fin k → ℝ)), ∀ e ∈ Finset.univ.image es,
      expSU (H.inv ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ)) = bcSU es Ys e p := by
  rw [Filter.eventually_all_finset]
  intro e _
  have hc : Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => bcSU es Ys e p :=
    continuous_induced_rng.2 (contDiff_bcSU es Ys e (n := 0)).continuous
  have hmem : bcSU es Ys e 0 ∈ expSU '' Metric.ball (0 : Lie N) H.r := by
    have : (0 : (Fin k → ℝ) × (Fin k → ℝ)) = (0, 0) := rfl
    rw [this, bcSU_zero_right]
    exact ⟨0, Metric.mem_ball_self H.r_pos, YMFlow.Lib.SUChart.expSU_zero'⟩
  filter_upwards [hc.continuousAt.preimage_mem_nhds (H.image_open.mem_nhds hmem)] with p hp
  obtain ⟨X, hX, hXe⟩ := Set.mem_preimage.1 hp
  rw [← hXe, H.inv_left X hX]

omit [CommRing R] in
/-- The value of `ψ` at a link of the slice. -/
theorem bcPsi_apply_mem (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) {e : Link R} (he : e ∈ Finset.univ.image es) :
    bcPsi H es Ys p e = H.inv ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ) := by
  unfold bcPsi
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single e]
  · simp [lp.singleContinuousLinearMap_apply]
  · intro e' _ hne
    simp [lp.singleContinuousLinearMap_apply, Pi.single_eq_of_ne (Ne.symm hne)]
  · intro h; exact absurd he h

omit [CommRing R] in
theorem bcPsi_apply_not_mem (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) {e : Link R} (he : e ∉ Finset.univ.image es) : bcPsi H es Ys p e = 0 := by
  unfold bcPsi
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun e' he' => ?_
  have hne : e ≠ e' := fun h => he (h ▸ he')
  simp [lp.singleContinuousLinearMap_apply, Pi.single_eq_of_ne hne]

omit [CommRing R] in
/-- **The base change**: near `0`, `exp(B(t + s)) = exp(ψ_t(s)) exp(B(t))`. -/
theorem expField_slice_eq (H : HaarChart N) {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N)
    {p : (Fin k → ℝ) × (Fin k → ℝ)}
    (hp : ∀ e ∈ Finset.univ.image es,
      expSU (H.inv ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ)) = bcSU es Ys e p) :
    expField (0 + ∑ r, (p.1 + p.2) r • atLink (es r) (Ys r)) =
      expMul (fun e => bcPsi H es Ys p e) (expField (0 + ∑ r, p.1 r • atLink (es r) (Ys r))) := by
  funext e
  simp only [zero_add, expField, expMul]
  rw [← YMFlow.Lib.Critical.slE_apply, ← YMFlow.Lib.Critical.slE_apply]
  by_cases he : e ∈ Finset.univ.image es
  · rw [bcPsi_apply_mem H es Ys p he, hp e he, bcSU, mul_assoc, YMFlow.Lib.SUChart.expSU_neg_mul, mul_one]
  · rw [bcPsi_apply_not_mem H es Ys p he, slE_eq_zero es Ys he, slE_eq_zero es Ys he,
      YMFlow.Lib.SUChart.expSU_zero', one_mul]

omit [CommRing R] in
/-- Near the flat field the slice has small components. -/
theorem eventually_slE_small {k : ℕ} (es : Fin k → Link R) (Ys : Fin k → Lie N) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ e, ‖(0 + ∑ r, t r • atLink (es r) (Ys r)) e‖ ≤ a := by
  have h : ∀ᶠ t in 𝓝 (0 : Fin k → ℝ), ∀ e ∈ Finset.univ.image es, ‖YMFlow.Lib.Critical.slE es Ys e t‖ < a := by
    rw [Filter.eventually_all_finset]
    intro e _
    have hc : Continuous fun t => ‖YMFlow.Lib.Critical.slE es Ys e t‖ := (YMFlow.Lib.Critical.slE es Ys e).continuous.norm
    have h0 : ‖YMFlow.Lib.Critical.slE es Ys e 0‖ < a := by rw [map_zero, norm_zero]; exact ha
    exact hc.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [h] with t ht e
  rw [zero_add, ← YMFlow.Lib.Critical.slE_apply]
  by_cases he : e ∈ Finset.univ.image es
  · exact (ht e he).le
  · rw [slE_eq_zero es Ys he, norm_zero]; exact ha.le

/-- **Derivatives along a finite slice near the flat field** (stage A2): from bounds `M` of the chart
`A ↦ F(exp(A)U)` at `A = 0` at every field `U` with small plaquettes, the slice `t ↦ F(exp(Σ t_r Y_r at e_r))` is
`C^n` on a ball with derivatives at most `m! M D^m`; `ρ` and `D` do not depend on `F` and `M`. -/
theorem slice_near (H : HaarChart N) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (es : Fin k → Link R)
    (Ys : Fin k → Lie N) (n : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ (F : Field R (SU N) → ℝ) (M : ℝ),
      (∀ U : Field R (SU N), (∀ p : Plaq R, absSU (hol U p) ≤ δ) →
        ContDiffAt ℝ n (chartB F U) 0 ∧ ∀ i ≤ n, ‖iteratedFDeriv ℝ i (chartB F U) 0‖ ≤ M) →
      ∀ t ∈ Metric.ball (0 : Fin k → ℝ) ρ,
        ContDiffAt ℝ n (fun t : Fin k → ℝ => F (expField (0 + ∑ r, t r • atLink (es r) (Ys r)))) t ∧
        ∀ m ≤ n, ‖iteratedFDeriv ℝ m
          (fun t : Fin k → ℝ => F (expField (0 + ∑ r, t r • atLink (es r) (Ys r)))) t‖ ≤
            m.factorial * M * D ^ m := by
  set Ψ := bcPsi (R := R) H es Ys with hΨdef
  have hΨ : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Ψ 0 := contDiffAt_bcPsi H es Ys
  set K : ℕ → ℝ := fun i => ‖iteratedFDeriv ℝ i Ψ 0‖ + 1 with hK
  have hK0 : ∀ i, 0 ≤ K i := fun i => by positivity
  set D := YMFlow.Lib.Critical.cFB K n with hD
  have hD0 : 0 ≤ D := zero_le_one.trans (YMFlow.Lib.Critical.one_le_cFB hK0 n)
  -- the conditions near `(0, 0)`
  have hev : ∀ᶠ p in 𝓝 (0 : (Fin k → ℝ) × (Fin k → ℝ)), ContDiffAt ℝ n Ψ p ∧
      (∀ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i Ψ p‖ < K i) ∧
      ∀ e ∈ Finset.univ.image es,
        expSU (H.inv ((bcSU es Ys e p : SU N) : Matrix (Fin N) (Fin N) ℂ)) = bcSU es Ys e p := by
    refine ((hΨ.of_le (by exact_mod_cast le_top)).eventually (by simp)).and
      ((Filter.eventually_all_finset _).2 fun i _ => ?_) |>.and (eventually_exp_inv H es Ys) |>.mono
        fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩
    have hc : ContinuousAt (fun p => ‖iteratedFDeriv ℝ i Ψ p‖) 0 :=
      (hΨ.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).norm
    exact hc.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨ρ', hρ', hsm⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_slE_small (R := R) es Ys (a := δ / 4)
    (by positivity))
  refine ⟨min ε ρ', lt_min hε hρ', D, hD0, fun F M hF t ht => ?_⟩
  have htε : ‖t‖ < ε := by
    rw [Metric.mem_ball, dist_zero_right] at ht; exact ht.trans_le (min_le_left _ _)
  have htρ : t ∈ Metric.ball (0 : Fin k → ℝ) ρ' := by
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢; exact ht.trans_le (min_le_right _ _)
  set U : Field R (SU N) := expField (0 + ∑ r, t r • atLink (es r) (Ys r)) with hUdef
  have hU : ∀ p : Plaq R, absSU (hol U p) ≤ δ := by
    intro p
    have h1 := YMFlow.Lib.Resolvent.absSU_hol_le hN U (a := δ / 4) (fun e =>
      (YMFlow.Lib.SUChart.absSU_expSU_le hN _).trans (hsm t htρ e)) p
    linarith
  obtain ⟨hFc, hFb⟩ := hF U hU
  have hmem : ∀ s ∈ Metric.ball (0 : Fin k → ℝ) ε, (t, s) ∈ Metric.ball (0 : (Fin k → ℝ) × (Fin k → ℝ)) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs ⊢
    rw [Prod.norm_mk]; exact max_lt htε hs
  have ht0 : (t, (0 : Fin k → ℝ)) ∈ Metric.ball (0 : (Fin k → ℝ) × (Fin k → ℝ)) ε :=
    hmem 0 (Metric.mem_ball_self hε)
  obtain ⟨hΨt, hKt, -⟩ := hball _ ht0
  set g := fun t : Fin k → ℝ => F (expField (0 + ∑ r, t r • atLink (es r) (Ys r))) with hg
  set φ : (Fin k → ℝ) → Lib.Graphs.AF R N := fun s => Ψ (t, s) with hφ
  have hφ0 : φ 0 = 0 := bcPsi_zero_right H es Ys t
  have heq : (fun s => g (t + s)) =ᶠ[𝓝 0] chartB F U ∘ φ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with s hs
    have hp := (hball _ (hmem s hs)).2.2
    simp only [hg, Function.comp_apply, chartB, hφ, hΨdef]
    exact congrArg F (expField_slice_eq H es Ys (p := (t, s)) hp)
  have hφc : ∀ m ≤ n, ContDiffAt ℝ m φ 0 ∧
      ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i φ 0‖ ≤ D ^ i := by
    intro m hm
    have hj := YMFlow.Lib.Critical.jet_partial (k := m) (hΨt.of_le (by exact_mod_cast hm))
    refine ⟨hj.1, fun i h1 hi => ?_⟩
    have hj' := YMFlow.Lib.Critical.jet_partial (k := i) (hΨt.of_le (by exact_mod_cast hi.trans hm))
    refine hj'.2.trans ((hKt i (Finset.mem_range.2 (by omega))).le.trans ?_)
    exact YMFlow.Lib.Critical.le_cFB_pow hK0 h1 (hi.trans hm)
  have hcomp : ∀ m ≤ n, ContDiffAt ℝ m (chartB F U ∘ φ) 0 := fun m hm =>
    ContDiffAt.comp (0 : Fin k → ℝ) (by rw [hφ0]; exact hFc.of_le (by exact_mod_cast hm)) (hφc m hm).1
  have hsh : ∀ m, iteratedFDeriv ℝ m g t = iteratedFDeriv ℝ m (fun s => g (t + s)) 0 := fun m => by
    rw [iteratedFDeriv_comp_add_left, add_zero]
  refine ⟨?_, fun m hm => ?_⟩
  · have h1 : ContDiffAt ℝ n (fun s => g (t + s)) 0 := (hcomp n le_rfl).congr_of_eventuallyEq heq
    have h2 : g = (fun s => g (t + s)) ∘ fun z => z - t := by
      funext z; simp
    rw [h2]
    exact ContDiffAt.comp t (by simpa using h1) ((contDiff_id.sub contDiff_const).contDiffAt)
  · rw [hsh, (heq.iteratedFDeriv ℝ m).eq_of_nhds]
    refine YMFlow.Lib.Taylor.norm_iteratedFDeriv_comp_le_at_Mixed
      (by rw [hφ0]; exact hFc.of_le (by exact_mod_cast hm)) (hφc m hm).1 (fun i hi => ?_) (hφc m hm).2
    rw [hφ0]; exact hFb i (hi.trans hm)

end YMFlow.M3.Proofs.FieldEnergyS
