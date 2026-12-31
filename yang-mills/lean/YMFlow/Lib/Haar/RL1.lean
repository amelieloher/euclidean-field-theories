module

public import YMFlow.Paper.Defs.AppBFun
public import YMFlow.Lib.Misc.Misc06
public import YMFlow.Lib.Torus.Torus12

/-!
# YMFlow.Lib.Haar.RL1

Library subject `Haar`: shared declarations and the proof declarations they need,
copied here unchanged except for their names. Sources:

- `YMFlow.M3.Proofs.Compare.Haar`
-/

@[expose] public section

noncomputable section

namespace YMFlow.Lib.Haar

open YMFlow Filter Topology
variable {N : ℕ}

theorem negLogHaar_congr (H H' : HaarChart N) (Y : Lie N) (t : ℝ) (B : Field ℤ (Lie N))
    (h : ∀ e, matAct (Upsilon Y t (ptR e.1) (midpt e)) (B e) ∈ Metric.ball (0 : Lie N) (min H.r H'.r)) :
    negLogHaar H Y t B = negLogHaar H' Y t B :=
  tsum_congr fun e => YMFlow.Lib.Torus.lu_eqOn H H' (h e)

theorem continuous_matAct (M : LieEnd N) : Continuous (matAct M) := by
  unfold matAct
  fun_prop

/-- Near `s = 0` the transported components of `Σ_r s_r u_{α_r}1_{i_r}` on the links `e` (embedded by `emb`) lie in a
given neighbourhood `U` of `0`. -/
theorem eventually_comp {ι : Type} [DecidableEq ι] {l : ℕ} (is : Fin l → ι × LieIdx N)
    (emb : Link ℤ → ι) (hemb : Function.Injective emb) (M : Link ℤ → LieEnd N) {U : Set (Lie N)}
    (hU : IsOpen U) (h0 : (0 : Lie N) ∈ U) :
    ∀ᶠ s in 𝓝 (0 : Fin l → ℝ), ∀ e : Link ℤ,
      matAct (M e) ((∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) (emb e)) ∈ U := by
  have hc : ∀ j : ι, Continuous fun s : Fin l → ℝ =>
      (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) j := by
    intro j
    simp only [Finset.sum_apply, Pi.smul_apply]
    fun_prop
  have hv0 : ∀ j : ι, (∑ r, (0 : Fin l → ℝ) r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) j = 0 := by
    intro j; simp
  have hr : ∀ r : Fin l, ∀ᶠ s in 𝓝 (0 : Fin l → ℝ), ∀ e : Link ℤ, (is r).1 = emb e →
      matAct (M e) ((∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) (emb e)) ∈ U := by
    intro r
    by_cases hx : ∃ e₀, (is r).1 = emb e₀
    · obtain ⟨e₀, he₀⟩ := hx
      have hct := ((continuous_matAct (M e₀)).comp (hc (emb e₀))).continuousAt (x := (0 : Fin l → ℝ))
      have hm : (matAct (M e₀) ∘ fun s : Fin l → ℝ =>
          (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) (emb e₀)) 0 ∈ U := by
        simp only [Function.comp_apply, hv0, YMFlow.Lib.Misc.matAct_zero]; exact h0
      filter_upwards [hct.preimage_mem_nhds (hU.mem_nhds hm)] with s hs e he
      have : e = e₀ := hemb (he.symm.trans he₀)
      subst this
      exact hs
    · exact Eventually.of_forall fun s e he => absurd ⟨e, he⟩ hx
  filter_upwards [eventually_all.2 hr] with s hs e
  by_cases hx : ∃ r, (is r).1 = emb e
  · obtain ⟨r, hr⟩ := hx
    exact hs r e hr
  · have hz : (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2) : ι → Lie N) (emb e) = 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Pi.single_eq_of_ne (fun h => hx ⟨r, h.symm⟩), smul_zero]
    rw [hz, YMFlow.Lib.Misc.matAct_zero]
    exact h0

/-- **The vertices of `𝒲` on the joint space do not depend on the Haar chart.** -/
theorem jointWVert_chart {ε : ℝ} (K : Construction N ε) {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁)
    (H H' : HaarChart N) (X : Lie N) {l : ℕ} (is : Fin l → JLab N) (n : Fin 3) :
    jointWVert K W1 H X is n = jointWVert K W1 H' X is n := by
  unfold jointWVert
  congr 1
  funext t
  unfold labDeriv
  congr 1
  have hU : IsOpen (Metric.ball (0 : Lie N) (min H.r H'.r)) := Metric.isOpen_ball
  have h0 : (0 : Lie N) ∈ Metric.ball (0 : Lie N) (min H.r H'.r) := Metric.mem_ball_self (lt_min H.r_pos H'.r_pos)
  have hf := eventually_comp is Sum.inl Sum.inl_injective
    (fun e => Upsilon (fineX K.b X) t (ptR e.1) (midpt e)) hU h0
  have hc := eventually_comp is Sum.inr Sum.inr_injective (fun e => Upsilon X t (ptR e.1) (midpt e)) hU h0
  have hev : (fun s : Fin l → ℝ => W1.diff (magField (fineX K.b X) t)
        (transField (fineX K.b X) t (jFine (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)))) +
        negLogHaar H (fineX K.b X) t (jFine (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2))) +
        negLogHaar H X t (jCoarse (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)))) =ᶠ[𝓝 0]
      (fun s : Fin l → ℝ => W1.diff (magField (fineX K.b X) t)
        (transField (fineX K.b X) t (jFine (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)))) +
        negLogHaar H' (fineX K.b X) t (jFine (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2))) +
        negLogHaar H' X t (jCoarse (∑ r, s r • Pi.single (is r).1 (lieBasis N (is r).2)))) := by
    filter_upwards [hf, hc] with s h1 h2
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (negLogHaar_congr H H' _ t _ h1))
      (negLogHaar_congr H H' _ t _ h2)
  rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]

/-- **The joint space does not depend on the Haar chart.** -/
theorem jointSpace_chart {ε : ℝ} (K : Construction N ε) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
    (X : Lie N) {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁) (H H' : HaarChart N) :
    jointSpace K W0 X W1 H = jointSpace K W0 X W1 H' := by
  unfold jointSpace
  congr
  funext l _ is n
  exact jointWVert_chart K W1 H H' X is n

theorem calV_chart {ε : ℝ} (K : Construction N ε) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀) (X : Lie N)
    {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁) (J : JointData N) (H H' : HaarChart N) (χ : ℝ → ℝ)
    (R ϑ : ℝ) (n : Fin 3) :
    J.calV K W0 X W1 H χ R ϑ n = J.calV K W0 X W1 H' χ R ϑ n := by
  unfold JointData.calV
  rw [jointSpace_chart K W0 X W1 H H']

theorem calVAbsConv_chart {ε : ℝ} (K : Construction N ε) {c₀ : ℝ} {Cj₀ : ℕ → ℝ} (W0 : LocalAction N c₀ Cj₀)
    (X : Lie N) {c₁ : ℝ} {Cj₁ : ℕ → ℝ} (W1 : LocalAction N c₁ Cj₁) (J : JointData N) (H H' : HaarChart N)
    (χ : ℝ → ℝ) (R ϑ : ℝ) :
    J.CalVAbsConv K W0 X W1 H χ R ϑ ↔ J.CalVAbsConv K W0 X W1 H' χ R ϑ := by
  unfold JointData.CalVAbsConv
  rw [jointSpace_chart K W0 X W1 H H']

end YMFlow.Lib.Haar
