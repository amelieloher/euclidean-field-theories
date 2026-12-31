module

public import SigmaModel.Statements.Screen.Printed
import SigmaModel.Proofs.Bg.Forms.Complexify.Proof
import SigmaModel.Proofs.Screen.Printed.Density
import SigmaModel.Proofs.Screen.LocalTail.Closed.ScreenLocalTail
import SigmaModel.Proofs.Screen.BallEnergy.Energy
import SigmaModel.Proofs.FormCalc.Divergence.SitePairBounds
import SigmaModel.Proofs.Bg.Forms.Codifferential.Rotation
import Mathlib.Tactic.Linarith

/-!
# The first assertion of l.scr.local for square integrable forms (L5773-L5776, L5797)

The bound for real smooth forms passes to the limit: the energy at a set of labels is the square of
a seminorm which is at most the norm. A complex form is split into its real and imaginary parts.
-/

public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace SigmaModel

open FormCalc Bg ScreenBallEnergy

/-- A bound `rc(V) ≤ A m_w(V)` is closed under limits of the forms. -/
private theorem restricted_limit {ι : Type} [Fintype ι] {n : ℕ} {ν : Measure (Config ι n)}
    (v : ι → ℝ) (S : Finset ι) {A : ℝ} (hA : 0 ≤ A) {V : ℕ → FormSp ℝ ν 1} {U : FormSp ℝ ν 1}
    (hV : Tendsto V atTop (𝓝 U)) (h : ∀ k, restrictedCost v S (V k) ≤ A * minCost v (V k)) :
    restrictedCost v S U ≤ A * minCost v U := by
  have H := SitePairBounds.proof
  let G := extGraph ℝ ν v 1
  have hmin (W : FormSp ℝ ν 1) : minCost v W = ‖minPair G W‖ ^ 2 := rfl
  have hcont : Continuous fun W : FormSp ℝ ν 1 => minCost v W := by
    simp only [hmin, minPair]
    exact ((G.starProjection.continuous.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        (continuous_id.prodMk continuous_const))).norm).pow 2
  have hle (W : FormSp ℝ ν 1) : √(restrictedCost v S W) ≤ ‖W‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, (restrictedCost_le_minCost H v S W).trans ?_⟩
    rw [hmin]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (G.norm_starProjection_apply_le _).trans_eq ?_
    rw [WithLp.norm_toLp_fst]
  have htri (k : ℕ) : √(restrictedCost v S U) ≤ √(A * minCost v (V k)) + ‖U - V k‖ := by
    have h2 := restrictedCost_sum_sqrt H v S Finset.univ (fun b : Bool => cond b (V k) (U - V k))
    simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, add_sub_cancel] at h2
    exact h2.trans (add_le_add (Real.sqrt_le_sqrt (h k)) (hle _))
  have hlim : Tendsto (fun k => √(A * minCost v (V k)) + ‖U - V k‖) atTop
      (𝓝 (√(A * minCost v U) + ‖U - U‖)) :=
    (((hcont.tendsto U).comp hV).const_mul A).sqrt.add (tendsto_const_nhds.sub hV).norm
  rw [sub_self, norm_zero, add_zero] at hlim
  have h3 := ge_of_tendsto' hlim htri
  have h4 : 0 ≤ A * minCost v U := mul_nonneg hA (sq_nonneg _)
  exact (Real.sqrt_le_sqrt_iff h4).mp h3

/-- The bound for real forms. -/
private theorem real_case (n : ℕ) (hn : 3 ≤ n) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (t w : ℕ), (t = 0 ∨ 3 ≤ t) → (w = 0 ∨ 3 ≤ w) →
    ∀ (β h : ℝ) (X P D : Finset (Site t w)), 0 < β → 1 ≤ h → P ⊆ X → D ⊆ X →
    Disjoint P D → ∀ (η : Config (Site t w) n) (K : (X → Amb n) → ℝ) (s : X → ℝ),
    IsScoreData β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
      {x | (x : Site t w) ∈ P} (fun _ => 0) s →
    (∀ x, s x ≤ h) →
    let ν := scoreLaw β (bondCount ((↑) : X → Site t w)) (exteriorField X η) K
    let w' := fun x => s x / √β
    ∀ U : FormSp ℝ ν 1,
      (∀ᵐ q ∂ν, ∀ (x : X) (i : Fin n), (x : Site t w) ∉ D →
        (U.val : Config X n → Arr ℝ X n 1) q (fun _ => (x, i)) = 0) →
      (∃ f : Config {x : X // (x : Site t w) ∈ D} n → Arr ℝ X n 1, Measurable f ∧
        (U.val : Config X n → Arr ℝ X n 1) =ᵐ[ν] fun q => f fun x => q x.1) →
      ∀ τ : ℝ, 0 ≤ τ →
        (∑ x : X, if (⌈τ⌉₊ : ℕ∞) ≤ screenDistSet P D x then labelCost w' U x else 0) ≤
          C * Real.exp (-c * τ / h) * minCost w' U := by
  classical
  obtain ⟨c, C, hc, hC, h⟩ := ScreenLocalTail.proof n hn
  refine ⟨c, C, hc, hC, ?_⟩
  intro t w ht hw β h' X P D hβ hh hPX hDX hPD η K s hdata hs ν w' U hlab hdep τ hτ
  have hcont : Continuous fun u => pairPotential β (bondCount ((↑) : X → Site t w))
      (exteriorField X η) u + K u := by
    have := hdata.weight_smooth.continuous
    unfold pairPotential
    fun_prop
  have : IsFiniteMeasure ν := Bg.Codifferential.finite_expLaw hcont
  let S : Set X := {x | (x : Site t w) ∈ D}
  obtain ⟨f, hf, hfe⟩ := hdep
  obtain ⟨V, hV1, hV2, hlim⟩ := ScreenPrintedDensity.local_dense S ν U hlab f hf hfe
  let T := Finset.univ.filter fun x : X => (⌈τ⌉₊ : ℕ∞) ≤ screenDistSet P D x
  have hsum (W : FormSp ℝ ν 1) : (∑ x : X, if (⌈τ⌉₊ : ℕ∞) ≤ screenDistSet P D x
      then labelCost w' W x else 0) = restrictedCost w' T W := (Finset.sum_filter _ _).symm
  have hsm (k : ℕ) : restrictedCost w' T (cls ν (V k).val) ≤
      C * Real.exp (-c * ⌈τ⌉₊ / h') * minCost w' (cls ν (V k).val) := by
    rw [← hsum]
    exact h t w ht hw β h' X P D hβ hh hPX hDX hPD η K s hdata hs (V k) (hV1 k) (hV2 k) ⌈τ⌉₊
  have hb := restricted_limit w' T (by positivity) hlim hsm
  rw [hsum]
  refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hC.le) (sq_nonneg _))
  have hh' : (0 : ℝ) ≤ h' := by linarith
  refine div_le_div_of_nonneg_right ?_ hh'
  rw [neg_mul, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil τ) hc.le

/-- The squares of the coefficients with a given first label are integrable. -/
private theorem coeff_int {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}
    (V : FormSp ℝ ν (p + 1)) (x : ι) :
    Integrable (fun q => ∑ i : Fin n, ∑ I : Idx ι n p,
      ‖(V : Config ι n → Arr ℝ ι n (p + 1)) q (Fin.cons (x, i) I)‖ ^ 2) ν := by
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun I _ => ?_
  have h : MemLp (fun q => (V : Config ι n → Arr ℝ ι n (p + 1)) q (Fin.cons (x, i) I)) 2 ν := by
    refine (Lp.memLp V.val).of_le ?_ (.of_forall fun q => PiLp.norm_apply_le _ _)
    exact (PiLp.continuous_apply 2 _ _).comp_aestronglyMeasurable (Lp.aestronglyMeasurable V.val)
  exact h.integrable_norm_pow (by norm_num)

/-- The energy at a site adds over the real and imaginary parts. -/
private theorem site_split {ι : Type} [Fintype ι] {n p : ℕ} {ν : Measure (Config ι n)}
    (Z : FormSp ℂ ν (p + 1)) (V V' : FormSp ℝ ν (p + 1))
    (h : ∀ᵐ q ∂ν, ∀ I, (Z : Config ι n → Arr ℂ ι n (p + 1)) q I =
      ((V : Config ι n → Arr ℝ ι n (p + 1)) q I : ℂ) +
        Complex.I * ((V' : Config ι n → Arr ℝ ι n (p + 1)) q I : ℂ)) (x : ι) :
    siteEnergy Z x = siteEnergy V x + siteEnergy V' x := by
  unfold siteEnergy
  rw [← integral_add (coeff_int V x) (coeff_int V' x)]
  refine integral_congr_ae (h.mono fun q hq => ?_)
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
  rw [hq, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem ScreenLocalSquare.proof : ScreenLocalSquare.Stmt := by
  classical
  intro n hn
  obtain ⟨c, C, hc, hC, h⟩ := real_case n hn
  refine ⟨c, C, hc, hC, ?_⟩
  intro t w ht hw β h' X P D hβ hh hPX hDX hPD η K s hdata hs ν w' U hlab hdep τ hτ
  have hcont : Continuous fun u => pairPotential β (bondCount ((↑) : X → Site t w))
      (exteriorField X η) u + K u := by
    have := hdata.weight_smooth.continuous
    unfold pairPotential
    fun_prop
  have : IsFiniteMeasure ν := Bg.Codifferential.finite_expLaw hcont
  obtain ⟨Cx, hbij, hae, hnorm, hpair⟩ := Bg.FormComplexify.proof X n 1 ν
  obtain ⟨V, rfl⟩ := (hbij 1).2 U
  have hb := h t w ht hw β h' X P D hβ hh hPX hDX hPD η K s hdata hs
  obtain ⟨f, hf, hfe⟩ := hdep
  have key (g : ℂ → ℝ) (hg : Measurable g) (g0 : g 0 = 0) (W : FormSp ℝ ν 1)
      (hW : ∀ᵐ q ∂ν, ∀ I, (W.val : Config X n → Arr ℝ X n 1) q I =
        g (((Cx 1 V).val : Config X n → Arr ℂ X n 1) q I)) :
      (∑ x : X, if (⌈τ⌉₊ : ℕ∞) ≤ screenDistSet P D x then labelCost w' W x else 0) ≤
          C * Real.exp (-c * τ / h') * minCost w' W := by
    refine hb W ?_ ⟨fun σ => WithLp.toLp 2 fun I => g (f σ I), ?_, ?_⟩ τ hτ
    · filter_upwards [hlab, hW] with q h1 h2 x i hx
      rw [h2, h1 x i hx, g0]
    · exact (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun I =>
        hg.comp ((PiLp.continuous_apply 2 _ I).measurable.comp hf))
    · filter_upwards [hfe, hW] with q h1 h2
      apply PiLp.ext
      intro I
      rw [h2, h1]
  have h1 := key Complex.re Complex.measurable_re rfl V.1
    ((hae 1 V).mono fun q hq I => by rw [hq]; simp)
  have h2 := key Complex.im Complex.measurable_im rfl V.2
    ((hae 1 V).mono fun q hq I => by rw [hq]; simp)
  have hp := (hpair w' V (0, 0)).2.2
  have hl (x : X) : labelCost w' (Cx 1 V) x = labelCost w' V.1 x + labelCost w' V.2 x := by
    unfold labelCost
    rw [hp]
    have a1 := site_split _ _ _ (hae 1 ((minPair (extGraph ℝ ν w' 1) V.1).fst,
      (minPair (extGraph ℝ ν w' 1) V.2).fst)) x
    have a2 := site_split _ _ _ (hae 2 ((minPair (extGraph ℝ ν w' 1) V.1).snd,
      (minPair (extGraph ℝ ν w' 1) V.2).snd)) x
    change siteEnergy (Cx 1 _) x + siteEnergy (Cx 2 _) x = _
    rw [a1, a2]
    ring
  have hm : minCost w' (Cx 1 V) = minCost w' V.1 + minCost w' V.2 := by
    unfold minCost
    rw [hp]
    simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hnorm]
    ring
  rw [hm, mul_add]
  refine le_trans (le_of_eq ?_) (add_le_add h1 h2)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hl]
  split_ifs <;> simp

end SigmaModel
