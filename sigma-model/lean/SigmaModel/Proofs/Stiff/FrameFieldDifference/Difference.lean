module

public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Params
public import SigmaModel.Proofs.Exp.WeightFactor.JetPairs

/-!
# The derivatives at two fields which agree near the site
For `FrameFieldDifference` (P2:L2684–2688). The difference of the two rescaled parameter jets of
the unnormalized predictions is small, and the composition lemma on a ball carries this through
the normalization and the transport.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.LiftFlatScore

namespace SigmaModel.FrameFieldDifference

variable {n m : ℕ}

/-- The normalization on a difference of two parameter functions. -/
private theorem softHat_difference (n m : ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f g : (Fin m → ℝ) → Amb n) (t : ℝ),
      ‖f 0‖ ≤ 2 → ‖g 0‖ ≤ 2 → JetAt m f 0 S → JetAt m g 0 S →
      JetAt m (fun z => f z - g z) 0 t →
      JetAt m (fun z => softHat (f z) - softHat (g z)) 0 (L * t) := by
  obtain ⟨L, hL, h⟩ := WeightFactor.compact_composition_difference
    (E := Fin m → ℝ) m (softHat (n := n)) (Metric.closedBall 0 2)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun _ _ => softHat_contDiff.contDiffAt) S hS
  refine ⟨L, hL, fun f g t hf hg => h f g 0 t ?_ ?_⟩
  · rwa [Metric.mem_closedBall, dist_zero_right]
  · rwa [Metric.mem_closedBall, dist_zero_right]

/-- The transport on a difference of two parameter functions. -/
private theorem softTransport_difference (n m : ℕ) (S : ℝ) (hS : 0 ≤ S) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f g : (Fin m → ℝ) → Amb n × Amb n × Amb n) (t : ℝ),
      ‖f 0‖ ≤ 2 → ‖g 0‖ ≤ 2 → JetAt m f 0 S → JetAt m g 0 S →
      JetAt m (fun z => f z - g z) 0 t →
      JetAt m (fun z => softTransport (f z) - softTransport (g z)) 0 (L * t) := by
  obtain ⟨L, hL, h⟩ := WeightFactor.compact_composition_difference
    (E := Fin m → ℝ) m (softTransport (n := n)) (Metric.closedBall 0 2)
    (isCompact_closedBall _ _) (convex_closedBall _ _)
    (fun _ _ => softTransport_contDiff.contDiffAt) S hS
  refine ⟨L, hL, fun f g t hf hg => h f g 0 t ?_ ?_⟩
  · rwa [Metric.mem_closedBall, dist_zero_right]
  · rwa [Metric.mem_closedBall, dist_zero_right]

private theorem norm_triple_le {T v y : Amb n} (hT : ‖T‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(T, v, y)‖ ≤ 2 :=
  norm_prod_le_iff.2 ⟨hT.trans one_le_two,
    norm_prod_le_iff.2 ⟨hv.trans one_le_two, hy.trans one_le_two⟩⟩

/-- A difference of two mixed derivatives, from the jet of the difference along the rescaled
parameters. -/
private theorem norm_sub_le_of_jet {ι : Type*} [Fintype ι] [DecidableEq ι] {a D r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hD : 0 ≤ D) (I : Fin m → ι) (δ : ι → ℕ) (e : Fin m → Amb n)
    {w₀ w₁ : ι → Amb n} {f₀ f₁ : (ι → Amb n) → Amb n} (h₀ : ContDiff ℝ m f₀)
    (h₁ : ContDiff ℝ m f₁)
    (hj : JetAt m (fun t => f₁ (w₁ + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t) -
      f₀ (w₀ + dirs I e (fun j => Real.exp (a / 16 * δ (I j))) t)) 0
      (D * Real.exp (-(a / 4) * r))) :
    ‖iteratedFDeriv ℝ m f₁ w₁ (fun j => Pi.single (I j) (e j)) -
        iteratedFDeriv ℝ m f₀ w₀ (fun j => Pi.single (I j) (e j))‖ ≤
      D * Real.exp (-(a / 16) * (r + ∑ j, (δ (I j) : ℝ))) := by
  set c := fun j => Real.exp (a / 16 * δ (I j)) with hc
  set L := dirs I e c with hL
  have hsm {f : (ι → Amb n) → Amb n} (hf : ContDiff ℝ m f) (w : ι → Amb n) :
      ContDiffAt ℝ m (fun t => f (w + L t)) 0 :=
    (hf.comp (contDiff_const.add L.contDiff)).contDiffAt
  have hres {f : (ι → Amb n) → Amb n} (hf : ContDiff ℝ m f) (w : ι → Amb n) :=
    iteratedFDeriv_rescaled hf w L (fun j => Pi.single (I j) (e j)) c (dirs_single I e c)
  have h : iteratedFDeriv ℝ m (fun t => f₁ (w₁ + L t) - f₀ (w₀ + L t)) 0
        (fun j => Pi.single j 1) =
      (∏ j, c j) • (iteratedFDeriv ℝ m f₁ w₁ (fun j => Pi.single (I j) (e j)) -
        iteratedFDeriv ℝ m f₀ w₀ (fun j => Pi.single (I j) (e j))) := by
    rw [show (fun t => f₁ (w₁ + L t) - f₀ (w₀ + L t)) =
        (fun t => f₁ (w₁ + L t)) - fun t => f₀ (w₀ + L t) from rfl,
      iteratedFDeriv_sub_apply (hsm h₁ w₁) (hsm h₀ w₀),
      sub_apply, hres h₁ w₁, hres h₀ w₀, smul_sub]
  refine (norm_le_of_rescaled I δ h hj).trans ?_
  have hE : Real.exp (-(a / 4) * r) ≤ Real.exp (-(a / 16) * r) := by
    rw [Real.exp_le_exp]
    have := mul_nonneg ha hr
    linarith
  rw [mul_add, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hD) (Real.exp_nonneg _)

/-- Differences of the derivatives at two fields which agree within distance `r`. -/
theorem jet_difference (n m : ℕ) (hm : m ≤ 8) {a B M K : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (δ : ι → ℕ),
      (∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y)) →
      (∑ Y, Real.exp (-(a / 4) * δ Y) ≤ M) →
      ∀ w₀ w₁ : ι → Amb n, (∀ Y, ‖w₀ Y‖ = 1) → (∀ Y, ‖w₁ Y‖ = 1) →
      ‖∑ Y, p Y • w₀ Y‖ ≤ 2 → ‖∑ Y, p Y • w₁ Y‖ ≤ 2 →
      ∀ r : ℝ, 0 ≤ r → (∀ Y, w₀ Y ≠ w₁ Y → r ≤ δ Y) →
      ∀ T₀ T₁ v₀ v₁ : Amb n, ‖T₀‖ ≤ 1 → ‖T₁‖ ≤ 1 → ‖v₀‖ ≤ 1 → ‖v₁‖ ≤ 1 →
      ‖T₁ - T₀‖ ≤ K * Real.exp (-(a / 4) * r) → ‖v₁ - v₀‖ ≤ K * Real.exp (-(a / 4) * r) →
      ∀ (I : Fin m → ι) (e : Fin m → Amb n), (∀ j, ‖e j‖ ≤ 1) →
        ‖iteratedFDeriv ℝ m (softPred p) w₁ (fun j => Pi.single (I j) (e j)) -
            iteratedFDeriv ℝ m (softPred p) w₀ (fun j => Pi.single (I j) (e j))‖ ≤
            C * Real.exp (-(a / 16) * (r + ∑ j, (δ (I j) : ℝ))) ∧
          ‖iteratedFDeriv ℝ m (fun w' => softTransport (T₁, v₁, softPred p w')) w₁
              (fun j => Pi.single (I j) (e j)) -
            iteratedFDeriv ℝ m (fun w' => softTransport (T₀, v₀, softPred p w')) w₀
              (fun j => Pi.single (I j) (e j))‖ ≤
            C * Real.exp (-(a / 16) * (r + ∑ j, (δ (I j) : ℝ))) := by
  obtain ⟨A, hA1, hA⟩ := JetAt.compact (r := m) (f := softHat (n := n))
    (S := Metric.closedBall 0 2) (isCompact_closedBall _ _)
    fun _ _ => softHat_contDiff.contDiffAt
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  set S := A * 9 ^ 8 * B * M with hS
  have hS0 : 0 ≤ S := by positivity
  set P := (m.factorial : ℝ) * A * (max 1 S) ^ m with hP
  have hP0 : 0 ≤ P := by
    have : 0 ≤ max 1 S := le_trans zero_le_one (le_max_left _ _)
    positivity
  obtain ⟨L₁, hL₁, hc₁⟩ := softHat_difference n m S hS0
  obtain ⟨L₂, hL₂, hc₂⟩ := softTransport_difference n m (max 1 P)
    (le_trans zero_le_one (le_max_left _ _))
  set D₁ := L₁ * (2 * S) with hD₁
  have hD₁0 : 0 ≤ D₁ := by positivity
  set D₂ := L₂ * max K D₁ with hD₂
  have hD₂0 : 0 ≤ D₂ := mul_nonneg hL₂.le (le_max_of_le_left hK)
  refine ⟨D₁ + D₂ + 1, by linarith, ?_⟩
  intro ι _ _ p δ hp hsum w₀ w₁ hw₀ hw₁ hs₀ hs₁ r hr0 hr T₀ T₁ v₀ v₁ hT₀ hT₁ hv₀ hv₁
    hT hv I e he
  set L := dirs I e fun j => Real.exp (a / 16 * δ (I j)) with hL
  set E := Real.exp (-(a / 4) * r) with hE
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  have hball (z : Amb n) (hz : ‖z‖ ≤ 2) : JetAt m softHat z A :=
    hA z (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hsumjet (w : ι → Amb n) (hw : ∀ Y, ‖w Y‖ = 1) :
      JetAt m (fun t => softSum p (w + L t)) 0 S :=
    sum_jet hm ha hA0 hB hball p δ hp hsum w hw I e he
  have hdiff : JetAt m (fun t => softSum p (w₁ + L t) - softSum p (w₀ + L t)) 0 (2 * S * E) :=
    sum_difference_jet hm ha hA0 hB hball p δ hp hsum w₀ w₁ hw₀ hw₁ hr I e he
  have h0 (w : ι → Amb n) (hw : ∀ Y, ‖w Y‖ = 1) (hs : ‖∑ Y, p Y • w Y‖ ≤ 2) :
      ‖softSum p (w + L 0)‖ ≤ 2 := by
    rwa [map_zero, add_zero, softSum_unit p hw]
  have hfun (w : ι → Amb n) :
      (fun t => softPred p (w + L t)) = softHat ∘ fun t => softSum p (w + L t) := by
    funext t
    rw [softPred_eq, Function.comp_apply]
  have hPjet (w : ι → Amb n) (hw : ∀ Y, ‖w Y‖ = 1) (hs : ‖∑ Y, p Y • w Y‖ ≤ 2) :
      JetAt m (fun t => softPred p (w + L t)) 0 P := by
    rw [hfun w]
    exact (hsumjet w hw).comp (hball _ (h0 w hw hs))
  have hPdiff : JetAt m (fun t => softPred p (w₁ + L t) - softPred p (w₀ + L t)) 0
      (D₁ * E) := by
    have h := hc₁ (fun t => softSum p (w₁ + L t)) (fun t => softSum p (w₀ + L t)) (2 * S * E)
      (h0 w₁ hw₁ hs₁) (h0 w₀ hw₀ hs₀) (hsumjet w₁ hw₁) (hsumjet w₀ hw₀) hdiff
    simp only [softPred_eq]
    refine h.mono (le_of_eq ?_)
    rw [hD₁]
    ring
  have hsq (w : ι → Amb n) : ‖softPred p w‖ ≤ 1 := by
    rw [softPred_eq]
    exact norm_softHat_le _
  have htriple (T v : Amb n) (hT : ‖T‖ ≤ 1) (hv : ‖v‖ ≤ 1) (w : ι → Amb n)
      (hw : ∀ Y, ‖w Y‖ = 1) (hs : ‖∑ Y, p Y • w Y‖ ≤ 2) :
      JetAt m (fun t => (T, v, softPred p (w + L t))) 0 (max 1 P) :=
    ((JetAt.const m T (0 : Fin m → ℝ)).pair
      ((JetAt.const m v (0 : Fin m → ℝ)).pair (hPjet w hw hs))).mono
      (max_le (le_max_of_le_left hT) (max_le (le_max_of_le_left hv) (le_max_right _ _)))
  have htdiff : JetAt m (fun t => (T₁, v₁, softPred p (w₁ + L t)) -
      (T₀, v₀, softPred p (w₀ + L t))) 0 (max K D₁ * E) := by
    have h := (JetAt.const m (T₁ - T₀) (0 : Fin m → ℝ)).pair
      ((JetAt.const m (v₁ - v₀) (0 : Fin m → ℝ)).pair hPdiff)
    refine h.mono (max_le ?_ (max_le ?_ ?_))
    · exact hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
    · exact hv.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) hE0
  have hQdiff : JetAt m (fun t => softTransport (T₁, v₁, softPred p (w₁ + L t)) -
      softTransport (T₀, v₀, softPred p (w₀ + L t))) 0 (D₂ * E) := by
    have h := hc₂ (fun t => (T₁, v₁, softPred p (w₁ + L t)))
      (fun t => (T₀, v₀, softPred p (w₀ + L t))) (max K D₁ * E)
      (norm_triple_le hT₁ hv₁ (hsq (w₁ + L 0))) (norm_triple_le hT₀ hv₀ (hsq (w₀ + L 0)))
      (htriple T₁ v₁ hT₁ hv₁ w₁ hw₁ hs₁) (htriple T₀ v₀ hT₀ hv₀ w₀ hw₀ hs₀) htdiff
    refine h.mono (le_of_eq ?_)
    rw [hD₂]
    ring
  have htr (T v : Amb n) :
      ContDiff ℝ m (fun w' => softTransport (T, v, softPred (n := n) p w')) :=
    softTransport_contDiff.comp
      (contDiff_const.prodMk (contDiff_const.prodMk (softPred_contDiff p)))
  constructor
  · refine (norm_sub_le_of_jet ha hr0 hD₁0 I δ e (softPred_contDiff p) (softPred_contDiff p)
      hPdiff).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))
  · refine (norm_sub_le_of_jet ha hr0 hD₂0 I δ e (htr T₀ v₀) (htr T₁ v₁)
      hQdiff).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))

end SigmaModel.FrameFieldDifference
