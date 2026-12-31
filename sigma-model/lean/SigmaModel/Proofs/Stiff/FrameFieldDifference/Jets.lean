module

public import SigmaModel.Proofs.Stiff.FrameFieldDifference.Params

/-!
# The sizes of the derivatives of the predictions and of the transported frames
For `FrameFieldDifference` (P2:L2684–2688). Composition on a compact set, applied along the
rescaled parameters, gives the decay of the derivatives in the distances to the labels.
-/

public section

open SigmaModel.Compact SigmaModel.Stiff SigmaModel.LiftFlatScore

namespace SigmaModel.FrameFieldDifference

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private theorem transport_contDiff_pred (p : ι → ℝ) (T v : Amb n) {k : ℕ∞} :
    ContDiff ℝ k (fun w' => softTransport (T, v, softPred (n := n) p w')) :=
  softTransport_contDiff.comp
    (contDiff_const.prodMk (contDiff_const.prodMk (softPred_contDiff p)))

omit [DecidableEq ι] in
/-- The value and jet of the arguments of the transport along the parameters. -/
private theorem triple_jet {P : ℝ} {p : ι → ℝ} {w : ι → Amb n} {T v : Amb n}
    (hT : ‖T‖ ≤ 1) (hv : ‖v‖ ≤ 1) (L : (Fin m → ℝ) →L[ℝ] (ι → Amb n))
    (hP : JetAt m (fun t => softPred p (w + L t)) 0 P) :
    JetAt m (fun t => (T, v, softPred p (w + L t))) 0 (max 1 P) ∧
      (T, v, softPred p (w + L 0)) ∈ Metric.closedBall (0 : Amb n × Amb n × Amb n) 2 := by
  have hin := (JetAt.const m T (0 : Fin m → ℝ)).pair
    ((JetAt.const m v (0 : Fin m → ℝ)).pair hP)
  refine ⟨hin.mono (max_le (le_max_of_le_left hT)
    (max_le (le_max_of_le_left hv) (le_max_right _ _))), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖softPred p (w + L 0)‖ ≤ 2 := by
    rw [softPred_eq]
    exact (norm_softHat_le _).trans one_le_two
  exact norm_prod_le_iff.2 ⟨hT.trans one_le_two,
    norm_prod_le_iff.2 ⟨hv.trans one_le_two, hsq⟩⟩

/-- Sizes of the derivatives of the smoothed prediction and of the transported vector. -/
theorem jet_size (n m : ℕ) (hm : m ≤ 8) {a B M : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (δ : ι → ℕ),
      (∀ Y, |p Y| ≤ B * Real.exp (-a * δ Y)) →
      (∑ Y, Real.exp (-(a / 4) * δ Y) ≤ M) →
      ∀ w : ι → Amb n, (∀ Y, ‖w Y‖ = 1) → ‖∑ Y, p Y • w Y‖ ≤ 2 →
      ∀ T v : Amb n, ‖T‖ ≤ 1 → ‖v‖ ≤ 1 →
      ∀ (I : Fin m → ι) (e : Fin m → Amb n), (∀ j, ‖e j‖ ≤ 1) →
        ‖iteratedFDeriv ℝ m (softPred p) w (fun j => Pi.single (I j) (e j))‖ ≤
            C * Real.exp (-(a / 16) * ∑ j, (δ (I j) : ℝ)) ∧
          ‖iteratedFDeriv ℝ m (fun w' => softTransport (T, v, softPred p w')) w
              (fun j => Pi.single (I j) (e j))‖ ≤
            C * Real.exp (-(a / 16) * ∑ j, (δ (I j) : ℝ)) := by
  obtain ⟨A, hA1, hA⟩ := JetAt.compact (r := m) (f := softHat (n := n))
    (S := Metric.closedBall 0 2) (isCompact_closedBall _ _)
    fun _ _ => softHat_contDiff.contDiffAt
  obtain ⟨G, hG1, hG⟩ := JetAt.compact (r := m) (f := softTransport (n := n))
    (S := Metric.closedBall 0 2) (isCompact_closedBall _ _)
    fun _ _ => softTransport_contDiff.contDiffAt
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  set S := A * 9 ^ 8 * B * M with hS
  set P := (m.factorial : ℝ) * A * (max 1 S) ^ m with hP
  set Q := (m.factorial : ℝ) * G * (max 1 (max 1 P)) ^ m with hQ
  have hP0 : 0 ≤ P := by
    have : 0 ≤ max 1 S := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ max 1 (max 1 P) := le_trans zero_le_one (le_max_left _ _)
    have : 0 ≤ G := zero_le_one.trans hG1
    positivity
  refine ⟨P + Q + 1, by linarith, ?_⟩
  intro ι _ _ p δ hp hsum w hw hpred T v hT hv I e he
  set L := dirs I e fun j => Real.exp (a / 16 * δ (I j)) with hL
  have hball (z : Amb n) (hz : ‖z‖ ≤ 2) : JetAt m softHat z A :=
    hA z (by rwa [Metric.mem_closedBall, dist_zero_right])
  have hsumjet : JetAt m (fun t => softSum p (w + L t)) 0 S :=
    sum_jet hm ha hA0 hB hball p δ hp hsum w hw I e he
  have h0 : softSum p (w + L 0) = ∑ Y, p Y • w Y := by
    rw [map_zero, add_zero, softSum_unit p hw]
  have hPjet : JetAt m (fun t => softPred p (w + L t)) 0 P := by
    have hfun : (fun t => softPred p (w + L t)) = softHat ∘ fun t => softSum p (w + L t) := by
      funext t
      rw [softPred_eq, Function.comp_apply]
    rw [hfun]
    exact hsumjet.comp (hball _ (by rw [h0]; exact hpred))
  have hQjet : JetAt m (fun t => softTransport (T, v, softPred p (w + L t))) 0 Q := by
    have h := triple_jet hT hv L hPjet
    exact h.1.comp (g := softTransport) (hG _ h.2)
  have hres {f : (ι → Amb n) → Amb n} (hf : ContDiff ℝ m f) :=
    iteratedFDeriv_rescaled hf w L (fun j => Pi.single (I j) (e j))
      (fun j => Real.exp (a / 16 * δ (I j))) (dirs_single I e _)
  constructor
  · refine (norm_le_of_rescaled I δ (hres (softPred_contDiff p)) hPjet).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  · refine (norm_le_of_rescaled I δ (hres (transport_contDiff_pred p T v)) hQjet).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end SigmaModel.FrameFieldDifference
