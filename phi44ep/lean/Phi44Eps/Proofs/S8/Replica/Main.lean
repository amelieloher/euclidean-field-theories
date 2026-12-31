module

public import Phi44Eps.Statements.S8.Replica
import Phi44Eps.Proofs.S5.FreeState.Main
import Phi44Eps.Proofs.S7.Flow.Uniform
import Phi44Eps.Proofs.S7.Series.Kernel
import Phi44Eps.Proofs.S8.Replica.Derivative
import Phi44Eps.Proofs.S8.Replica.Parts
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Two copies of the field

Paper `paper/phi44eps.tex`, lines 2393–2434: the statements of `Phi44Eps/Statements/S8/Replica.lean`.

* `replicaDerivatives`: the formulas for the derivatives of `χ_R`.
* `replicaIntegrationByParts`: e.crit.parts1, e.crit.parts2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Phi44Eps.Proofs

namespace ReplicaWords

/-! ### The functionals of the statements as sums of words -/

/-- The even monomial `φ₊(a)^{2m} φ₋(a)^{2n}`. -/
private def monomial (a : Site) (m n : ℕ) : List (Bool × Site) := List.replicate (2 * m) (true, a) ++ List.replicate (2 * n) (false, a)

private theorem word_monomial (a : Site) (m n : ℕ) (ψ : Field × Field) : plusField ψ a ^ (2 * m) * minusField ψ a ^ (2 * n) = word (monomial a m n) ψ := by
  rw [monomial, word_append, word_replicate, word_replicate, letter_true, letter_false]

private theorem wordSign_monomial (i j a : Site) (m n : ℕ) : wordSign ((true, i) :: (false, j) :: monomial a m n) = -1 := by
  simp [monomial, wordSign, sgn, pow_mul]

private theorem replicaSum_one (μ : Measure Field) (i j : Site) : replicaSum μ i j (fun _ => 1) = cluster μ [(true, i), (false, j)] :=
  replicaSum_eq μ i j [] fun ψ => (word_nil ψ).symm

private theorem replicaSum_plus_two (μ : Measure Field) (i j a : Site) :
    replicaSum μ i j (fun ψ => plusField ψ a ^ 2) = cluster μ [(true, i), (false, j), (true, a), (true, a)] :=
  replicaSum_eq μ i j [(true, a), (true, a)] fun ψ => by rw [← letter_true, ← word_replicate]; rfl

private theorem replicaSum_minus_two (μ : Measure Field) (i j a : Site) :
    replicaSum μ i j (fun ψ => minusField ψ a ^ 2) = cluster μ [(true, i), (false, j), (false, a), (false, a)] :=
  replicaSum_eq μ i j [(false, a), (false, a)] fun ψ => by rw [← letter_false, ← word_replicate]; rfl

private theorem replicaSum_plus_four (μ : Measure Field) (i j a : Site) :
    replicaSum μ i j (fun ψ => plusField ψ a ^ 4) = cluster μ [(true, i), (false, j), (true, a), (true, a), (true, a), (true, a)] :=
  replicaSum_eq μ i j [(true, a), (true, a), (true, a), (true, a)] fun ψ => by rw [← letter_true, ← word_replicate]; rfl

section Free

variable {g : ℝ≥0∞} {b : ℝ} {J : Site → ℝ}

private theorem replicaSum_mixed (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (hχ : Summable (twoPoint (freeState g b J 0))) (i j : Site) :
    replicaSum (freeState g b J 0) i j (fun ψ => minusField ψ j ^ 2 + 3 * plusField ψ j ^ 2) =
      cluster (freeState g b J 0) [(true, i), (false, j), (false, j), (false, j)] + 3 * cluster (freeState g b J 0) [(true, i), (false, j), (true, j), (true, j)] := by
  obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hχ 4
  have h1 := (hK [(true, i), (false, j), (false, j), (false, j)] (by simp) (by simp [wordSign, sgn])).1
  have h2 := (hK [(true, i), (false, j), (true, j), (true, j)] (by simp) (by simp [wordSign, sgn])).1
  rw [cluster, cluster, ← tsum_mul_left, ← h1.tsum_add (h2.mul_left 3)]
  have hμ := hasExpMoments_free hgb hJ
  refine tsum_congr fun p => ?_
  rw [mean, mean, ← integral_const_mul, ← integral_add (integrable_word hμ _) ((integrable_word hμ _).const_mul 3)]
  refine integral_congr_ae (.of_forall fun ψ => ?_)
  simp only [word_cons, word_nil, letter_true, letter_false]
  ring

private theorem cluster_pair_translate (hgb : IsFerroParam g b) (hJ : IsInteractionKernel J) (i j : Site) :
    cluster (freeState g b J 0) [(true, i), (false, j)] = cluster (freeState g b J 0) [(true, i - j), (false, 0)] := by
  rw [← cluster_translate hgb hJ j [(true, i - j), (false, 0)]]
  simp [moveWord]

/-- For `g < ∞` the laws do not read `b` (copied from `Proofs/S5/Threshold/Isolated.lean`, `Cutoff.lean`). -/
private theorem freeState_param (hg : g ≠ ⊤) (b b' : ℝ) (J : Site → ℝ) : freeState g b J 0 = freeState g b' J 0 := by
  have hs : singleSpin g b = singleSpin g b' := by simp only [singleSpin, hg, ite_false]
  have h : boxLawFinite g b J 0 = boxLawFinite g b' J 0 := funext fun n => Subtype.ext (by
    simp only [boxLawFinite, boxLaw, finiteLaw, ferroLaw, ferroPartition, ferroMeasure, hs])
  rw [freeState, freeState, h]

end Free

/-! ### The kernels -/

private theorem kernel_inserted (ε lam R s : ℝ) (Q : Site → ℝ) :
    interactionKernel ε lam (insertedCutoff ε R s Q) = fun z => interactionKernel ε lam (cutKernel ε R) z + s * Q z := by
  funext z
  simp only [interactionKernel, insertedCutoff]
  ring

private theorem kernel_mass (ε l t : ℝ) (D : Site → ℝ) : (fun z => interactionKernel ε l D z + t * if z = 0 then 1 else 0) = interactionKernel ε (l - t) D := by
  funext z
  simp only [interactionKernel]
  split_ifs <;> ring

/-- The diagonal term `-λ̄` is separated from the sum over `m`. -/
private theorem sum_kernel (ε lam R : ℝ) (j : Site) (F : Site → ℝ) (h : Summable fun m => interactionKernel ε lam (cutKernel ε R) (j - m) * F m) :
    Summable (fun m => bondKernel ε R (j - m) * F m) ∧
      ∑' m, interactionKernel ε lam (cutKernel ε R) (j - m) * F m = ∑' m, bondKernel ε R (j - m) * F m - (lam + kineticKernel ε 0 + cutKernel ε R 0) * F j := by
  have h1 := h.hasSum.add (hasSum_ite_eq j ((lam + kineticKernel ε 0 + cutKernel ε R 0) * F j))
  have h2 := h1.congr_fun (g := fun m => bondKernel ε R (j - m) * F m) fun m => by
    by_cases hm : m = j
    · simp only [hm, sub_self, bondKernel, interactionKernel, ite_true]
      ring
    · rw [bondKernel_eq_interactionKernel ε lam R (sub_ne_zero.2 (Ne.symm hm)), ite_eq_right hm, add_zero]
  exact ⟨h2.summable, by rw [h2.tsum_eq]; ring⟩

private theorem bondKernel_neg {ε R : ℝ} (hJ : IsInteractionKernel (interactionKernel ε 0 (cutKernel ε R))) (m : Site) : bondKernel ε R (0 - m) = bondKernel ε R m := by
  rw [zero_sub]
  by_cases hm : m = 0
  · rw [hm, neg_zero]
  · rw [bondKernel_eq_interactionKernel ε 0 R hm, bondKernel_eq_interactionKernel ε 0 R (neg_ne_zero.2 hm), hJ.1]

/-! ### The derivatives -/

section Derivatives

variable {ε : ℝ} {g : ℝ≥0∞} {lam R : ℝ}

private theorem hasDerivAt_mass (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤) (ht : g < ⊤) :
    HasDerivAt (fun l => cutChi ε g l R) (-cluster (cutLaw ε g lam R 0) [(true, 0), (false, 0)]) lam := by
  have hq (z : Site) : (0 : ℝ) ≤ if z = 0 then 1 else 0 := by split_ifs <;> norm_num
  have hqe (z : Site) : (if -z = 0 then (1 : ℝ) else 0) = if z = 0 then 1 else 0 := by simp only [neg_eq_zero]
  have hqs : Summable fun z : Site => if z = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq 0 1).summable
  obtain ⟨s₁, hs₁, hfin⟩ := exists_top hε hgb hR hχ hq hqe hqs
  have h := hasDerivWithinAt_chi hgb (FlowSeries.isInteractionKernel_cutKernel hε (lam + s₁) hR) hq hqe hqs (s₁ := 2 * s₁) (s := s₁)
    (by simpa only [kernel_mass, show lam + s₁ - 2 * s₁ = lam - s₁ by ring] using hfin) ⟨hs₁.le, by linarith⟩
  have h1 := h.hasDerivAt (Icc_mem_nhds hs₁ (by linarith))
  simp only [kernel_mass, add_sub_cancel_right, ite_mul, one_mul, zero_mul, tsum_ite_eq] at h1
  have h2 : HasDerivAt (fun l : ℝ => lam + s₁ - l) (-1) lam := (hasDerivAt_id lam).const_sub (lam + s₁)
  have h3 := HasDerivAt.comp lam (h₂ := fun s => ∑' z, twoPoint (freeState g (-lam) (interactionKernel ε (lam + s₁ - s) (cutKernel ε R)) 0) z)
    (by rw [add_sub_cancel_left]; exact h1) h2
  rw [mul_neg_one] at h3
  refine h3.congr_of_eventuallyEq (.of_forall fun l => ?_)
  have hl : IsFerroParam g (-l) := ⟨hgb.1, fun h => absurd h ht.ne⟩
  change (susceptibility ε g l (cutKernel ε R)).toReal = ∑' z, twoPoint (freeState g (-lam) (interactionKernel ε (lam + s₁ - (lam + s₁ - l)) (cutKernel ε R)) 0) z
  rw [toReal_susceptibility hl (FlowSeries.isInteractionKernel_cutKernel hε l hR), sub_sub_cancel, latticeLaw, freeState_param ht.ne (-l) (-lam)]

private theorem hasDerivWithinAt_inserted (hε : ε ∈ Set.Icc (0 : ℝ) (1 / 5)) (hgb : IsFerroParam g (-lam)) (hR : 0 < R) (hχ : cutSusceptibility ε g lam R < ⊤)
    {Q : Site → ℝ} (hQ : ∀ x, 0 ≤ Q x) (hQe : ∀ x, Q (-x) = Q x) (hQs : Summable Q) :
    HasDerivWithinAt (perturbedChi ε g lam R Q) (∑' i, Q i * cluster (cutLaw ε g lam R 0) [(true, i), (false, 0)]) (Set.Ici 0) 0 := by
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  obtain ⟨s₁, hs₁, hfin⟩ := exists_top hε hgb hR hχ hQ hQe hQs
  have h := (hasDerivWithinAt_chi hgb hJ hQ hQe hQs hfin (s := 0) ⟨le_rfl, hs₁.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs₁)
  simp only [zero_mul, add_zero] at h
  refine h.congr_of_mem (fun s hs => ?_) Set.self_mem_Ici
  have hJs := FlowEquations.isInteractionKernel_add hJ hQ hQe hQs hs
  rw [← kernel_inserted] at hJs
  rw [perturbedChi, toReal_susceptibility hgb hJs, latticeLaw, kernel_inserted]

end Derivatives

end ReplicaWords

open ReplicaWords

/-- **The derivatives of `χ_R` in terms of two copies** (display of line 2403, with lines 2397–2405). -/
theorem replicaDerivatives : Phi44Eps.ReplicaDerivatives.Stmt := by
  intro ε hε g lam R hgb hR hχ
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hs := summable_cut hε hgb hR hχ
  refine ⟨(freeStateLimit g (-lam) _ hgb hJ).1, ?_⟩
  intro μ T
  have hT (i : Site) : T i = cluster μ [(true, i), (false, 0)] := replicaSum_one μ i 0
  refine ⟨fun i j a m n => ⟨?_, ?_⟩, ?_, fun i j => ?_, fun i => ?_, fun ht => ?_, fun Q hQ hQe hQs => ?_⟩
  · obtain ⟨K, hK⟩ := exists_cluster_le hgb hJ hs ((true, i) :: (false, j) :: monomial a m n).length
    refine (hK _ le_rfl (wordSign_monomial i j a m n)).1.congr fun p => integral_congr_ae (.of_forall fun ψ => ?_)
    simp only [word_cons, letter_true, letter_false, word_monomial, mul_assoc]
  · rw [replicaSum_eq μ i j (monomial a m n) (word_monomial a m n)]
    exact cluster_nonneg hgb hJ _
  · rw [hT, replicaSum_plus_two, replicaSum_plus_four]
    have h := cluster_sq_le hgb hJ hs 0 [(true, 0), (false, 0)] (by simp [wordSign, sgn])
    have e2 : cluster μ [(true, 0), (true, 0), (true, 0), (false, 0)] = cluster μ [(true, 0), (false, 0), (true, 0), (true, 0)] :=
      cluster_perm μ (List.perm_append_comm (l₁ := [(true, 0), (true, 0)]) (l₂ := [(true, 0), (false, 0)]))
    have e4 : cluster μ [(true, 0), (true, 0), (true, 0), (true, 0), (true, 0), (false, 0)] =
        cluster μ [(true, 0), (false, 0), (true, 0), (true, 0), (true, 0), (true, 0)] :=
      cluster_perm μ (List.perm_append_comm (l₁ := [(true, 0), (true, 0), (true, 0), (true, 0)]) (l₂ := [(true, 0), (false, 0)]))
    rw [← e2, ← e4]
    exact h
  · rw [hT, replicaSum_one]
    exact cluster_pair_translate hgb hJ i j
  · rw [hT, cutChi, toReal_susceptibility hgb hJ]
    exact cluster_pair_le hgb hJ hs i 0
  · rw [hT]
    exact hasDerivAt_mass hε hgb hR hχ ht
  · simp only [hT]
    exact ⟨(hasSum_insertion hgb hJ hs hQ hQs).1, hasDerivWithinAt_inserted hε hgb hR hχ hQ hQe hQs⟩

/-- **Integration by parts for two copies** (e.crit.parts1, e.crit.parts2, line 2414). -/
theorem replicaIntegrationByParts : Phi44Eps.ReplicaIntegrationByParts.Stmt := by
  intro ε hε g lam R hg ht hR hχ
  have hgb : IsFerroParam g (-lam) := ⟨hg, fun h => absurd h ht.ne⟩
  have hJ := FlowSeries.isInteractionKernel_cutKernel hε lam hR
  have hs := summable_cut hε hgb hR hχ
  intro μ T lamBar
  have hT (i j : Site) : cluster μ [(true, i), (false, j)] = T (i - j) := (cluster_pair_translate hgb hJ i j).trans (replicaSum_one μ (i - j) 0).symm
  refine ⟨fun i j => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := parts_linear hgb ht hJ hs i j
    obtain ⟨h3, h4⟩ := sum_kernel ε lam R j _ h1
    have h5 : cutChi ε g lam R = ∑' z, twoPoint μ z := toReal_susceptibility hgb hJ
    have h6 := replicaSum_mixed hgb hJ hs i j
    change Summable (fun m => bondKernel ε R (j - m) * cluster μ [(true, i), (false, m)]) at h3
    change _ = ∑' m, bondKernel ε R (j - m) * cluster μ [(true, i), (false, m)] - lamBar * cluster μ [(true, i), (false, j)] at h4
    simp only [hT] at h3 h4
    refine ⟨h3, ?_⟩
    change replicaSum μ i j _ = _ at h6
    have h7 := h2.trans (congrArg (∑' z, twoPoint μ z + ·) h4)
    rw [h6, h5]
    exact (congrArg (lamBar * T (i - j) + ·) h7).trans (by ring)
  · obtain ⟨h1, h2⟩ := parts_cubic hgb ht hJ hs
    obtain ⟨h3, h4⟩ := sum_kernel ε lam R 0 _ h1
    simp only [bondKernel_neg (FlowSeries.isInteractionKernel_cutKernel hε 0 hR)] at h3 h4
    have h5 : T 0 = cluster μ [(true, 0), (false, 0)] := replicaSum_one μ 0 0
    have h6 := cluster_nonneg hgb hJ [(true, 0), (false, 0), (true, 0), (true, 0)]
    simp only [replicaSum_plus_two, replicaSum_plus_four, replicaSum_minus_two, h5]
    refine ⟨h3, ?_, cluster_exchange hgb hJ⟩
    have h7 := mul_le_mul_of_nonneg_right (neg_abs_le lamBar) h6
    change _ = _ - lamBar * _ at h4
    rw [h4] at h2
    refine h2.trans ?_
    change 3 * cluster μ _ + (∑' m, bondKernel ε R m * cluster μ _ - lamBar * cluster μ _) ≤ _
    change -|lamBar| * cluster μ _ ≤ lamBar * cluster μ _ at h7
    linarith

end Phi44Eps.Proofs
