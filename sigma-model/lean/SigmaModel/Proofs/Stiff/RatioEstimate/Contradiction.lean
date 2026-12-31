module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Stiff.RatioEstimate.Degenerate
public import SigmaModel.Proofs.Stiff.RatioEstimate.Pieces
import SigmaModel.Proofs.Stiff.RatioEstimate.Steps
import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
import SigmaModel.Proofs.Stiff.RatioEstimate.Lift

/-!
# The contradiction of the degenerate case of `ReferenceRatioEstimate`

For small `t` the Schur form of an incoming kernel near the trajectory cannot be of order `t`.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction

theorem degenerate_case {d L s : ℕ} [NeZero L] [NeZero s] {φ : ℝ → ℝ} {Ag : ℕ → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular Ag) (hs : 3 ≤ s) {F : FormClass}
    {h h₁ H B t r cS AS cR cP CR CP Creg B₀ : ℝ} (hh : 0 < h) (hhH : h ≤ H) (hB : 0 ≤ B)
    (ht : 0 < t) (ht1 : t ≤ 1) (hr : 1 / 2 ≤ r) (hcS : 0 < cS) (hAS : 0 < AS) (hcR : 0 ≤ cR)
    (hcP : 0 ≤ cP) (hCR : 0 ≤ CR) (hCP : 0 ≤ CP) (hCreg : 0 ≤ Creg)
    {κ κs κs' κ₀ κ₀' : Lattice → ℝ}
    (hwκ : Summable fun x => |κ x| * Real.exp (h * latticeSize x))
    (hwκs : Summable fun x => |κs x| * Real.exp (h * latticeSize x))
    (hwκ₀ : Summable fun x => |κ₀ x| * Real.exp (h * latticeSize x))
    (hwκ₀' : Summable fun x => |κ₀' x| * Real.exp (H * latticeSize x))
    (heκ : ∀ x, κ (-x) = κ x) (hform : IsForm F κ₀) (hform' : IsForm F κ₀')
    (ks : SeriesKernel F H B t κ₀ κs) (ks' : SeriesKernel F H B (t / r) κ₀' κs')
    (hnear : driftStripNorm (κ - κ₀) h ≤ ENNReal.ofReal (Creg * t))
    {Cs : Lattice → Lattice → ℝ} (hCs : (ordinaryGrid φ L).IsCovariance κs Cs)
    {N Ns : Lattice → ℝ} (hNs : Ns = (ordinaryGrid φ L).nextForm Cs)
    (hwN : Summable fun x => |N x| * Real.exp (cS * latticeSize x))
    (hwNs : Summable fun x => |Ns x| * Real.exp (cS * latticeSize x))
    (heN : ∀ x, N (-x) = N x) (heNs : ∀ x, Ns (-x) = Ns x)
    (hstripN : driftStripNorm (N - Ns) cS ≤ ENNReal.ofReal AS * driftStripNorm (κ - κs) h)
    (hN0 : |planeFold s (convKer N) 0 0| ≤ Creg * t)
    (V : DriftTensors d (Site (L * s) (L * s))) (hVK : V.K = planeFold (L * s) (convKer κs))
    (hVin : TensorInput (h₁ / 2) B₀ V)
    (Q : Matrix (Site s s) (Site (L * s) (L * s)) ℝ)
    (hQ : Q = driftAverageMatrix (ordinaryGrid φ L) (Periods.square (L * s) (L * s))
      (Periods.square s s))
    (hline : ∀ A₁ A₂ : DriftTensors d (Site (L * s) (L * s)),
      A₁.K = planeFold (L * s) (convKer κs) → A₂.K = planeFold (L * s) (convKer κs) →
      (∀ U ∈ ({A₁, A₂} : Set (DriftTensors d (Site (L * s) (L * s)))),
        TensorInput (h₁ / 2) B₀ U) →
      DriftCorrectionLineBound (Periods.square s s).dist cR CR
        (∑ j ∈ ({2, 4, 6} : Finset ℕ), driftTensorNorm (Periods.square (L * s) (L * s)).dist
          (min (h / 2) (h₁ / 2) / 2) (A₁.entry j - A₂.entry j))
        (fun u p => if p = 0 then (driftFiniteCorrections Q (A₁.mix A₂ u) 2).1
          else (driftFiniteCorrections Q (A₁.mix A₂ u) 2).2))
    (e : Amb d) (he : inner ℝ e e = (1 : ℝ)) (hn : ‖e‖ ≤ 1)
    (hper : |driftFiniteMap Q V t 2 ![0, 0] ![e, e] - r * planeFold s (convKer κs') 0 0| ≤
      CP * (2 * t ^ 3) * Real.exp (-(cP * (Periods.square s s).dist 0 0)))
    (hsmall : (4 * B * latticeExpSum (h / 2 / 2) +
      (Creg + AS * (Creg + 2 * B) * latticeExpSum (cS / 2 / 2) + 2 * CR + 2 * CP)) * t <
        F.lower) : False := by
  have hSh : 0 < latticeExpSum (h / 2 / 2) := latticeExpSum_pos (by positivity)
  have hSN : 0 < latticeExpSum (cS / 2 / 2) := latticeExpSum_pos (by positivity)
  have hFl := F.lower_pos
  have hr0 : 0 < r := by linarith
  have hu : t / r ≤ 2 * t := by
    rw [div_le_iff₀ hr0]
    nlinarith [mul_le_mul_of_nonneg_left hr ht.le]
  have hu0 : 0 ≤ t / r := by positivity
  have p₁ : 0 ≤ 4 * B * latticeExpSum (h / 2 / 2) * t := by positivity
  have p₂ : 0 ≤ (Creg + AS * (Creg + 2 * B) * latticeExpSum (cS / 2 / 2) + 2 * CR +
      2 * CP) * t := by positivity
  rw [add_mul] at hsmall
  have hκlow : 2 * F.lower ≤ planeFold s (convKer κs') 0 0 := by
    refine free_lower (by omega) hh hhH hB hform' hwκ₀' ks' ?_
    rw [abs_of_nonneg hu0]
    have : 2 * B * (t / r) ≤ 4 * B * t := by
      nlinarith [mul_le_mul_of_nonneg_left hu hB]
    have h1 := mul_le_mul_of_nonneg_right this hSh.le
    have e1 : 4 * B * t * latticeExpSum (h / 2 / 2) = 4 * B * latticeExpSum (h / 2 / 2) * t := by
      ring
    linarith
  have hstrip := strip_to_trajectory hh hhH hB (mul_nonneg hCreg ht.le) hwκ hwκ₀ hwκs heκ
    hform ks hnear
  rw [abs_of_pos ht] at hstrip
  have hNN : |planeFold s (convKer N) 0 0 - planeFold s (convKer Ns) 0 0| ≤
      AS * (Creg + 2 * B) * latticeExpSum (cS / 2 / 2) * t := by
    have hb0 : 0 ≤ AS * (Creg * t + 2 * B * t) := by positivity
    have hsn : driftStripNorm (N - Ns) cS ≤ ENNReal.ofReal (AS * (Creg * t + 2 * B * t)) := by
      refine hstripN.trans ?_
      rw [ENNReal.ofReal_mul hAS.le]
      exact mul_le_mul_right hstrip _
    refine (schur_difference hcS hb0 hwN hwNs heN heNs hsn).trans_eq ?_
    ring
  have hVset : ∀ U ∈ ({V, V} : Set (DriftTensors d (Site (L * s) (L * s)))),
      TensorInput (h₁ / 2) B₀ U := by
    intro U hU
    rcases hU with h' | h' <;> rw [h'] <;> exact hVin
  have hl := hline V V hVK hVK hVset
  have hw : ∀ j : Fin 2, ‖(![e, e] : Fin 2 → Amb d) j‖ ≤ 1 := by
    intro j
    fin_cases j <;> exact hn
  have hc (p : Fin 2) := corrections_bounded hcR hCR (Tools.dist_nonneg _) hl p ![0, 0]
    ![e, e] hw
  have hc1 := hc 0
  have hc2 := hc 1
  rw [mix_zero] at hc1 hc2
  have hee : inner ℝ ((![e, e] : Fin 2 → Amb d) 0) ((![e, e] : Fin 2 → Amb d) 1) = (1 : ℝ) :=
    he
  have heNs' : ∀ x, (ordinaryGrid φ L).nextForm Cs (-x) =
      (ordinaryGrid φ L).nextForm Cs x := hNs ▸ heNs
  have hfV := finite_map_fold hg (summable_abs_of_weighted hh.le hwκs) hCs heNs' V hVK
    (hVin 4 (Or.inl rfl)).2.1 (hVin 6 (Or.inr rfl)).2.1 t ![0, 0] ![e, e]
  simp only [← hQ, ← hNs] at hfV
  rw [hee, mul_one] at hfV
  have hper' : |driftFiniteMap Q V t 2 ![0, 0] ![e, e] - r * planeFold s (convKer κs') 0 0| ≤
      2 * CP * t := by
    have h3 : t ^ 3 ≤ t := pow_le_of_le_one ht.le ht1 three_ne_zero
    refine hper.trans ((mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hcP (Tools.dist_nonneg _ _ _))))).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_left h3 hCP]
  refine degenerate_arithmetic ht ht1 hCR hFl hr hκlow hN0 hNN hfV hc1 hc2 hper' ?_
  linarith

end SigmaModel.ReferenceRatioEstimate
