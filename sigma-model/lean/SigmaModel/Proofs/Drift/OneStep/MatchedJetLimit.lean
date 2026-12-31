module

public import SigmaModel.Statements.Drift.FiniteParts2
public import SigmaModel.Proofs.Drift.OneStep.PlaneLimit
import SigmaModel.Proofs.Drift.MapContraction.MatchJets
import SigmaModel.Proofs.Drift.MapContraction.FoldLimit
import SigmaModel.Proofs.Drift.MapContraction.Norms

/-!
# Reading the scalar and quartic jets of a matched plane map

L2387–L2408. The formal coupling gives the normalized equations for
the first and second coefficients.

The coefficient extraction is adapted from sigma-model,
`SigmaModel/Proofs/Drift/MapContraction/Uniqueness.lean`.

-/

public section

open Filter
open scoped ENNReal Topology

namespace SigmaModel.DriftMapOneStepBounds

open DriftMapContraction DriftWard

theorem matching_scalar_entry {d : ℕ} (hd : 0 < d)
    {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice} {α ζ : ℝ}
    (hM : DriftMapMatches M T α ζ) (x y : Lattice) (j : Fin 3) :
    iteratedDeriv j.val (fun t => (M t).K x y) 0 =
      j.val.factorial *
        (![T.K 0 x y, T.K 1 x y + α * T.K 0 x y, T.K 2 x y + ζ * T.K 0 x y] j) := by
  let w : Fin 2 → Amb d := fun _ => EuclideanSpace.single ⟨0, hd⟩ 1
  have hw : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : Amb d)‖ = 1 := by simp
  have hm := hM 2 (Or.inl rfl) ![x, y] w j.val j.isLt
  simp only [DriftTensors.entry, Matrix.cons_val_zero, Matrix.cons_val_one, w,
    real_inner_self_eq_norm_sq, hw, one_pow, mul_one, DriftSeries.eval, Fin.sum_univ_three,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul] at hm
  rw [hm]
  simpa only [add_assoc] using coupling_jet (T.K 0 x y) (T.K 1 x y) (T.K 2 x y) α ζ j

theorem matching_quartic_entry {d : ℕ}
    {T : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice} {α ζ : ℝ}
    (hM : DriftMapMatches M T α ζ) (I : Fin 4 → Lattice) (w : Fin 4 → Amb d) (j : Fin 2) :
    iteratedDeriv j.val (fun t => (M t).F I w) 0 = ![T.F 0 I w, T.F 1 I w + α * T.F 0 I w] j := by
  have hm := hM 4 (Or.inr (Or.inl rfl)) I w j.val j.isLt
  simp only [DriftTensors.entry, DriftSeries.eval, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, one_mul] at hm
  rw [hm]
  have he := coupling_jet (T.F 0 I w) (T.F 1 I w) 0 α ζ (j.castLE (by decide))
  fin_cases j <;> simp_all

/-- For a scalar convolution coefficient this gives the corresponding
row at all sites. -/
theorem scalar_row_conv {d : ℕ} {h : ℝ} {T : DriftSeries d Lattice}
    (hT : IsDriftJetLocal h T) (j : Fin 3) : T.K j = convKer (T.K j 0) := by
  obtain ⟨k, hk, _, _, _⟩ := hT.1 j
  rw [hk]
  have he : convKer k 0 = k := by funext x; simp [convKer]
  rw [he]

/-- Scalar jets of the matched map are convolution kernels. -/
theorem scalar_time_jet_conv {d : ℕ} (hd : 0 < d)
    {T : DriftSeries d Lattice} {h : ℝ} {M : ℝ → DriftTensors d Lattice} {α ζ : ℝ}
    (hT : IsDriftJetLocal h T) (hM : DriftMapMatches M T α ζ) (j : Fin 3) :
    (driftMapTimeJet M j.val).K = convKer ((driftMapTimeJet M j.val).K 0) := by
  funext x y
  simp only [driftMapTimeJet, convKer, matching_scalar_entry hd hM]
  have he (k : Fin 3) : T.K k x y = T.K k 0 (y - x) :=
    congrFun (congrFun (scalar_row_conv hT k) x) y
  simp only [he]

/-- A weighted error tending to zero and an entrywise limit give
the same limit for the approximating entries. -/
theorem finite_jet_entry_limit {f g : ℕ → ℝ} {v E c : ℝ}
    (_hE : 0 ≤ E) (hc : 0 < c)
    (hg : Tendsto g atTop (𝓝 v))
    (hbound : ∀ s, |f s - g s| ≤ E * Real.exp (-c * (s + 3 : ℕ))) :
    Tendsto f atTop (𝓝 v) := by
  have hExp : Tendsto (fun s : ℕ => E * Real.exp (-c * (s + 3 : ℕ))) atTop (𝓝 0) := by
    have hN : Tendsto (fun s : ℕ => ((s + 3 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 3)
    have hn : Tendsto (fun s : ℕ => -c * (s + 3 : ℕ)) atTop atBot :=
      hN.const_mul_atTop_of_neg (neg_neg_of_pos hc)
    simpa using (Real.tendsto_exp_atBot.comp hn).const_mul E
  have hzero : Tendsto (fun s => f s - g s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun s => by simpa [Real.norm_eq_abs] using hbound s) hExp
  have he : f = fun s => (f s - g s) + g s := by funext s; ring
  rw [he]
  simpa using hzero.add hg

/-- At unit tangent arguments, the recovered scalar time jet is the
entrywise limit of the finite time jets. -/
theorem scalar_finite_jet_limit {d L : ℕ} [NeZero L] (hd : 0 < d)
    {φ : ℝ → ℝ} {T T' : DriftSeries d Lattice} {M : ℝ → DriftTensors d Lattice}
    {α ζ E c h : ℝ} (hE : 0 ≤ E) (hc : 0 < c)
    (hT' : IsDriftJetLocal h T') (hM : DriftMapMatches M T' α ζ)
    (hJ : DriftMapJetBound φ L T M E c) (j : Fin 3) (x y : Lattice) :
    let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
    Tendsto (fun s : ℕ => iteratedDeriv j.val (fun t =>
      driftSquareMap φ L (s + 3) (T.eval t) t 2
        ((squarePeriods s).proj ∘ ![x, y]) (fun _ => e)) 0) atTop
      (𝓝 ((driftMapTimeJet M j.val).K x y)) := by
  intro e
  have he : ‖e‖ = 1 := by simp [e]
  let R := driftMapTimeJet M j.val
  have hR : R.K = convKer (R.K 0) := scalar_time_jet_conv hd hT' hM j
  have hs := hJ.1 j.val (by omega) 0
  change Summable (fun y => |R.K 0 y|) at hs
  let G (s : ℕ) := (R.fold (squarePeriods s)).entry 2
    ((squarePeriods s).proj ∘ ![x, y]) (fun _ => e)
  have hG : Tendsto G atTop (𝓝 (R.K x y)) := by
    have h := tendsto_square_foldKernel _ hs x y
    have he' : R.K x y = R.K 0 (y - x) := congrFun (congrFun hR x) y
    rw [he']
    convert h using 1
    funext s
    let P := squarePeriods s
    change foldKernel P.lift P.proj R.K (P.proj x) (P.proj y) * inner ℝ e e =
      foldKernel P.lift P.proj (convKer (R.K 0)) (P.proj x) (P.proj y)
    rw [real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    exact congrArg (fun K => foldKernel P.lift P.proj K (P.proj x) (P.proj y)) hR
  refine finite_jet_entry_limit hE hc hG fun s => ?_
  have hB := (hJ.2.2.2 (s + 3) (by omega)).2 2 (.inl rfl) j.val j.isLt
  have hentry : ENNReal.ofReal |iteratedDeriv j.val (fun t =>
      driftSquareMap φ L (s + 3) (T.eval t) t 2
        ((squarePeriods s).proj ∘ ![x, y]) (fun _ => e)) 0 - G s| ≤
      ENNReal.ofReal (E * Real.exp (-c * (s + 3 : ℕ))) := by
    refine le_trans ?_ hB
    unfold driftTensorNorm
    refine le_iSup_of_le ((squarePeriods s).proj ∘ ![x, y]) (le_iSup_of_le (fun _ => e)
      (le_iSup_of_le (fun _ => he.le) ?_))
    simp [G, R, squarePeriods]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hentry

end SigmaModel.DriftMapOneStepBounds
