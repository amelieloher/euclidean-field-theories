module

public import SigmaModel.Proofs.Excess.RealTime.PowerSum
public import SigmaModel.Statements.Excess.Spectral
public import SigmaModel.Proofs.Loc.CylinderPressure.Spectral

/-! CountRealTime, the real-time excess and normalized excited spectrum, L7115–L7119. -/

public section

open Filter
open scoped Topology

namespace SigmaModel

namespace ExcessRealTime

variable {n w : ℕ} {β : ℝ} (D : CountSpectrum n β w)

private theorem weight_nonneg (i : D.Index) : 0 ≤ D.weight i :=
  div_nonneg (D.isEigenbasis i).1.1 D.norm_pos.le

private theorem weight_le_one (i : D.Index) : D.weight i ≤ 1 :=
  (div_le_one D.norm_pos).2 (D.isEigenbasis i).1.2

private theorem weight_lt_one (i : {i : D.Index // i ≠ D.top}) :
    D.weight i.val < 1 := by
  apply (div_lt_one D.norm_pos).2
  exact lt_of_le_of_ne (D.isEigenbasis i.val).1.2
    (fun h => i.property (D.top_simple i.val h))

private theorem weight_rpow (t : ℝ) (i : D.Index) :
    D.weight i ^ t = D.eigenvalue i ^ t / ‖D.operator‖ ^ t :=
  Real.div_rpow (D.isEigenbasis i).1.1 D.norm_pos.le t

private theorem summable_weight_rpow {t : ℝ}
    (hs : Summable (fun i => D.eigenvalue i ^ t)) :
    Summable (fun i => D.weight i ^ t) := by
  simpa only [weight_rpow D] using hs.div_const (‖D.operator‖ ^ t)

private theorem power_sum_eq {t : ℝ} (hs : Summable (fun i => D.eigenvalue i ^ t)) :
    1 + D.excited t = (∑' i, D.eigenvalue i ^ t) / ‖D.operator‖ ^ t := by
  classical
  have h := (summable_weight_rpow D hs).sum_add_tsum_compl (s := {D.top})
  rw [Finset.sum_singleton, show D.weight D.top = 1 by
    simp [CountSpectrum.weight, D.top_eq, D.norm_pos.ne'], Real.one_rpow] at h
  rw [show ((↑({D.top} : Finset D.Index) : Set D.Index)ᶜ) =
    {i | i ≠ D.top} by ext i; simp] at h
  change 1 + D.excited t = ∑' i, D.weight i ^ t at h
  rw [h]
  simp only [weight_rpow D, tsum_div_const]

private theorem summable_excited {t : ℝ} (hs : Summable (fun i => D.eigenvalue i ^ t)) :
    Summable (fun i : {i : D.Index // i ≠ D.top} => D.weight i.val ^ t) :=
  (summable_weight_rpow D hs).subtype _

private theorem excited_nonneg (t : ℝ) : 0 ≤ D.excited t :=
  tsum_nonneg fun i => Real.rpow_nonneg (weight_nonneg D i.val) t

private theorem excited_antitone
    (hs : ∀ t : ℝ, 2 ≤ t → Summable (fun i => D.eigenvalue i ^ t)) :
    AntitoneOn D.excited (Set.Ici 2) := by
  intro s hs' t ht hst
  exact Summable.tsum_le_tsum
    (fun i => Real.rpow_le_rpow_of_exponent_ge' (weight_nonneg D i.val)
      (weight_le_one D i.val) (by linarith [show 2 ≤ s from hs']) hst)
    (summable_excited D (hs t ht)) (summable_excited D (hs s hs'))

private theorem excited_tendsto :
    Tendsto D.excited atTop (𝓝 0) :=
  RealTimePowerSum.tendsto_zero (a := 2) (by norm_num)
    (fun i => weight_nonneg D i.val) (weight_lt_one D)
    (summable_excited D (by simpa only [Real.rpow_two] using D.summable_sq))

private theorem realExcess_eq (p t : ℝ) (hs : Summable (fun i => D.eigenvalue i ^ t))
    (hpos : 0 < ∑' i, D.eigenvalue i ^ t) :
    D.realExcess p t = Real.log (∑' i, D.eigenvalue i ^ t) - t * w * p := by
  unfold CountSpectrum.realExcess CountSpectrum.rate
  rw [power_sum_eq D hs, Real.log_div hpos.ne' (Real.rpow_pos_of_pos D.norm_pos _).ne',
    Real.log_rpow D.norm_pos]
  ring

end ExcessRealTime

open ExcessRealTime in
theorem CountRealTime.proof : CountRealTime.Stmt := by
  intro n hn β p hβ hp w _ hw D
  have hrate : 0 ≤ D.rate p := sub_nonneg.mpr
    (LocCylinderPressure.proof n hn β p hβ hp w hw D.operator D.represents).2.1
  obtain ⟨hsum, hint, hconv, hanti⟩ :=
    LocRectangleRealTime.proof n hn β p hβ hp w hw D.operator D.represents
      D.Index D.basis D.eigenvalue D.isEigenbasis
  have heq (t : ℝ) (ht : 2 ≤ t) :
      D.realExcess p t = Real.log (∑' i, D.eigenvalue i ^ t) - t * w * p :=
    realExcess_eq D p t (hsum t ht).1 (hsum t ht).2.1
  refine ⟨hrate, ?_, excited_antitone D (fun t ht => (hsum t ht).1),
    excited_tendsto D, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨summable_excited D (hsum t ht).1, excited_nonneg D t,
      heq t ht ▸ (hsum t ht).2.2⟩
  · exact hconv.congr (fun t ht => (heq t ht).symm)
  · intro u hu v hv huv
    change D.realExcess p v / (v * w) ≤ D.realExcess p u / (u * w)
    rw [heq u hu, heq v hv]
    exact hanti hu hv huv
  · intro t _ ht
    have ht' : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
    rw [heq t ht']
    exact hint t ht

end SigmaModel
