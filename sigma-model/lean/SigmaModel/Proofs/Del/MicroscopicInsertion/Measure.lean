module

public import SigmaModel.Proofs.Del.MicroscopicInsertion.Profile
import SigmaModel.Proofs.Del.SliceBalls.InsertionArea
import SigmaModel.Proofs.Del.InsertionImage.Lattice
import SigmaModel.Proofs.Del.SliceReduction.Measurable
import SigmaModel.Proofs.Del.MicroscopicBalls.Fibre
import SigmaModel.Proofs.Hist.PrefixPaths.WeightedMap
import SigmaModel.Proofs.Bg.Sphere.Shortest.Rotation

/-! Conditional area and the microscopic Gibbs bound along insertion, P2:L3939 and L3997–4000. -/

public section

namespace SigmaModel.DelMicroscopicInsertion

open Del Compact Bg MeasureTheory
open scoped ENNReal

noncomputable section

variable {R : ℕ} [NeZero R]

omit [NeZero R] in
theorem measurable_path {ψ : ℝ → ℝ} (hψ : InsertionCutoff ψ) {r : ℝ} (hr : 0 < r)
    {frame : Sph 3 → Sph 3} (hf : Del.IsFrame frame) (s : ℝ)
    (p base : Site R R) (sign : Fin 2) :
    Measurable (fun z : ℝ × (Spins R 3 × Sph 2) =>
      insertionMap ψ r (z.1 * s) frame p base z.2.2 sign z.2.1) := by
  apply Measurable.of_eval
  intro x
  apply Measurable.subtype_mk
  let Ω := ℝ × (Spins R 3 × Sph 2)
  have hb : Measurable (fun z : Ω => z.2.1 base) :=
    (measurable_pi_apply base).comp (measurable_fst.comp measurable_snd)
  have hb' : Measurable (fun z : Ω => (z.2.1 base : Amb 3)) := measurable_subtype_coe.comp hb
  have hq : Measurable (fun z : Ω => (z.2.1 x : Amb 3)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply x).comp
      (measurable_fst.comp measurable_snd))
  have ha := (DelSliceBalls.measurable_frameVector hf.1).comp
    (hb.prodMk (measurable_snd.comp measurable_snd))
  have hc := DelSliceBalls.continuous_cross.measurable.comp (hb'.prodMk ha)
  let w (z : Ω) := insertionProfile ψ r (z.1 * s) (ContinuousLinearEquiv.refl ℝ E2) (faceOffset p x)
  have hw : Measurable w :=
    (plane_scale_smooth ψ r s (DelInsertionImage.faceOffset_ne_zero p x)).continuous.measurable.comp
      measurable_fst
  have hwi (i : Fin 3) : Measurable (fun z : Ω => w z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable.comp hw
  have hp : Measurable (fun z : Ω =>
      profileAt ψ r (z.1 * s) frame (z.2.1 base) z.2.2 sign (faceOffset p x)) :=
    (((hwi 0).smul ha).add
      (((hwi 1).const_mul (if sign = 0 then (1 : ℝ) else -1)).smul hc)).add ((hwi 2).smul hb')
  change Measurable (fun z : Ω =>
    (insertionMap ψ r (z.1 * s) frame p base z.2.2 sign z.2.1 x : Amb 3))
  simp only [insertion_coord hψ hr hf, Shortest.rotation_apply]
  have hsum := hb'.add hp
  have innerM {f g : Ω → Amb 3} (hmf : Measurable f) (hmg : Measurable g) :
      Measurable (fun z => inner ℝ (f z) (g z)) := continuous_inner.measurable.comp (hmf.prodMk hmg)
  exact (hq.sub ((((innerM hb' hp).const_add 1).inv.mul (innerM hsum hq)).smul hsum)).add
    (((innerM hb' hq).const_mul (2 : ℝ)).smul hp)

theorem map_path_le {β δ D s : ℝ} (hβ : 0 ≤ β) {p : Site R R}
    {T : Spins R 3 → Spins R 3} (hT : Measurable T)
    (harea : (productUnif (Site R R) 3).map T = productUnif (Site R R) 3)
    (hE : ∀ q ∈ insertionEvent D s p, torusEnergy 1 (T q) ≤ torusEnergy 1 q + δ) :
    ((torusLaw β R R 3).restrict (insertionEvent D s p)).map T ≤
      ENNReal.ofReal (Real.exp (δ * β)) • torusLaw β R R 3 := by
  let ρ := productUnif (Site R R) 3
  let g (q : Spins R 3) := ENNReal.ofReal (Real.exp (-torusEnergy β q))
  let S := insertionEvent D s p
  have hS := DelSliceReduction.measurableSet_insertionEvent D s p
  have hg : Measurable g := by
    simp only [g, funext (DelMicroscopicBalls.torusEnergy_eq β)]
    exact (Real.continuous_exp.comp
      (continuous_const.mul DelMicroscopicBalls.continuous_energy).neg).measurable.ennreal_ofReal
  have hw : ∀ᵐ q ∂ρ.restrict S, g q ≤ ENNReal.ofReal (Real.exp (δ * β)) * g (T q) := by
    filter_upwards [ae_restrict_mem hS] with q hq
    have h := mul_le_mul_of_nonneg_left (hE q hq) hβ
    simp only [g, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    simp only [DelMicroscopicBalls.torusEnergy_eq 1, one_mul] at h
    simp only [DelMicroscopicBalls.torusEnergy_eq β]
    linarith
  have hm := HistoryPrefixPaths.map_restrict_withDensity_le hT hS hg
    (k := 1) (μ := ρ) (ν := ρ) (by simp [ρ, harea]) hw
  rw [mul_one] at hm
  unfold torusLaw normalize
  rw [Measure.restrict_smul, Measure.map_smul _ hT.aemeasurable, smul_comm]
  gcongr

end

end SigmaModel.DelMicroscopicInsertion
