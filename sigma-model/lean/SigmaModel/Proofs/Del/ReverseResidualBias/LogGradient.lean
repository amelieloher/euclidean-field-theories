module

public import SigmaModel.Proofs.Del.ReverseResidualBias.TransportDifference
public import SigmaModel.Proofs.Stiff.RegularFieldControl.Noise

/-!
# The logarithm of the empty-history density ratio

P2:L3827–3835. The log partition contributes a matching first derivative
on the joint chart. The rotation is isometric at each fine site.
-/

public section

open SigmaModel.Compact SigmaModel.Hist SigmaModel.Stiff
open scoped Topology

namespace SigmaModel.DelReverseResidualBias

theorem smooth_log_partition {g : Grid} (D : ConditionalData g 2) {Ch ch vh : ℝ}
    (h : D.HistoryControl Ch ch vh) : SmoothOn (fun r => Real.log (D.Z r)) D.HistoryDomain := by
  apply (h.2.1.log (fun w hw => ?_)).congr
  · intro w hw
    simp only [normalizedExtension, dite_eq_left hw.1, Function.comp_apply]
  · rw [normalizedExtension, dite_eq_left hw.1]
    exact (h.2.2.1 _ hw.2).ne'

theorem transported_log_partition_jet {g : Grid} (D : ConditionalData g 2)
    {Ch ch vh : ℝ} (hCh : 0 ≤ Ch) (hch : 0 ≤ ch) (hvh : 0 ≤ vh)
    (hb : 0 ≤ D.b) (h : D.HistoryControl Ch ch vh)
    (T : Config g.X 3 → Config g.X 3) (O : g.X → Amb 3 ≃ₗᵢ[ℝ] Amb 3)
    (hT : ∀ q x, T q x = rotSpin (O x) (q x)) (o : g.Y) (radius : ℕ)
    (hId : ∀ x, radius < siteDist o (g.index x) → O x = LinearIsometryEquiv.refl ℝ _)
    (q : Config g.X 3) (V V' : Config g.Y 3)
    (hsrc : (T q,V) ∈ D.HistoryDomain) (htrg : (q,V') ∈ D.HistoryDomain)
    (hag : ∀ z, radius < siteDist o (blockLabel g z) →
      joinState (q,V') z = joinState (T q,V) z)
    (x : g.X) (v : Amb 3) (hv : ‖v‖ ≤ 1) :
    DifferentiableAt ℝ
      (normalizedExtension (fun q' => Real.log (D.Z (q',V')) - Real.log (D.Z (T q',V))))
      (Bg.ambientConfig q) ∧
    |jet (fun q' => Real.log (D.Z (q',V')) - Real.log (D.Z (T q',V))) q ![x] ![v]| ≤
      3 * Ch * Real.exp (vh * (radius + 1)) * Real.exp (-vh * siteDist o (g.index x)) := by
  have hopen : IsOpen D.HistoryDomain :=
    (CompactLocalCentres.isOpen_chart _).prod (CompactLocalCentres.isOpen_chart _)
  refine transported_difference_jet (fun r => Real.log (D.Z r)) hopen
    (smooth_log_partition D h) T O hT o radius hId q V V' hsrc htrg hag hvh hCh
    (fun r hr x v hv => ?_) (fun x v hv l hl => ?_) x v hv
  · have hh := h.2.2.2.2 r hr 1 ![Sum.inl x] ![v]
      (⟨le_rfl, Or.inl (by decide)⟩) (fun j => by fin_cases j; exact hv)
    refine hh.1.trans ?_
    refine mul_le_of_le_one_right hCh (Real.exp_le_one_iff.mpr ?_)
    nlinarith [mul_nonneg hch hb,
      mul_nonneg hvh (Nat.cast_nonneg (diameter (blockLabel g ∘ ![Sum.inl x])))]
  · have hh := h.2.2.2.2 (q,V') htrg 1 ![Sum.inl x] ![v]
      (⟨le_rfl, Or.inl (by decide)⟩) (fun j => by fin_cases j; exact hv)
    refine (hh.2 (T q,V) hsrc 0 l hl).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by linarith [mul_nonneg hch hb])) hCh

theorem affine_difference_jet {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (E H : Config X n → ℝ) (q : Config X n) (x : X) (v : Amb n)
    (a b : ℝ) (hb : 0 ≤ b)
    (hE : DifferentiableAt ℝ (normalizedExtension E) (Bg.ambientConfig q))
    (hH : DifferentiableAt ℝ (normalizedExtension H) (Bg.ambientConfig q)) :
    DifferentiableAt ℝ (normalizedExtension (fun u => a + b * E u - H u))
        (Bg.ambientConfig q) ∧
    |jet (fun u => a + b * E u - H u) q ![x] ![v]| ≤
      b * |jet E q ![x] ![v]| + |jet H q ![x] ![v]| := by
  let c := Bg.ambientConfig q
  have he : normalizedExtension (fun u => a + b * E u - H u) =ᶠ[𝓝 c]
      (fun w => a + b * normalizedExtension E w - normalizedExtension H w) := by
    filter_upwards [CompactPass.nonzero_nhds (w := c)
      (fun x => CompactLocalCentres.spin_ne_zero (q x))] with w hw
    simp only [normalizedExtension, dite_eq_left hw]
  have hh := ((hE.hasFDerivAt.const_mul b).const_add a).sub hH.hasFDerivAt
  have hd := hh.congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt, ?_⟩
  unfold jet
  simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero]
  change |fderiv ℝ _ c (Pi.single x v)| ≤
    b * |fderiv ℝ _ c (Pi.single x v)| + |fderiv ℝ _ c (Pi.single x v)|
  rw [hd.fderiv, sub_apply, smul_apply, smul_eq_mul]
  exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hb])

end SigmaModel.DelReverseResidualBias
