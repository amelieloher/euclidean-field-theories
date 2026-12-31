module

public import SigmaModel.Statements.Stiff.Reference
public import SigmaModel.Proofs.Obs.FreeStep.Symbol
public import SigmaModel.Proofs.Stiff.RatioEstimate.Jets
public import SigmaModel.Proofs.Drift.HighPrediction.Geometry
import SigmaModel.Proofs.Stiff.RatioEstimate.Steps
import SigmaModel.Proofs.Stiff.RatioEstimate.Grid
import SigmaModel.Proofs.Stiff.RatioEstimate.Kernel
import SigmaModel.Proofs.Stiff.RatioEstimate.Pole
import SigmaModel.Proofs.Drift.OneStep.ScalarPath

/-!
# `ReferenceRatioEstimate` for data with a non-positive chart radius

The statement puts no sign on the radius `τ` of the tests. For `τ ≤ 0` the chart is empty, so
the output energy and its Hessian `K'` vanish. The regular jet estimate then says that the Schur
form of the incoming kernel is of order `t`, while the Schur form of the trajectory is bounded
below. These two facts exclude such data for small `t`.
-/

public section

open scoped ENNReal Matrix
open SigmaModel.Pred SigmaModel.Stiff SigmaModel.Compact

namespace SigmaModel.ReferenceRatioEstimate

open FreeStep DriftHighPrediction

/-- The Hessian of the zero energy vanishes. -/
theorem hessian_of_zero {d : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    {K : Matrix X X ℝ} (hK : IsScalarHessian (fun _ : Config X (d + 1) => (0 : ℝ)) K)
    (hd : 0 < d) (x y : X) : K x y = 0 := by
  let e : Amb d := EuclideanSpace.single ⟨0, hd⟩ 1
  have h := poleJet_hessian hK ![x, y] ![e, e]
  have he : inner ℝ e e = (1 : ℝ) := by simp [e]
  have h0 : normalizedExtension (fun _ : Config X (d + 1) => (0 : ℝ)) = fun _ => 0 := by
    funext v
    unfold normalizedExtension
    split <;> rfl
  have hz : poleJet (m := 2) (fun _ : Config X (d + 1) => (0 : ℝ)) ![x, y] ![e, e] = 0 := by
    unfold poleJet driftDerivative
    rw [h0, iteratedFDeriv_fun_zero]
    rfl
  have h' : (0 : ℝ) = K x y * inner ℝ e e := hz.symm.trans h
  rw [he, mul_one] at h'
  exact h'.symm

/-- On an empty chart the output energy vanishes, so the Schur form of the incoming kernel is
bounded by the error of the regular jets. -/
theorem schur_small_of_radius {d : ℕ} (g : Grid) (D : ConditionalData g d) {θ Creg a : ℝ}
    (hd : 0 < d) (hτ : ¬ 0 < D.tests.τ) {K' : Matrix g.Y g.Y ℝ}
    (hK' : IsScalarHessian (D.output θ) K') (hjet : RegularJetErrors D θ Creg a K')
    (y : g.Y) : |GridSchur g D.φ D.incoming.K y y| ≤ Creg / D.b := by
  have hempty : chart (n := d + 1) (R := g.fine) D.tests.τ = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun q hq => hτ ?_
    exact (norm_nonneg _).trans_lt (hq (0, 0))
  have hout : D.output θ = fun _ => 0 := by
    funext V'
    change -Real.log (∫ q in chart D.tests.τ, _ ∂_) / _ = 0
    rw [hempty]
    simp
  rw [hout] at hK'
  have h0 : K' y y = 0 := hessian_of_zero hK' hd y y
  have hq := hjet.2 y y
  change |θ * K' y y - GridSchur g D.φ D.incoming.K y y| ≤
    Creg / D.b * Real.exp (-a * (siteDist y y : ℝ)) at hq
  have hy : siteDist y y = 0 := by simp [siteDist]
  rwa [h0, mul_zero, zero_sub, abs_neg, hy, Nat.cast_zero, mul_zero, Real.exp_zero,
    mul_one] at hq

/-- The diagonal Schur forms of two nearby kernels are close. -/
theorem schur_difference {s : ℕ} [NeZero s] {N Ns : Lattice → ℝ} {c δ : ℝ} (hc : 0 < c)
    (hδ : 0 ≤ δ) (hN : Summable fun x => |N x| * Real.exp (c * latticeSize x))
    (hNs : Summable fun x => |Ns x| * Real.exp (c * latticeSize x))
    (he : ∀ x, N (-x) = N x) (hes : ∀ x, Ns (-x) = Ns x)
    (hstrip : driftStripNorm (N - Ns) c ≤ ENNReal.ofReal δ) :
    |planeFold s (convKer N) 0 0 - planeFold s (convKer Ns) 0 0| ≤
      δ * latticeExpSum (c / 2 / 2) := by
  have hS : 0 < latticeExpSum (c / 2 / 2) := latticeExpSum_pos (by positivity)
  have hws : Summable fun x => |N x - Ns x| * Real.exp (c * latticeSize x) := by
    refine (hN.add hNs).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have hent (x : Lattice) : |N x - Ns x| ≤ δ * Real.exp (-(c / 2) * latticeSize x) :=
    strip_entry_decay hc hδ (by positivity) (by linarith) hws
      (fun x => by rw [he, hes]) hstrip x
  have hpf := planeFold_entry_le (R := s) (half_pos hc) hδ hent 0 0
  rw [planeFold_sub (summable_abs_of_weighted hc.le hN)
    (summable_abs_of_weighted hc.le hNs)] at hpf
  refine hpf.trans (mul_le_of_le_one_right (mul_nonneg hδ hS.le) (Real.exp_le_one_iff.2 ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Tools.dist_nonneg _ _ _)

/-- The diagonal of the folded trajectory kernel is bounded below. -/
theorem free_lower {s : ℕ} [NeZero s] (hs : 2 ≤ s) {F : FormClass} {h H B u : ℝ}
    (hh : 0 < h) (hhH : h ≤ H) (hB : 0 ≤ B) {κ₀ κu : Lattice → ℝ} (hκ₀ : IsForm F κ₀)
    (hw₀ : Summable fun x => |κ₀ x| * Real.exp (H * latticeSize x))
    (k : SeriesKernel F H B u κ₀ κu)
    (hsmall : 2 * B * |u| * latticeExpSum (h / 2 / 2) ≤ 2 * F.lower) :
    2 * F.lower ≤ planeFold s (convKer κu) 0 0 := by
  have hH : 0 < H := hh.trans_le hhH
  have hS : 0 < latticeExpSum (h / 2 / 2) := latticeExpSum_pos (by positivity)
  have heκ₀ : ∀ x, κ₀ (-x) = κ₀ x := even_of_turn hκ₀.turn
  have hδ : 0 ≤ 2 * B * |u| := by positivity
  have hsk : driftStripNorm (κu - κ₀) h ≤ ENNReal.ofReal (2 * B * |u|) := by
    refine le_trans ?_ k.near
    exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun j => (hp j).trans_le hhH) le_rfl
  have hws : Summable fun x => |κu x - κ₀ x| * Real.exp (h * latticeSize x) := by
    refine (k.weighted.add hw₀).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    have hle : Real.exp (h * latticeSize x) ≤ Real.exp (H * latticeSize x) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hhH
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    rw [← add_mul]
    exact mul_le_mul (abs_sub _ _) hle (Real.exp_pos _).le (by positivity)
  have hent (x : Lattice) : |κu x - κ₀ x| ≤
      2 * B * |u| * Real.exp (-(h / 2) * latticeSize x) :=
    strip_entry_decay hh hδ (by positivity) (by linarith) hws
      (fun x => by rw [k.even, heκ₀]) hsk x
  have habs₀ := summable_abs_of_weighted hH.le hw₀
  have hpf := planeFold_entry_le (R := s) (half_pos hh) hδ hent 0 0
  rw [planeFold_sub (summable_abs_of_weighted hH.le k.weighted) habs₀] at hpf
  have hpf' : |planeFold s (convKer κu) 0 0 - planeFold s (convKer κ₀) 0 0| ≤
      2 * B * |u| * latticeExpSum (h / 2 / 2) := by
    refine hpf.trans (mul_le_of_le_one_right (mul_nonneg hδ hS.le)
      (Real.exp_le_one_iff.2 ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Tools.dist_nonneg _ _ _)
  have hlow := planeFold_diagonal_lower (s := s) hs hκ₀ habs₀ heκ₀
  have h1 := (abs_le.1 hpf').1
  linarith

/-- The strip distance of the incoming kernel from the trajectory kernel. -/
theorem strip_to_trajectory {F : FormClass} {h H B u δ : ℝ} (hh : 0 < h) (hhH : h ≤ H)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) {κ κ₀ κu : Lattice → ℝ}
    (hw : Summable fun x => |κ x| * Real.exp (h * latticeSize x))
    (hw₀ : Summable fun x => |κ₀ x| * Real.exp (h * latticeSize x))
    (hwu : Summable fun x => |κu x| * Real.exp (h * latticeSize x))
    (he : ∀ x, κ (-x) = κ x) (hκ₀ : IsForm F κ₀) (k : SeriesKernel F H B u κ₀ κu)
    (hnear : driftStripNorm (κ - κ₀) h ≤ ENNReal.ofReal δ) :
    driftStripNorm (κ - κu) h ≤ ENNReal.ofReal (δ + 2 * B * |u|) := by
  have heκ₀ : ∀ x, κ₀ (-x) = κ₀ x := even_of_turn hκ₀.turn
  have h1 : driftStripNorm (κu - κ₀) h ≤ ENNReal.ofReal (2 * B * |u|) := by
    refine le_trans ?_ k.near
    exact iSup₂_le fun p hp => le_iSup₂_of_le p (fun j => (hp j).trans_le hhH) le_rfl
  have hsub (f g : Lattice → ℝ) (hf : Summable fun x => |f x| * Real.exp (h * latticeSize x))
      (hg : Summable fun x => |g x| * Real.exp (h * latticeSize x)) :
      Summable fun x => |(f - g) x| * Real.exp (h * latticeSize x) := by
    refine (hf.add hg).of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le
  have h2 := DriftMapOneStepBounds.stripNorm_sub_le (k := κ - κ₀) (k' := κu - κ₀) hh
    (hsub _ _ hw hw₀) (hsub _ _ hwu hw₀)
    (fun x => by simp only [Pi.sub_apply, he, heκ₀])
    (fun x => by simp only [Pi.sub_apply, k.even, heκ₀])
  rw [sub_sub_sub_cancel_right] at h2
  refine h2.trans ((add_le_add hnear h1).trans_eq ?_)
  rw [← ENNReal.ofReal_add hδ (by positivity)]

/-- The corrections at the trajectory input are bounded by the constant of the finite-map
estimate. -/
theorem corrections_bounded {d : ℕ} {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) {δ : ℝ≥0∞}
    {X : Type} {m : ℕ} {D : ℝ → Fin 2 → DriftTensor d X m} {dX : X → X → ℝ}
    (hdX : ∀ x y, 0 ≤ dX x y) (hD : DriftCorrectionLineBound dX c C δ D)
    (p : Fin 2) (I : Fin m → X) (w : Fin m → Amb d) (hw : ∀ a, ‖w a‖ ≤ 1) :
    |D 0 p I w| ≤ C := by
  refine (line_value hC hD p I w hw).trans
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hc ?_))))
  exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => hdX _ _

/-- The final inequalities: the lower bound of the free kernel exceeds everything else. -/
theorem degenerate_arithmetic {F N Ns P fV c₁ c₂ r t Creg E CR CP : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (hCR : 0 ≤ CR) (hF : 0 < F) (hr : 1 / 2 ≤ r) (hP : 2 * F ≤ P)
    (hN : |N| ≤ Creg * t) (hNN : |N - Ns| ≤ E * t) (hfV : fV = Ns + t * c₁ + t ^ 2 * c₂)
    (hc₁ : |c₁| ≤ CR) (hc₂ : |c₂| ≤ CR) (hper : |fV - r * P| ≤ 2 * CP * t)
    (hsmall : (Creg + E + 2 * CR + 2 * CP) * t < F) : False := by
  have hr0 : 0 < r := by linarith
  have hrP : F ≤ r * P := by
    have := mul_le_mul hr hP (by positivity) hr0.le
    linarith
  have t2 : t ^ 2 ≤ t := pow_le_of_le_one ht.le ht1 two_ne_zero
  have q1 := (abs_le.1 hper).1
  have q2 := (abs_le.1 hNN).1
  have q3 := (abs_le.1 hN).2
  have q4 : t * c₁ ≤ t * CR := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc₁) ht.le
  have q5 : t ^ 2 * c₂ ≤ t * CR :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc₂) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right t2 hCR)
  have e1 : (Creg + E + 2 * CR + 2 * CP) * t = Creg * t + E * t + t * CR + t * CR +
      2 * CP * t := by ring
  linarith

end SigmaModel.ReferenceRatioEstimate
