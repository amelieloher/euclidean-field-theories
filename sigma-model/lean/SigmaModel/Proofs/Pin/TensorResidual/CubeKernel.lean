module

public import SigmaModel.Proofs.Pin.TensorResidual.CubeGeometry

/-! Uniform physical lift jets at all spin pairs read from the output cube.
The quantifier order of L4409–L4411 is preserved by transporting the jets
from the original representative before taking physical derivatives. -/

public section

open scoped Matrix RealInnerProductSpace Topology
namespace SigmaModel.PinTensorResidual

open Bg LiftFlatScore LiftUncutSmoothProof Filter
open LiftPushforward (ambientProj)
noncomputable section

variable {n L : ℕ} [NeZero L]

private theorem coordinate_jet {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {f : E → I → ℝ} {p : E} {B : ℝ}
    (hf : LiftFlatScore.JetAt r f p B) (i : I) :
    LiftFlatScore.JetAt r (fun y => f y i) p B := by
  let P : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    simpa only [P, ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm u i
  exact (hf.map P).mono (mul_le_of_le_one_left hf.nonneg hP)

private theorem physical_input_small (D : LiftStepData n L) (e : Sph n)
    (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, ‖spinProj (V (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2)
    (x : Fine D) :
    ‖physicalInput (spinTriple D e x (ambientConfig (Sum.elim q V)))‖ ≤ 1/2 := by
  let v := V (D.chart.parent x)
  have ha : -1 < inner ℝ (v : Amb n) (e : Amb n) := by
    rw [real_inner_comm]
    exact (by norm_num : (-1 : ℝ) < 0).trans (hV _)
  change ‖shortestRotation v e (spinProj v (q x : Amb n))‖ ≤ _
  rw [(ShortestRotation.proof n v e ha).1]
  exact hq x

/-- The original output coordinate cube suffices for uniform ambient lift jets,
even when the tangent representative of the output does not belong to that cube. -/
theorem cube_kernel_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ)
    (Bpoly : ℝ) (d : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ E : ℕ, ∀ J (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e (w : D.OutputCoord → ℝ), ‖w‖ ≤ Real.log D.strength ^ 45 →
      ∀ (q : Config (Fine D) n),
      (∀ x, ‖spinProj (D.chart.outputAt e w (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2) →
      ∀ x α, LiftFlatScore.JetAt r (ambientUncut D e x α)
        (ambientConfig (Sum.elim q (D.chart.outputAt e w))) (K * D.strength^E) := by
  obtain ⟨E, hE⟩ := velocity_jets n L r hn hL φ A F σpoly Bpoly d c C hc hcC hσ
  obtain ⟨A₁, hA₁, ha⟩ := ambientCoords_jets n r
  obtain ⟨B, hB, hcol⟩ := ambientColumn_jets n r
  obtain ⟨P, hP, hpred⟩ := prediction_row_bound A F L
  refine ⟨E+r, fun J Cjet => ?_⟩
  obtain ⟨V₀, T, hV₀, hT, hvel⟩ := hE J Cjet
  let W := r.factorial * V₀ * A₁^r
  let H := (n:ℝ) * (2^r * B * W)
  refine ⟨P+H, T, by positivity, hT, ?_⟩
  intro D hb hr hJ hl hupper hspec e w hw q hq x α
  let V := D.chart.outputAt e w
  let p : Config (JointSite D) n := Sum.elim q V
  have hV := cube_output D hr e w hw
  have hb' := hr.hb
  have hanti j : 0 ≤ inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n) :=
    (hV.positive j).le
  have hcoords := ha L D hr e p hanti
  have hcan : (ambientCoords D e (ambientConfig p)).1 = canon D e w := hV.canonical
  have hj := hvel D hb hr hJ hl hupper hspec e α
    (w,(ambientCoords D e (ambientConfig p)).2) hw
  have hjet' := commonVelocity_canonical_jet D e w α _ r _ hj
  have he : (canon D e w,(ambientCoords D e (ambientConfig p)).2) =
      ambientCoords D e (ambientConfig p) := Prod.ext hcan.symm rfl
  rw [he] at hjet'
  have h := hcoords.comp hjet'
  have hA : 1 ≤ A₁*D.strength := one_le_mul_of_one_le_of_one_le hA₁ hb'
  rw [max_eq_right hA] at h
  have hjet : LiftFlatScore.JetAt r
      (fun u => commonVelocity D e α (ambientCoords D e u)) (ambientConfig p)
        (W*D.strength^(E+r)) := by
    refine h.mono ?_
    dsimp [W]
    simp only [mul_pow, pow_add]
    ring_nf
    exact le_rfl
  have hcol' j := hcol L D e x j p (by rw [real_inner_comm]; exact hanti _)
    (hV.small _) (physical_input_small D e q V hV.positive hq _)
  have hsum := (LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
    (hcol' j).mul (coordinate_jet hjet (x.1,j))).smul (spinNoise D.strength)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hnoise : ‖spinNoise D.strength‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (noise_pos hr).le, spinNoise]
    exact inv_le_one_of_one_le₀ (by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hr.hb)
  have hcorr : LiftFlatScore.JetAt r
      (fun u => spinNoise D.strength * ∑ j : Fin n,
        ambientColumn D e x j u * commonVelocity D e α (ambientCoords D e u) (x.1,j))
        (ambientConfig p) (H * D.strength^(E+r)) := by
    refine hsum.mono ?_
    calc
      _ ≤ 1 * ((n:ℝ)*(2^r*B*(W*D.strength^(E+r)))) :=
        mul_le_mul_of_nonneg_right hnoise (by positivity)
      _ = _ := by dsimp [H]; ring
  have hgrid : D.grid.side = L := by rw [hl.1]; rfl
  have hbnd : ‖liftPlaneKernel (LiftUncut.pred D) x α‖ ≤ P := by
    have hrow := hpred n D hl.2.1 hgrid hl.2.2.1 hl.2.2.2.1 x.1
    unfold liftPlaneKernel
    simp only [Matrix.of_apply]
    split
    · exact (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ α.1)).trans hrow
    · simpa only [norm_zero] using hP.le
  have hpj := (LiftFlatScore.JetAt.const r (liftPlaneKernel (LiftUncut.pred D) x α)
    (ambientConfig p)).mono hbnd
  refine (hpj.add hcorr).mono ?_
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right hP.le (one_le_pow₀ hb')) le_rfl

/-- Smoothness at every clipped read holds in the open wide chart, with no
order-dependent strength threshold. -/
theorem cube_kernel_smooth (D : LiftStepData n L) (hn : 3 ≤ n) (hr : ChartReady D)
    {φ : ℝ → ℝ} {A : ℕ → ℝ} {F : FormClass} {σpoly : ℕ → ℕ → ℝ}
    {Bpoly : ℝ} {d : ℕ → ℕ} {Cjet : ℕ → ℝ} {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hl : D.IsLocal φ A F σpoly Bpoly d Cjet) (hupper : D.upper = C)
    (hspec : ∀ V, MatrixInSpectralInterval c C (D.chart.precision V))
    (hns : (n:ℝ) ≤ Real.log D.strength)
    (e : Sph n) (w : D.OutputCoord → ℝ) (hw : ‖w‖ ≤ Real.log D.strength ^ 45)
    (q : Config (Fine D) n)
    (hq : ∀ x, ‖spinProj (D.chart.outputAt e w (D.chart.parent x)) (q x : Amb n)‖ ≤ 1/2)
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) :
    ContDiffAt ℝ (⊤ : ENat) (ambientUncut D e x α)
      (ambientConfig (Sum.elim q (D.chart.outputAt e w))) := by
  let V := D.chart.outputAt e w
  let p : Config (JointSite D) n := Sum.elim q V
  have hV := cube_output D hr e w hw
  have hcan : (ambientCoords D e (ambientConfig p)).1 = canon D e w := hV.canonical
  have hnorm : ‖canon D e w‖ ≤ Real.log D.strength ^ 46 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity [hr.hs])).mpr
    intro i
    calc
      _ ≤ ‖ambientProj e (siteVector i.1 w)‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖siteVector i.1 w‖ := SpinOutput.project_norm_le _ _
      _ ≤ n * ‖w‖ := ((siteVector i.1).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (siteVector_norm _) (norm_nonneg _))
      _ ≤ Real.log D.strength * Real.log D.strength ^ 45 :=
        mul_le_mul hns hw (norm_nonneg _) (by linarith [hr.hs])
      _ = _ := by ring
  have hdom : ‖(ambientCoords D e (ambientConfig p)).1‖ < radius D := by
    rw [hcan]
    exact hnorm.trans_lt (pow_lt_pow_right₀ (by linarith [hr.log_ge]) (by decide : 46 < 60))
  have hcoord := ambientCoords_smooth D e p hV.positive
  have hvel := velocity_smooth hn φ A F σpoly Bpoly d c C hc hcC Cjet D hr hl hupper
    hspec e α (ambientCoords D e (ambientConfig p)) hdom
  have hcomp := hvel.comp (ambientConfig p) hcoord
  have hcol j := ambientColumn_smooth D e x j p
    (by rw [real_inner_comm]; exact lt_trans (by norm_num) (hV.positive _))
    ((hV.small _).trans_lt (by norm_num))
    ((physical_input_small D e q V hV.positive hq _).trans_lt (by norm_num))
  unfold ambientUncut
  exact contDiffAt_const.add (contDiffAt_const.mul
    (ContDiffAt.sum fun j _ => (hcol j).mul (contDiffAt_pi.mp hcomp (x.1,j))))

/-- The uncut lift is represented by the ambient formula throughout a
neighbourhood of any pair in the two positive hemispheres. -/
theorem positive_kernel_germ (D : LiftStepData n L) (hr : RawReady D)
    (e : Sph n) (q : Config (Fine D) n) (V : Config (Coarse D) n)
    (hV : ∀ j, 0 < inner ℝ (e : Amb n) (V j : Amb n))
    (hq : ∀ x, 0 < inner ℝ (V (D.chart.parent x) : Amb n) (q x : Amb n))
    (x : LiftLabel (Fine D) n) (α : LiftLabel (Coarse D) n) :
    ∀ᶠ v in 𝓝 (Sum.elim q V), ambientUncut D e x α (ambientConfig v) =
      D.uncut (v ∘ Sum.inl) (v ∘ Sum.inr) x α := by
  let p : Config (JointSite D) n := Sum.elim q V
  have hsite (i : JointSite D) :
      Continuous (fun v : Config (JointSite D) n => (v i : Amb n)) :=
    continuous_subtype_val.comp (continuous_apply i)
  have h₁ (j : Coarse D) : ∀ᶠ v in 𝓝 p, 0 < inner ℝ (e : Amb n) (v (Sum.inr j) : Amb n) :=
    (continuous_const.inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hV j))
  have h₂ (i : Fine D) : ∀ᶠ v in 𝓝 p,
      0 < inner ℝ (v (Sum.inr (D.chart.parent i)) : Amb n) (v (Sum.inl i) : Amb n) :=
    ((hsite _).inner (hsite _)).continuousAt.eventually (lt_mem_nhds (hq i))
  filter_upwards [Filter.eventually_all.mpr h₁, Filter.eventually_all.mpr h₂] with v hV' hq'
  exact ambientUncut_trace D hr e x α v hV' hq'

end
end SigmaModel.PinTensorResidual
