module

public import SigmaModel.Proofs.Lift.Uncut.Extension

/-! Polynomial ambient derivative bounds for the uncut coefficient, L4016. -/

public section

namespace SigmaModel.LiftUncutSmoothProof

open Bg LiftFlatScore Filter
open scoped Matrix RealInnerProductSpace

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

omit [NeZero L] in
private theorem noise_le_one (D : LiftStepData n L) (hr : ChartReady D) :
    ‖spinNoise D.strength‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (noise_pos hr).le, spinNoise]
  exact inv_le_one_of_one_le₀ (by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hr.hb)

theorem ambientUncut_jets (n L r : ℕ) [NeZero L] (hn : 3 ≤ n) (hL : 2 ≤ L)
    (φ : ℝ → ℝ) (A : ℕ → ℝ) (F : FormClass) (σpoly : ℕ → ℕ → ℝ) (Bpoly : ℝ)
    (d : ℕ → ℕ) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hσ : ∀ p ∈ polyOrders, 0 < σpoly p.1 p.2) :
    ∃ E : ℕ, ∀ J (Cjet : ℕ → ℝ), ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ChartReady D → D.order = J →
      D.IsLocal φ A F σpoly Bpoly d Cjet → D.upper = C →
      (∀ V, MatrixInSpectralInterval c C (D.chart.precision V)) →
      ∀ e x α (p : Config (JointSite D) n), LiftCoherentPair D e (p ∘ Sum.inl) (p ∘ Sum.inr) →
        LiftFlatScore.JetAt r (ambientUncut D e x α) (ambientConfig p) (K * D.strength^E) := by
  obtain ⟨E, hE⟩ := velocity_jets n L r hn hL φ A F σpoly Bpoly d c C hc hcC hσ
  obtain ⟨A₁, hA₁, ha⟩ := ambientCoords_jets n r
  obtain ⟨B, hB, hcol⟩ := ambientColumn_jets n r
  obtain ⟨P, hP, hpred⟩ := prediction_row_bound A F L
  refine ⟨E+r, fun J Cjet => ?_⟩
  obtain ⟨V, T, hV, hT, hvel⟩ := hE J Cjet
  let W := r.factorial * V * A₁^r
  let H := (n:ℝ) * (2^r * B * W)
  refine ⟨P+H, T, by positivity, hT, ?_⟩
  intro D hb hr hJ hl hupper hspec e x α p hp
  have hb' := hr.hb
  have hbpos := hr.positive
  have hanti j := (hp.1 j).1.le
  have hcoords := ha L D hr e p hanti
  have h := hcoords.comp (hvel D hb hr hJ hl hupper hspec e α
    (ambientCoords D e (ambientConfig p)) (output_norm D e p hr hp.1))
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
  obtain ⟨hu, hv⟩ := coherent_physical_small D e p hr hp
  have hcol' j := hcol L D e x j p (by rw [real_inner_comm]; exact hanti _)
    (hu _) (hv _)
  have hsum := (LiftFlatScore.JetAt.sum Finset.univ fun j _ =>
    (hcol' j).mul (coordinate_jet hjet (x.1,j))).smul (spinNoise D.strength)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcorr : LiftFlatScore.JetAt r
      (fun u => spinNoise D.strength * ∑ j : Fin n,
        ambientColumn D e x j u * commonVelocity D e α (ambientCoords D e u) (x.1,j))
        (ambientConfig p) (H * D.strength^(E+r)) := by
    refine hsum.mono ?_
    calc
      _ ≤ 1 * ((n:ℝ)*(2^r*B*(W*D.strength^(E+r)))) :=
        mul_le_mul_of_nonneg_right (noise_le_one D hr) (by positivity)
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

end

end SigmaModel.LiftUncutSmoothProof
