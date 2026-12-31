module

public import SigmaModel.Proofs.Tools.EdgeSide.Residual
public import SigmaModel.Proofs.Tools.EdgeSide.Stream

/-! Fixed-side stream comparison and uniform stream estimates, L970–L973 and L6804. -/

public section

namespace SigmaModel.Tools.EdgeSide

open ObsEdgeMap

/-- At fixed side, the stream functions differ by a Lipschitz exponential majorant. -/
theorem stream_diff (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a : ℝ, 0 < a ∧ ∃ ℓ₀ : ℕ, ∀ ℓ : ℕ, ℓ₀ ≤ ℓ → ∃ M : ℝ, 0 < M ∧
      ∀ (H₁ H₂ : Input A F c B) (t : ℝ), H₁.g = H₂.g → H₁.g.side = ℓ →
        FormDistLe H₁.κ H₂.κ F.rate t → H₁.β.DistLe H₂.β c t →
        H₁.β'.DistLe H₂.β' c t → ∀ x Y,
        |H₁.Γ x Y-H₂.Γ x Y| ≤ M*t*Real.exp (-a*(H₁.g.centreDist x Y/H₁.g.side)) := by
  obtain ⟨a,ha,L,hR⟩ := residual_diff A F c B hc hB
  refine ⟨a/2,half_pos ha,L,?_⟩
  intro ℓ hℓ
  obtain ⟨M,hM,hb⟩ := hR ℓ hℓ
  refine ⟨1+M*ℓ*(1+2/a)*Real.exp (a/2),by positivity,?_⟩
  intro H₁ H₂ t hg hside hd hdβ hdβ' x Y
  have ht : 0 ≤ t := by simpa using hd ∅
  have h := stream_diff_of_residual hc.le ha hM.le ht (hb H₁ H₂ t hg hside hd hdβ hdβ') x Y
  rw [hside] at h
  exact h.trans (by
    rw [hside]
    gcongr
    linarith)

/-- Uniform stream and prediction entry estimates on sufficiently large grids. -/
theorem uniform_pred_stream (A : ℕ → ℝ) (F : FormClass) (c B : ℝ) (hc : 0 < c) (hB : 0 < B) :
    ∃ a P G : ℝ, 0 < a ∧ 0 < P ∧ 0 < G ∧ ∃ ℓ₀ : ℕ,
      ∀ H : Input A F c B, ℓ₀ ≤ H.g.side →
        (∀ x Y, |H.g.pred H.C x Y| ≤ P*Real.exp (-a*(H.g.centreDist x Y/H.g.side))) ∧
        (∀ x Y, |H.Γ x Y| ≤ G*Real.exp (-a*(H.g.centreDist x Y/H.g.side))) := by
  obtain ⟨a,P,L,ha,hP,hpred⟩ := Prediction.proof A F
  let r := min c a
  have hr : 0 < r := lt_min hc ha
  have hrc : r ≤ c := min_le_left _ _
  have hra : r ≤ a := min_le_right _ _
  obtain ⟨M,hM,hR⟩ := residual_uniform A F hr.le hrc hB hP
  refine ⟨r/2,P,M*(1+2/r)*Real.exp (r/2),half_pos hr,hP,by positivity,L,?_⟩
  intro H hL
  have hp (ds : List (Fin 2)) (hds : ds.length ≤ 3) (x Y : Lattice) :
      |latticeDiff ds (fun z => H.g.pred H.C z Y) x| ≤
        P/(H.g.side : ℝ)^ds.length*Real.exp (-r*(H.g.centreDist x Y/H.g.side)) := by
    have h := pointwise_of_kernelLe ((hpred H.g H.grid hL H.κ H.C H.form H.cov).1 ds hds) x Y
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hra)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) (by positivity))
  constructor
  · intro x Y
    have h := hp [] (by simp) x Y
    simp only [latticeDiff,List.length_nil,pow_zero,div_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (show -r ≤ -(r/2) by linarith)
        (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)))) hP.le)
  · intro x Y
    have h (x : Lattice) (i : Fin 2) (Y : Lattice) :
        |H.residual (x,i) Y| ≤ M/H.g.side*Real.exp (-r*(H.g.centreDist x Y/H.g.side)) := by
      simpa only [latticeDiff,List.length_nil,zero_add,pow_one] using hR H hp [] (by simp) x i Y
    exact (H.Γ_spec hc.le hr hM.le h Y).2.2 x

end SigmaModel.Tools.EdgeSide
