module

public import SigmaModel.Proofs.Exp.FarPrediction.MeanComparison

/-! Quantitative linear cancellation of the finite window mean (L1390–L1395). -/

public section

namespace SigmaModel.FarPrediction

open LiftFlatProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {I J : Type} [DecidableEq I] {z : E}

omit [DecidableEq I] in
private theorem proj_mean_nonzero (S : Finset I) (C : I → ℝ)
    (p : I → E → Sph n) (e : E → Sph n) (f : I → E → Amb n)
    {A B D K : ℝ}
    (he : PointJets 8 z A (fun v => (e v : Amb n)))
    (hp : ∀ i ∈ S, C i ≠ 0 → PointJets 8 z A (fun v => (p i v : Amb n)))
    (hd : ∀ i ∈ S, C i ≠ 0 → PointJets 8 z D (fun v => (p i v : Amb n) - e v))
    (hf : ∀ i ∈ S, C i ≠ 0 → PointJets 8 z B (f i))
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : ∑ i ∈ S, |C i| ≤ K) :
    PointJets 8 z ((1 + 65536 * A ^ 2) * (K * (131072 * A * B * D)))
      (fun v => tang (e v : Amb n) (∑ i ∈ S, C i • tang (p i v : Amb n) (f i v)) -
        tang (e v : Amb n) (∑ i ∈ S, C i • f i v)) := by
  classical
  let S' := S.filter fun i => C i ≠ 0
  have heq (w : I → Amb n) : ∑ i ∈ S, C i • w i = ∑ i ∈ S', C i • w i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hn
    have hzero : C i = 0 := by by_contra hh; exact hn (Finset.mem_filter.mpr ⟨hi, hh⟩)
    simp [hzero]
  have hK' := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun i => C i ≠ 0) S)
    (fun i _ _ => abs_nonneg (C i))).trans hK
  simp_rw [heq]
  exact projection_mean_error S' C p e f he
    (fun i hi => hp i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun i hi => hd i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    (fun i hi => hf i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
    hB hD hK'

/-- The finite Gaussian mean is the tangent part of the linear prediction change, up to
a quadratic projection error, the affine source error, and the covariance defect. -/
theorem window_mean_error (S : Finset I) (R : Finset J) (A d : I → I → ℝ)
    (D : J → I → ℝ) (r : ℝ) {x : I} (hx : x ∈ S) (hA : ∀ x y, A x y = A y x)
    (p : I → E → Sph n) (F : J → E → Amb n) (w : I → E → Amb n)
    {U B δ K H ε η : ℝ}
    (_hU : 0 ≤ U) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hε : 0 ≤ ε) (_hη : 0 ≤ η)
    (hp : ∀ y ∈ S, PointJets 8 z U (fun v => (p y v : Amb n)))
    (hd : ∀ y ∈ S, windowCov A d S r 0 x y ≠ 0 →
      PointJets 8 z δ (fun v => (p y v : Amb n) - p x v))
    (hw : ∀ y ∈ S, PointJets 8 z B (w y))
    (hC : ∑ y ∈ S, |windowCov A d S r 0 x y| ≤ K)
    (hdef : ∑ y ∈ S, |windowDefect A d S r 0 y x| ≤ η)
    (hDr : ∀ h ∈ R, ∑ y ∈ S, |D h y| ≤ H)
    (hDc : ∀ y ∈ S, ∑ h ∈ R, |D h y| ≤ H)
    (hGram : ∀ y ∈ S, windowCov A d S r 0 x y ≠ 0 →
      ∀ j ∈ S, (∑ h ∈ R, D h y * D h j) = A y j)
    (hF : ∀ y ∈ S, windowCov A d S r 0 x y ≠ 0 →
      ∀ h ∈ R, D h y ≠ 0 →
      PointJets 8 z ε (fun v => F h v - ∑ j ∈ S, D h j • w j v)) :
    PointJets 8 z ((1 + 65536 * U ^ 2) *
      (K * (131072 * U * (H * (H * B + ε)) * δ) + K * (H * ε) + η * B))
      (fun v => -tang (p x v : Amb n) (∑ y ∈ S, windowCov A d S r 0 x y •
        tang (p y v : Amb n) (∑ h ∈ R, D h y • F h v)) +
        tang (p x v : Amb n) (w x v)) := by
  classical
  let C := windowCov A d S r 0 x
  let g (y : I) (v : E) := ∑ h ∈ R, D h y • F h v
  let Dw (h : J) (v : E) := ∑ j ∈ S, D h j • w j v
  let g' (y : I) (v : E) := ∑ h ∈ R, D h y • Dw h v
  have hg (y : I) (hy : y ∈ S) (hCy : C y ≠ 0) :
      PointJets 8 z (H * (H * B + ε)) (g y) := by
    apply jet_weighted_nonzero R _ _ (by positivity) _ (hDc y hy)
    intro h hh hD
    have h₁ : PointJets 8 z (H * B) (Dw h) :=
      jet_weighted S _ _ hB hw (hDr h hh)
    have h₂ := hF y hy hCy h hh hD
    have h₃ := h₁.add h₂
    have he : (fun v => Dw h v + (F h v - ∑ j ∈ S, D h j • w j v)) = F h := by
      funext v
      dsimp [Dw]
      abel
    rw [he] at h₃
    exact h₃
  let e := p x
  let a (v : E) := tang (e v : Amb n) (∑ y ∈ S, C y • tang (p y v : Amb n) (g y v))
  let b (v : E) := tang (e v : Amb n) (∑ y ∈ S, C y • g y v)
  let c (v : E) := tang (e v : Amb n) (∑ y ∈ S, C y • g' y v)
  have h₁ := proj_mean_nonzero S C p e g (hp x hx) (fun i hi _ => hp i hi)
    hd hg (by positivity) hδ hC
  have h₂' := affine_source_error S R D C F w hK hH hε hC hDc hF
  have h₂ := jet_tang (hp x hx) h₂'
  have he₂ : (fun v => tang (e v : Amb n) ((∑ y ∈ S, C y • ∑ h ∈ R, D h y • F h v) -
      (∑ y ∈ S, C y • ∑ h ∈ R, D h y • ∑ j ∈ S, D h j • w j v))) =
        fun v => b v - c v := by
    funext v
    simp only [b, c, g, g', Dw, tang, inner_sub_right, sub_smul]
    abel
  rw [he₂] at h₂
  let err (v : E) := ∑ y ∈ S, windowDefect A d S r 0 y x • w y v
  have h₃ := jet_tang (hp x hx) (jet_weighted S _ _ hB hw hdef)
  have he₃ : (fun v => tang (e v : Amb n) (err v)) = fun v => c v - tang (e v : Amb n) (w x v) := by
    funext v
    have hw' := window_selected A d S R D r hA hx hGram (fun y => w y v)
    dsimp [c, g', Dw, C] at *
    rw [hw']
    simp only [err, tang, inner_add_right, add_smul]
    abel
  change PointJets 8 z ((1 + 65536 * U ^ 2) * (η * B)) (fun v => tang (e v : Amb n) (err v)) at h₃
  rw [he₃] at h₃
  have h := ((h₁.add h₂).add h₃).smul (-1)
  have heq : (fun v => (-1 : ℝ) • ((a v - b v) + (b v - c v) +
      (c v - tang (e v : Amb n) (w x v)))) =
      fun v => -a v + tang (e v : Amb n) (w x v) := by
    funext v
    simp only [neg_smul, one_smul]
    abel
  change PointJets 8 z _ (fun v => (-1 : ℝ) • ((a v - b v) + (b v - c v) +
    (c v - tang (e v : Amb n) (w x v)))) at h
  rw [heq] at h
  exact h.weaken (by rw [abs_neg, abs_one, one_mul]; ring_nf; exact le_rfl)

end SigmaModel.FarPrediction
