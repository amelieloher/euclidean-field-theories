module

public import SigmaModel.Proofs.Lift.GaussianCompare.Average

/-!
# LiftGaussianCompare and LiftGaussianVectorCompare

L3958–L3967 and L4478. Use a common Gaussian sample, estimate the parameter-jet
difference before integration, and use the same bound for each term of the wedge.
-/

public section

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace SigmaModel

noncomputable section

open LiftGaussianCompareAnalysis

private theorem compareScaled (c C B : ℝ) (D d r : ℕ) (u v : ℝ)
    (hc : 0 < c) (hcC : c ≤ C) (hB : 0 < B) :
    ∃ K : ℝ, ∃ E : ℕ, 0 < K ∧
    ∀ {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [Nonempty I]
      (s η : ℝ), 1 < s → 0 ≤ η → (Fintype.card I : ℝ) ≤ B * s ^ D →
      ∀ (P Q : (Y → ℝ) → Matrix I I ℝ) (m m' : (Y → ℝ) → I → ℝ)
        (f : ChartParams I Y → ℝ) (ω : ℝ → ℝ),
      let W := {w : Y → ℝ | ‖w‖ ≤ s ^ v}
      let U := {p : ChartParams I Y | p.1 ∈ W ∧ ‖p.2‖ ≤ s ^ u}
      (∀ w ∈ W, Bg.MatrixInSpectralInterval c C (P w) ∧
        Bg.MatrixInSpectralInterval c C (Q w)) →
      ContDiff ℝ r P → ContDiff ℝ r Q → ContDiff ℝ r m → ContDiff ℝ r m' →
      LiftJetLe r W (B * s ^ d) P → LiftJetLe r W (B * s ^ d) Q →
      LiftJetLe r W (B * s ^ d) m → LiftJetLe r W (B * s ^ d) m' →
      LiftJetLe r W (η * B * s ^ d) (P - Q) →
      LiftJetLe r W (η * B * s ^ d) (m - m') →
      ContDiff ℝ (r + 1 : ℕ) f →
      (∀ k ≤ r + 1, ∀ w ∈ W, ∀ z,
        ‖iteratedFDeriv ℝ k f (w, z)‖ ≤ B * s ^ d * (1 + ‖z‖) ^ d) →
      Measurable ω → (∀ θ, ‖ω θ‖ ≤ 1) →
      ∀ i, let F := fun p : ChartParams I Y =>
        weightedAngle ω (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i -
        weightedAngle ω (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i
      ContDiffOn ℝ r F U ∧ ∀ p ∈ U, ∀ j ≤ r,
        ‖iteratedFDerivWithin ℝ j F U p‖ ≤ K * η * s ^ E := by
  obtain ⟨K, e, q, hK, h⟩ := compareWeighted hc hcC r d
  let J := (1 + B) ^ 3
  let t := 2 * D + d + ⌈u⌉₊ + ⌈v⌉₊
  refine ⟨K * J ^ e * (1 + B) ^ q, t * e + D * q, by dsimp [J]; positivity, ?_⟩
  intro I Y _ _ _ _ s η hs hη hN P Q m m' f ω W U hspec hP hQ hm hm'
    hp hq hmp hm'p hpq hmm' hf hfg hω hω' i F
  have hs₀ := zero_lt_one.trans hs
  let T := J * s ^ t
  have hJ : 1 ≤ J := one_le_pow₀ (by linarith)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hs.le)
  have hav : 0 < s ^ v := Real.rpow_pos_of_pos hs₀ _
  have hau : 0 < s ^ u := Real.rpow_pos_of_pos hs₀ _
  have hradius (x : ℝ) (hx : ⌈x⌉₊ ≤ t) : s ^ x ≤ T := by
    have ht : x ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hx)
    calc
      _ ≤ s ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le hs.le ht
      _ = s ^ t := Real.rpow_natCast _ _
      _ ≤ T := le_mul_of_one_le_left (pow_nonneg hs₀.le _) hJ
  have hD : (Fintype.card I : ℝ) ^ 2 * (B * s ^ d) ≤ T := by
    calc
      _ ≤ (B * s ^ D) ^ 2 * (B * s ^ d) := by gcongr
      _ = B ^ 3 * s ^ (2 * D + d) := by rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ T := by
        have h₁ : B ^ 3 ≤ J := pow_le_pow_left₀ hB.le (by linarith) _
        have h₂ : s ^ (2 * D + d) ≤ s ^ t := pow_le_pow_right₀ hs.le (by dsimp [t]; omega)
        exact mul_le_mul h₁ h₂ (by positivity) (by dsimp [J]; positivity)
  have hB' : B * s ^ d ≤ T := by
    have hd : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
    exact (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd)).trans hD
  have hmat (A : (Y → ℝ) → Matrix I I ℝ) (hA : ContDiff ℝ r A)
      (δ : ℝ) (hδ : 0 ≤ δ) (hAt : LiftJetLe r W (δ * (B * s ^ d)) A) (w : Y → ℝ)
      (hw : w ∈ W) : JetAt r (matrixOperator ∘ A) w (δ * T) := by
    have hjet : JetAt r (fun w => (A w : I → I → ℝ)) w (δ * (B * s ^ d)) :=
      ⟨hA.contDiffAt, fun j hj => hAt.2 j hj w hw⟩
    refine (hjet.linearLeft matrixOperator).mono ?_
    calc
      _ ≤ (Fintype.card I : ℝ) ^ 2 * (δ * (B * s ^ d)) := by
        exact mul_le_mul_of_nonneg_right matrixOperator_norm_le (by positivity)
      _ = δ * ((Fintype.card I : ℝ) ^ 2 * (B * s ^ d)) := by ring
      _ ≤ δ * T := mul_le_mul_of_nonneg_left hD hδ
  have hWC : W = Metric.closedBall 0 (s ^ v) := by
    ext w
    exact mem_closedBall_zero_iff.symm
  have hUC : U = Metric.closedBall 0 (s ^ v) ×ˢ Metric.closedBall 0 (s ^ u) := by
    ext x
    simp [U, W]
  have hjets (w : Y → ℝ) (hw : w ∈ Metric.closedBall 0 (s ^ v)) :
      JetAt r (matrixOperator ∘ P) w T ∧ JetAt r (matrixOperator ∘ Q) w T ∧
      JetAt r m w T ∧ JetAt r m' w T ∧
      JetAt r (matrixOperator ∘ (P - Q)) w (η * T) ∧ JetAt r (m - m') w (η * T) := by
    have hw' : w ∈ W := hWC.symm ▸ hw
    have h₁ : JetAt r (matrixOperator ∘ P) w T := by
      simpa only [one_mul] using hmat P hP 1 zero_le_one (by simpa only [one_mul] using hp) w hw'
    have h₂ : JetAt r (matrixOperator ∘ Q) w T := by
      simpa only [one_mul] using hmat Q hQ 1 zero_le_one (by simpa only [one_mul] using hq) w hw'
    refine ⟨h₁, h₂, ⟨hm.contDiffAt, fun j hj => (hmp.2 j hj w hw').trans hB'⟩,
      ⟨hm'.contDiffAt, fun j hj => (hm'p.2 j hj w hw').trans hB'⟩, ?_, ?_⟩
    · exact hmat (P - Q) (hP.sub hQ) η hη (by simpa only [mul_assoc] using hpq) w hw'
    · exact ⟨(hm.sub hm').contDiffAt,
        fun j hj => (hmm'.2 j hj w hw').trans (by rw [mul_assoc]; gcongr)⟩
  have hin := h (s ^ v) (s ^ u) T η P Q m m' f ω hav hau
    (hradius v (by dsimp [t]; omega)) (hradius u (by dsimp [t]; omega))
    hT hη (hWC ▸ hspec) hP hQ hm hm' hjets hf
    (fun w hw z j hj => (hfg j hj w (hWC.symm ▸ hw) z).trans (by gcongr))
    hω hω' i
  rw [← hUC] at hin
  refine ⟨hin.1, fun p hp j hj => (hin.2 p hp j hj).trans ?_⟩
  have hN' : 1 + (Fintype.card I : ℝ) ≤ (1 + B) * s ^ D := by
    have hsD : 1 ≤ s ^ D := one_le_pow₀ hs.le
    nlinarith
  calc
    _ ≤ K * η * T ^ e * ((1 + B) * s ^ D) ^ q := by gcongr
    _ = _ := by dsimp [T]; simp only [mul_pow, ← pow_mul, pow_add]; ring

private theorem compareBox {I Y : Type} [Fintype I] [Fintype Y] {s u v : ℝ} (hs : 0 < s) :
    let U := {p : ChartParams I Y | ‖p.1‖ ≤ s ^ v ∧ ‖p.2‖ ≤ s ^ u}
    IsClosed U ∧ Convex ℝ U ∧ (interior U).Nonempty := by
  have hU : {p : ChartParams I Y | ‖p.1‖ ≤ s ^ v ∧ ‖p.2‖ ≤ s ^ u} =
      Metric.closedBall 0 (s ^ v) ×ˢ Metric.closedBall 0 (s ^ u) := by
    ext p
    simp
  dsimp only
  rw [hU]
  refine ⟨(Metric.isClosed_closedBall (x := (0 : Y → ℝ)) (ε := s ^ v)).prod
      (Metric.isClosed_closedBall (x := (0 : I → ℝ)) (ε := s ^ u)),
    (convex_closedBall (0 : Y → ℝ) (s ^ v)).prod
      (convex_closedBall (0 : I → ℝ) (s ^ u)), ?_⟩
  rw [interior_prod_eq]
  refine ⟨(0, 0), ?_, ?_⟩
  · apply interior_mono (Metric.ball_subset_closedBall (x := (0 : Y → ℝ)) (ε := s ^ v))
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (Real.rpow_pos_of_pos hs v)
  · apply interior_mono (Metric.ball_subset_closedBall (x := (0 : I → ℝ)) (ε := s ^ u))
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (Real.rpow_pos_of_pos hs u)

private theorem liftGaussianCompare_main : LiftGaussianCompare.Stmt := by
  intro c C B D d r u v hc hcC hB _ _
  obtain ⟨K, e, hK, h⟩ := compareScaled c C B D d r u v hc hcC hB
  refine ⟨K, e, hK, ?_⟩
  intro I Y _ _ _ s η hs hη hN P Q m m' f W U hspec hP hQ hm hm' hp hq hmp hm'p hpq hmm' hf hfg i
  have hi : Nonempty I := ⟨i⟩
  have hF := h s η hs hη hN P Q m m' f (fun _ => 1) hspec
    (hP.of_le (by simp)) (hQ.of_le (by simp)) (hm.of_le (by simp)) (hm'.of_le (by simp))
    hp hq hmp hm'p hpq hmm' (hf.of_le (by simp)) hfg measurable_const (by simp) i
  obtain ⟨hclosed, hconv, hne⟩ :=
    compareBox (I := I) (Y := Y) (u := u) (v := v) (zero_lt_one.trans hs)
  refine ⟨?_, fun j hj p hp => ?_⟩
  · dsimp only [U, W]
    simpa [weightedAngle, Bg.gaussianG0] using hF.1
  · have hb := (norm_iteratedFDeriv_le_within hclosed hconv hne hF.1 hp hj).trans
      (hF.2 p hp j hj)
    simpa [weightedAngle, Bg.gaussianG0] using hb

theorem LiftGaussianCompare.proof : LiftGaussianCompare.Stmt :=
  liftGaussianCompare_main


private theorem liftGaussianVectorCompare_main : LiftGaussianVectorCompare.Stmt := by
  intro c C B D d r u v hc hcC hB _ _
  obtain ⟨K, e, hK, h⟩ := compareScaled c C B D d r u v hc hcC hB
  refine ⟨2 * K, e, by positivity, ?_⟩
  intro I Y _ _ _ s η hs hη hN P Q m m' f W U hspec hP hQ hm hm' hp hq hmp hm'p hpq hmm' hf hfg i j
  have hi : Nonempty I := ⟨i⟩
  have hfc (l : I) : ContDiff ℝ (r + 1 : ℕ) (fun p => f p l) :=
    (ContinuousLinearMap.proj l).contDiff.comp (hf.of_le (by simp))
  have hω (θ : ℝ) : ‖Real.cos θ‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one θ
  have hA :=
    h s η hs hη hN P Q m m' (fun p => f p j) Real.cos hspec
      (hP.of_le (by simp)) (hQ.of_le (by simp)) (hm.of_le (by simp)) (hm'.of_le (by simp))
      hp hq hmp hm'p hpq hmm' (hfc j) (fun k hk => hfg j k hk) Real.continuous_cos.measurable hω i
  have hB' :=
    h s η hs hη hN P Q m m' (fun p => f p i) Real.cos hspec
      (hP.of_le (by simp)) (hQ.of_le (by simp)) (hm.of_le (by simp)) (hm'.of_le (by simp))
      hp hq hmp hm'p hpq hmm' (hfc i) (fun k hk => hfg i k hk) Real.continuous_cos.measurable hω j
  let A := fun p : ChartParams I Y =>
    weightedAngle Real.cos (P p.1) (m p.1) (fun z => f (p.1, z) j) p.2 i -
    weightedAngle Real.cos (Q p.1) (m' p.1) (fun z => f (p.1, z) j) p.2 i
  let G := fun p : ChartParams I Y =>
    weightedAngle Real.cos (P p.1) (m p.1) (fun z => f (p.1, z) i) p.2 j -
    weightedAngle Real.cos (Q p.1) (m' p.1) (fun z => f (p.1, z) i) p.2 j
  let F := fun p : ChartParams I Y =>
    Bg.gaussianG1 (P p.1) (m p.1) (fun z => f (p.1, z)) p.2 i j -
    Bg.gaussianG1 (Q p.1) (m' p.1) (fun z => f (p.1, z)) p.2 i j
  have heq : EqOn F (fun p => A p - G p) U := by
    intro p hp
    let T := max (max 1 (B * s ^ d)) (max ‖p‖ (max ‖m p.1‖ ‖m' p.1‖))
    have hT : 1 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have hTp : ‖p‖ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    have hTm : ‖m p.1‖ ≤ T :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hTm' : ‖m' p.1‖ ≤ T :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hbound (l : I) (z : I → ℝ) : ‖f (p.1, z) l‖ ≤ T * (1 + ‖z‖) ^ d := by
      have h0 := hfg l 0 (Nat.zero_le _) p.1 hp.1 z
      rw [norm_iteratedFDeriv_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
    obtain ⟨h₁, h₂⟩ := hspec p.1 hp.1
    dsimp only [F, A, G]
    rw [wedge_eq_weightedAngles hc hcC h₁ _ _ f i j d T hT hTm hTp hf.continuous hbound,
      wedge_eq_weightedAngles hc hcC h₂ _ _ f i j d T hT hTm' hTp hf.continuous hbound]
    ring
  obtain ⟨hclosed, hconv, hne⟩ :=
    compareBox (I := I) (Y := Y) (u := u) (v := v) (zero_lt_one.trans hs)
  have hdA : ContDiffOn ℝ r A U := hA.1
  have hdG : ContDiffOn ℝ r G U := hB'.1
  have hF : ContDiffOn ℝ r F U := (hdA.sub hdG).congr heq
  refine ⟨hF, fun k hk p hp => (norm_iteratedFDeriv_le_within hclosed hconv hne hF hp hk).trans ?_⟩
  change ‖iteratedFDerivWithin ℝ k F U p‖ ≤ _
  rw [iteratedFDerivWithin_congr heq hp]
  change ‖iteratedFDerivWithin ℝ k (A - G) U p‖ ≤ _
  rw [iteratedFDerivWithin_sub_apply
      ((hdA p hp).of_le (by exact_mod_cast hk)) ((hdG p hp).of_le (by exact_mod_cast hk))
      (uniqueDiffOn_convex hconv hne) hp]
  calc
    _ ≤ ‖iteratedFDerivWithin ℝ k A U p‖ + ‖iteratedFDerivWithin ℝ k G U p‖ := norm_sub_le _ _
    _ ≤ K * η * s ^ e + K * η * s ^ e := add_le_add (hA.2 p hp k hk) (hB'.2 p hp k hk)
    _ = _ := by ring

theorem LiftGaussianVectorCompare.proof : LiftGaussianVectorCompare.Stmt :=
  liftGaussianVectorCompare_main

end

end SigmaModel




