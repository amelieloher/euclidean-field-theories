module

public import SigmaModel.Proofs.Lift.InverseSource.Approximation
public import SigmaModel.Proofs.Lift.InverseSource.SourceBudgets
public import SigmaModel.Proofs.Lift.InverseSource.AngleSetup
public import SigmaModel.Proofs.Lift.InverseSource.PolynomialCompare

/-! L4036–L4042. Combine the local source remainder, positive contraction
terms and flat Gaussian comparison with an exponent independent of J. -/

public section

namespace SigmaModel.LiftInverseSource

open Bg LiftFlatScore Set Metric Filter Tools
open scoped Matrix Matrix.Norms.Elementwise Topology

noncomputable section

variable {n L : ℕ} [NeZero L]

private theorem box_eq (D : LiftStepData n L) :
    D.commonBox 55 = outputBox D ×ˢ
      closedBall (0 : D.InputCoord → ℝ) (Real.log D.strength ^ 55) := by
  ext p
  rw [mem_prod, outputBox_mem, mem_closedBall_zero_iff]
  change (‖p.1‖ ≤ Real.log D.strength ^ 45 ∧ ‖p.2‖ ≤ Real.log D.strength ^ (55 : ℝ)) ↔ _
  rw [show (55 : ℝ) = (↑(55 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem closed_box_geometry (D : LiftStepData n L)
    (hs : 0 < Real.log D.strength) :
    IsClosed (D.commonBox 55) ∧ Convex ℝ (D.commonBox 55) ∧
      (interior (D.commonBox 55)).Nonempty ∧
      D.commonBox 55 ⊆ outputBox D ×ˢ Set.univ := by
  rw [box_eq]
  refine ⟨isClosed_closedBall.prod isClosed_closedBall,
    (convex_closedBall _ _).prod (convex_closedBall _ _), ?_,
    prod_mono_right (subset_univ _)⟩
  rw [interior_prod_eq]
  obtain ⟨w, hw⟩ := outputBox_interior_nonempty D hs
  exact ⟨(w, 0), hw, interior_mono ball_subset_closedBall
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self (pow_pos hs _))⟩

private theorem jet_at_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {S : Set E} {r : ℕ} {K : ℝ} (h : LiftJetLe r S K f)
    {p : E} (hp : p ∈ interior S) : JetAt r f p K :=
  ⟨(h.1 p (interior_subset hp)).contDiffAt (mem_interior_iff_mem_nhds.mp hp),
    fun j hj => h.2 j hj p (interior_subset hp)⟩

/-- Data from the scalar source expansion, including the global polynomial-strength
jet bound and the exact frozen Gaussian polynomial identities. -/
structure SourceApproximation (D : LiftStepData n L) (e : Sph n)
    (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
    (C B Kₛ K₉ : ℝ) (esrc Eglob : ℕ)
    (f₀ f₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
    (q₀ q₁ : D.InputCoord → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ) : Prop where
  degree₀ : f₀.totalDegree ≤ 2
  degree₁ : f₁.totalDegree ≤ 3
  norm₀ : liftPolyNorm (fun _ => 1) f₀ ≤ B
  norm₁ : liftPolyNorm (fun _ => 1) f₁ ≤ B
  global : ∀ p : D.CommonCoords, p.1 ∈ outputBox D →
    JetAt 2 (commonSource D e α) p (K₉ * D.strength ^ Eglob)
  remainder : LiftJetLe 2 (D.commonBox 58) (Kₛ * D.strength⁻¹ * Real.log D.strength ^ esrc)
    (fun p => commonSource D e α p - D.evalCommon f₀ p - spinNoise D.strength * D.evalCommon f₁ p)
  slice : ∀ w ∈ outputBox D, HasPolynomialJets (fun z => commonSource D e α (w,z))
  flat₀ : ∀ p : D.CommonCoords, ∀ i,
    gaussianG0 (flatCovariance D e C) (flatMean D e C p.1)
      (fun z => D.evalCommon f₀ (p.1,z)) p.2 i = D.evalCommon (q₀ i) p
  flat₁ : ∀ p : D.CommonCoords, ∀ i,
    gaussianG0 (flatCovariance D e C) (flatMean D e C p.1)
      (fun z => D.evalCommon f₁ (p.1,z)) p.2 i = D.evalCommon (q₁ i) p

/-- Uniform error of the common-frame inverse with its two frozen polynomial parts. -/
theorem common_inverse_approximation (c C A B : ℝ)
    (d escore esrc Eglob : ℕ) (hc : 0 < c) (hcC : c ≤ C) (hA : 1 ≤ A) (hB : 0 < B) :
    ∃ e₀ : ℕ, ∀ (J : ℕ) (Kscore Kₛ K₉ : ℝ), 0 < Kscore → 0 < Kₛ → 0 < K₉ →
      ∃ K b₀ : ℝ, 0 < K ∧ Real.exp 1 < b₀ ∧
      ∀ (D : LiftStepData n L), b₀ ≤ D.strength → ∀ (e : Sph n)
        (α : LiftLabel ((liftAux L D.strength).Grp 1) n)
        (f₀ f₁ : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
        (q₀ q₁ : D.InputCoord → MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ),
        CommonGaussianBudget D e c C A d →
        SourceApproximation D e α C B Kₛ K₉ esrc Eglob f₀ f₁ q₀ q₁ →
        (∀ i, LiftJetLe 2 (outputBox D ×ˢ Set.univ)
          (Kscore * D.strength⁻¹ * Real.log D.strength ^ escore)
          (fun p => coordDeriv i (fun z => commonPerturbation D e (p.1,z)) p.2)) →
        ∀ i, LiftJetLe 2 (D.commonBox 55) (K * D.strength⁻¹ * Real.log D.strength ^ e₀)
          (fun p => liftInverseScalar (commonCovariance D e C p.1) (commonMean D e C p.1)
            (fun z => commonPerturbation D e (p.1,z)) (fun z => commonSource D e α (p.1,z))
            J p.2 i - D.evalCommon (q₀ i) p - spinNoise D.strength * D.evalCommon (q₁ i) p) := by
  obtain ⟨Ka, ea, hKa, hangle⟩ := common_angle_bounds (n := n) (L := L) c C A d hc hcC hA
  obtain ⟨Kc, ec, hKc, hcomp⟩ := common_polynomial_compare (n := n) (L := L)
    c C A B d hc hcC hA hB
  let qe := 80 + escore + ea
  let ve := max esrc 309
  let ee := ea + esrc + qe + ve
  refine ⟨ee + ec, fun J Kscore Kₛ K₉ hKs hKₛ hK₉ => ?_⟩
  let Qc := 4 * A * Kscore * Ka
  let Kf := K₉ + Kₛ + 2 * (3 : ℝ) ^ 2 * 2 ^ 6 * B * 8
  let M := 1 + Ka + Qc + Kf + Kₛ
  let K := 2 * M ^ 2 + J * (J + 2) * M ^ 3 + 2 * Kc
  have hQc : 0 < Qc := by dsimp [Qc]; positivity
  have hKf : 0 < Kf := by dsimp [Kf]; positivity
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨b₁, hb₁, htail⟩ := window_tail_absorption (max Eglob 135) c⁻¹ (inv_pos.mpr hc)
  obtain ⟨b₂, hb₂, hroom⟩ := window_room J
  obtain ⟨b₃, hb₃, hcontract⟩ := contraction_threshold Qc qe hQc
  let b₀ := max b₁ (max b₂ (max b₃ (Real.exp (max 2 A))))
  refine ⟨K, b₀, hK, hb₁.trans_le (le_max_left _ _), ?_⟩
  intro D hb e α f₀ f₁ q₀ q₁ hdata hsource hscore i
  let s := Real.log D.strength
  let b := D.strength
  let g := spinNoise b
  let W := outputBox D
  let S := interior W
  let P := commonCovariance D e C
  let P₀ := fun _ : D.OutputCoord → ℝ => flatCovariance D e C
  let m := commonMean D e C
  let m₀ := flatMean D e C
  let R := fun w => gaussianSampleFactor c⁻¹ (P w)
  let f := commonSource D e α
  let F₀ := D.evalCommon f₀
  let F₁ := D.evalCommon f₁
  let U := D.commonBox 55
  let H := Kscore * b⁻¹ * s ^ escore
  let Q := Qc * b⁻¹ * s ^ qe
  let V := Kf * s ^ ve
  let T := Kₛ * b⁻¹ * s ^ esrc
  let Bf := Kf * b ^ max Eglob 135
  let ε := Real.exp (-(s ^ 55) ^ 2 / (4 * c⁻¹))
  have hb' : Real.exp (max 2 A) ≤ b :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hb))
  have hbpos : 0 < b := (Real.exp_pos _).trans_le hb'
  have hs' : max 2 A ≤ s := (Real.le_log_iff_exp_le hbpos).mpr hb'
  have hs : 1 < s := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hs')
  have hb₁' : 1 ≤ b := (Real.one_le_exp (by linarith : 0 ≤ s)).trans
    (Real.exp_log hbpos).le
  have hg₀ : 0 ≤ g := by dsimp [g, spinNoise]; positivity
  have hg : |g| ≤ 1 := by
    rw [abs_of_nonneg hg₀]
    have hsq : g ^ 2 = b⁻¹ := by
      dsimp [g, spinNoise]
      rw [inv_pow, Real.sq_sqrt hbpos.le]
    nlinarith [inv_le_one_of_one_le₀ hb₁']
  have hW (w : D.OutputCoord → ℝ) (hw : w ∈ W) : ‖w‖ ≤ s ^ 45 :=
    (outputBox_mem D w).mp hw
  have hN : Nonempty D.InputCoord := ⟨i⟩
  let _ := hN
  have ha := hangle D e hs.le ((le_max_right _ _).trans hs') hdata H (by positivity) hscore
  have hBf : 0 ≤ Bf := by dsimp [Bf]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ' : (Fintype.card D.InputCoord : ℝ) * (2 ^ (2 : ℕ) * H * (Ka * s ^ ea)) ≤ Q := by
    calc
      _ ≤ A * s ^ 80 * (2 ^ (2 : ℕ) * H * (Ka * s ^ ea)) := by gcongr; exact hdata.card
      _ = _ := by dsimp [H, Q, Qc, qe]; simp only [pow_add]; ring
  have hQ₁ : Q ≤ 1 := hcontract b ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hb)))
  have hroom' : s ^ 55 + (J + 1 : ℝ) * (3 * s ^ 55) ≤ s ^ 58 :=
    hroom b ((le_max_left _ _).trans ((le_max_right _ _).trans hb))
  have htail' : Bf * ε ≤ Kf * b⁻¹ := by
    dsimp [Bf, ε]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (htail b ((le_max_left _ _).trans hb)) hKf.le
  have hsrc := source_budgets D e α f₀ f₁ hsource.degree₀ hsource.degree₁
    hB.le hKₛ.le hK₉.le hsource.norm₀ hsource.norm₁ esrc Eglob hs.le hb₁' hg
    (fun p hp => hsource.global p ((outputBox_mem D p.1).mpr hp)) hsource.remainder
  have hcmp (F : MvPolynomial (D.InputCoord ⊕ D.OutputCoord) ℝ)
      (hd : F.totalDegree ≤ 3) (hF : liftPolyNorm (fun _ => 1) F ≤ B) :=
    hcomp D e s rfl hs (inv_nonneg.mpr hbpos.le) hdata.card hdata.small
      (fun w hw => by
        obtain ⟨hP, hP₀, _, hp, hp₀, hpd, hm, hm₀, hmd, _⟩ :=
          hdata.jets w ((outputBox_mem D w).mpr hw)
        exact ⟨hP, hP₀, hp, hp₀, hpd, hm, hm₀, hmd⟩) F hd hF i
  have hcmp₀ := hcmp f₀ (hsource.degree₀.trans (by decide)) hsource.norm₀
  have hcmp₁ := hcmp f₁ hsource.degree₁ hsource.norm₁
  have hUb : U = W ×ˢ closedBall (0 : D.InputCoord → ℝ) (s ^ 55) := box_eq D
  have hWcl : IsClosed W := isClosed_closedBall
  have hWconv : Convex ℝ W := convex_closedBall _ _
  have hWne := outputBox_interior_nonempty D (zero_lt_one.trans hs)
  obtain ⟨hUcl, hUconv, hUne, hUs⟩ := closed_box_geometry D (zero_lt_one.trans hs)
  have hsm := inverse_contDiffOn_closed W hWcl hWconv hWne (s ^ 45) (A * s ^ d) Bf
    (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hs.le)) hBf hW
    P m R (commonPerturbation D e) f (fun w hw => hdata.law hc hcC hw)
    (fun w hw => ((hdata.jets w hw).2.2.2.2.2.2.1).smooth.contDiffWithinAt)
    (fun w hw => ((hdata.jets w hw).2.2.2.2.2.2.2.2.2).smooth.contDiffWithinAt)
    (fun w hw => (hdata.jets w (interior_subset hw)).2.2.2.2.2.2.1)
    (fun w hw => (hdata.jets w (interior_subset hw)).2.2.2.2.2.2.2.2.2)
    (fun p hp => (hsource.global p hp.1).smooth.contDiffWithinAt)
    (fun w hw z => (hsrc (w,z) (hW w (interior_subset hw))).1)
    (fun j => (hscore j).1) ha J i
  refine jetLe_of_interior hUcl hUconv hUne
    (((hsm.mono hUs).sub ((jointPolynomial_smooth (q₀ i)).of_le (by simp)).contDiffOn).sub
      (((jointPolynomial_smooth (q₁ i)).of_le (by simp)).const_smul g).contDiffOn) ?_
  intro p hp
  have hp' : p ∈ S ×ˢ interior (closedBall (0 : D.InputCoord → ℝ) (s ^ 55)) := by
    rwa [← interior_prod_eq, ← hUb]
  have hz : ‖p.2‖ ≤ s ^ 55 := mem_closedBall_zero_iff.mp (interior_subset hp'.2)
  have hji := inverse_approximation_jet isOpen_interior P P₀ m m₀
    (commonPerturbation D e) f F₀ F₁ g hg
    (fun w hw => hdata.posDef hc hcC (interior_subset hw))
    (fun w hw => hsource.slice w (interior_subset hw))
    (fun w _ => cubic_slice_jets f₀ (hsource.degree₀.trans (by decide)) w)
    (fun w _ => cubic_slice_jets f₁ hsource.degree₁ w)
    ha (by positivity) hQ' hQ₁ hBf hV hT
    (fun p hp => (hsrc p (hW p.1 (interior_subset hp))).1)
    (fun p hp hz => ((hsrc p (hW p.1 (interior_subset hp))).2.2 hz).2)
    (fun p hp => (hsrc p (hW p.1 (interior_subset hp))).2.1)
    (fun p hp hz => ((hsrc p (hW p.1 (interior_subset hp))).2.2 hz).1)
    J hroom' p hp'.1 hz i (Kcmp := Kc * b⁻¹ * s ^ ec) ?_
  · refine (hji.congr (Eventually.of_forall fun y => by
      dsimp only [P₀, m₀, F₀, F₁]
      rw [hsource.flat₀, hsource.flat₁])).mono ?_
    have hBudget := inverse_budget_absorb ea qe ve esrc J hs.le hb₁' hM
      (show 0 ≤ Ka * s ^ ea by positivity) hQ hV hT hBf (Real.exp_nonneg _)
      (mul_le_mul_of_nonneg_right (show Ka ≤ M by dsimp [M]; linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show Qc ≤ M by dsimp [M]; linarith) (by positivity)) (by positivity))
      (mul_le_mul_of_nonneg_right (show Kf ≤ M by dsimp [M]; linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (show Kₛ ≤ M by dsimp [M]; linarith) (by positivity)) (by positivity))
      (htail'.trans (mul_le_mul_of_nonneg_right (show Kf ≤ M by dsimp [M]; linarith)
        (by positivity)))
    exact add_comparison_budget ee ec hbpos.le hs.le (by positivity) hKc.le hBudget
  · intro F hF
    rcases hF with hF | hF
    · rw [hF]
      exact jet_at_interior hcmp₀ hp
    · have hF' : F = F₁ := hF
      rw [hF']
      exact jet_at_interior hcmp₁ hp

end

end SigmaModel.LiftInverseSource
