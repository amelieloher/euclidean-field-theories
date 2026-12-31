module

public import SigmaModel.Proofs.Pin.LocalBounds.KernelAnalytic
public import SigmaModel.Proofs.Pin.LocalBounds.KernelRange
public import SigmaModel.Proofs.Pin.LocalBounds.Decay

/-! Folded value and first derivative bounds for the cut lift (PinLocalBounds,
L4495–L4502, L4539–L4543). -/

@[expose] public section

namespace SigmaModel.PinLocalBoundsAux

open LiftEdge LiftOneProof LiftOneSmoothProof LiftUncutSmoothProof Tools ObsTorus Bg
open scoped Matrix RealInnerProductSpace

variable {n L : ℕ} [NeZero L] {D : LiftStepData n L} {X : TorusChain} {i : ℕ}
    (H : Patch D X i)

theorem prediction_decay (a B : ℝ) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hpred : KernelLe (X.liftParentDist D.grid i) a
      (foldKernel H.T.lift H.U.proj (liftTruncatedPred D.grid D.covariance H.s)) B
      ((L:ℝ)^2*B)) (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n) :
    |prediction D X i x b| ≤ (B * Real.exp (a*L)) *
      Real.exp (-a * H.U.dist (H.T.blockOf D.grid H.U x.1) b.1) := by
  classical
  let d := X.liftParentDist D.grid i x.1 b.1
  let P := foldKernel H.T.lift H.U.proj (liftTruncatedPred D.grid D.covariance H.s)
  have h := (Finset.single_le_sum (f := fun y =>
      Real.exp (a*X.liftParentDist D.grid i x.1 y)*‖P x.1 y‖)
      (fun _ _ => by positivity) (Finset.mem_univ b.1)).trans
      (by simpa only [tsum_fintype] using (hpred.1 x.1).2)
  have hP : |P x.1 b.1| ≤ B*Real.exp (-a*d) := by
    change Real.exp (a*d)*‖P x.1 b.1‖ ≤ B at h
    rw [Real.norm_eq_abs] at h
    rw [show -a*d = -(a*d) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using h)
  have hd := parent_distance_le H x.1 b.1
  have he : -a*d ≤ a*L - a*H.U.dist (H.T.blockOf D.grid H.U x.1) b.1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hd ha]
  unfold prediction liftPlaneKernel
  simp only [Matrix.of_apply]
  split
  · refine hP.trans ?_
    calc
      _ ≤ B*Real.exp (a*L - a*H.U.dist (H.T.blockOf D.grid H.U x.1) b.1) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) hB
      _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, neg_mul]
  · rw [abs_zero]
    positivity

/-- The value of the correction is small uniformly over all configurations, using its
cutoff wherever the common chart is read. -/
theorem correction_bound {a B K : ℝ} {r : ℕ} (hvel : VelocityEstimate D a B K r)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n) :
    |D.kernel X i q V x b - prediction D X i x b| ≤
      4*(K+128*B)*spinNoise D.strength*H.s^(max 110 r + 80) := by
  classical
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hg0 : 0 ≤ spinNoise D.strength := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he := kernel_entry D X i q V x b
  rw [Matrix.sub_apply] at he
  rw [he]
  let χ := X.liftCutoff D.grid D.strength D.nextStrength i x.1 q V
  by_cases hzero : χ = 0
  · change |χ * _| ≤ _
    rw [hzero, zero_mul, abs_zero]
    positivity
  let R : Receiver H := ⟨x.1,q,V,hzero⟩
  have hentry (j : AuxCoarse D) :
      |D.uncutCorrection R.Q R.W (auxAnchor D X i R.x,x.2) (j,b.2)| ≤
        (K+128*B)*spinNoise D.strength*H.s^(max 110 r) := by
    obtain ⟨E⟩ := velocity_entry R hvel ha x.2 b.2 j
    exact E.value_bound hB hK ha
  have hχ := R.cutoff_le_one
  rw [abs_mul, abs_of_nonneg hχ.1]
  refine (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hcard := (LiftFlat.auxiliary_card (L := L) hs).2
  calc
    _ ≤ ∑ _j : AuxCoarse D, (K+128*B)*spinNoise D.strength*H.s^(max 110 r) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · exact hentry j
      · rw [abs_zero]
        positivity
    _ = (Fintype.card (AuxCoarse D) : ℝ) *
        ((K+128*B)*spinNoise D.strength*H.s^(max 110 r)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by
      rw [pow_add]; ring)

/-- Folding the leading exponential of a physical derivative retains two independent
exponential legs. The remainder has polynomial volume growth. -/
theorem derivative_bound {a B K C M : ℝ} {r : ℕ} (hvel : VelocityEstimate D a B K r)
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hcoord : ∀ (e : Sph n) (p : Config (JointSite D) n),
      (∀ j : AuxCoarse D, 0 ≤ inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) →
      LiftFlatScore.JetAt 1 (ambientCoords D e) (ambientConfig p)
        (C*(spinNoise D.strength)⁻¹))
    (hmass : ∑ j : AuxCoarse D, Real.exp (-(a/4)*H.B.dist 0 j) ≤ M)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (z : LiftLabel (Sites X i) n)
    (hg : X.LiftGood D.grid D.strength D.nextStrength i
      (X.liftBlocks D.grid i x.1 (H.s^25)) q V) :
    |kernelDeriv D X i q V x b z| ≤
      C*B*Real.exp (3*a*L/2)*M *
        Real.exp (-(a/4)*(H.U.dist (H.T.blockOf D.grid H.U x.1) b.1 +
          H.U.dist (H.T.blockOf D.grid H.U x.1) (actualParent H z.1))) +
      4*C*(K+64*B)*spinNoise D.strength*H.s^(max 110 r + 80) := by
  classical
  have hχ := cutoff_one H x.1 q V hg
  let R : Receiver H := ⟨x.1,q,V,by rw [hχ]; norm_num⟩
  have hanti (j : AuxCoarse D) : 0 ≤ inner ℝ (R.pole : Amb n)
      (Receiver.completed R (Sum.inr j) : Amb n) := by
    change 0 ≤ inner ℝ (R.pole : Amb n) ((Receiver.completed R ∘ Sum.inr) j : Amb n)
    rw [Receiver.completed_output]
    exact (R.output_positive j).le
  have hc := hcoord R.pole (Receiver.completed R) hanti
  let E (j : AuxCoarse D) := Classical.choice (velocity_entry R hvel ha x.2 b.2 j)
  have hdiff (j : AuxCoarse D) := (E j).differentiable
  have he := Receiver.kernel_deriv R x.2 b z hχ hdiff
  change kernelDeriv D X i q V x b z = _ at he
  rw [he]
  let A := C*B*Real.exp (3*a*L/2)
  let d := H.U.dist (H.T.blockOf D.grid H.U x.1) b.1
  let u := H.U.dist (H.T.blockOf D.grid H.U x.1) (actualParent H z.1)
  let ε := C*(K+64*B)*spinNoise D.strength*H.s^(max 110 r)
  have hs : 1 ≤ H.s := by linarith [H.log]
  have hg0 : 0 ≤ spinNoise D.strength := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hentry (j : AuxCoarse D) :
      |if pull D X i R.x j = b.1 then fderiv ℝ
          (Receiver.commonCorrection R x.2 b.2 j) (Receiver.common R)
            (Receiver.commonDir R z) else 0| ≤
      A*Real.exp (-(a/4)*(d+u))*Real.exp (-(a/4)*H.B.dist 0 j) + ε := by
    split_ifs with hj
    · have hh := (E j).derivative C hC hB hK ha hc z
      change _ ≤ _ + ε at hh
      have hd := H.pull_dist R.x j
      rw [hj] at hd
      change d ≤ H.B.dist 0 j at hd
      refine hh.trans (add_le_add_left ?_ ε)
      change A*Real.exp (-(a/2)*(H.B.dist 0 j + u)) ≤
        A*Real.exp (-(a/4)*(d+u))*Real.exp (-(a/4)*H.B.dist 0 j)
      rw [mul_assoc A, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
      nlinarith only [mul_le_mul_of_nonneg_left hd ha,
        mul_nonneg ha (dist_nonneg H.U (H.T.blockOf D.grid H.U x.1) (actualParent H z.1))]
    · rw [abs_zero]
      positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => hentry j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hcard := (LiftFlat.auxiliary_card (L := L) (by linarith [H.log] :
    1 ≤ H.s)).2
  have hm := mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hA (Real.exp_nonneg (-(a/4)*(d+u))))
  calc
    _ ≤ A*Real.exp (-(a/4)*(d+u))*M + (4*H.s^80)*ε :=
      add_le_add hm (mul_le_mul_of_nonneg_right hcard hε)
    _ = _ := by
      dsimp only [A,d,u,ε]
      rw [pow_add]
      ring

/-- A polynomial envelope for a lift entry of the cut kernel. -/
theorem value_envelope (a B E ε : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E*Real.exp (a*d))
    (hErr : ε*(1+H.s^26)^52 ≤ 1) (hL : (L:ℝ) ≤ H.s)
    (hrange : KernelRange D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (h : |D.kernel X i q V x b| ≤ B*Real.exp (-a*
      H.U.dist (H.T.blockOf D.grid H.U x.1) b.1)+ε) :
    |D.kernel X i q V x b| ≤
      (B*E+1)*radial H.U (H.T.blockOf D.grid H.U x.1) b.1 31 := by
  let d := H.U.dist (H.T.blockOf D.grid H.U x.1) b.1
  have hd : 0 ≤ d := dist_nonneg _ _ _
  have hh := wide_envelope a B E ε H.s (D.kernel X i q V x b) d d d 0 ha hB hE hε
    (by linarith [H.log]) hpoly hErr hd hd hd le_rfl le_rfl le_rfl hd
    (value_zero H hL hrange q V x b) h
  simpa only [radial, show (31:ℕ) = 10+21 by decide, pow_add, mul_assoc,
    add_zero, inv_one, one_pow, mul_one] using hh

/-- A polynomial envelope for the physical rotation derivative of a lift entry. -/
theorem derivative_envelope (a B E ε : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hpoly : ∀ d ≥ 0, (1+d)^52 ≤ E*Real.exp (a*d))
    (hErr : ε*(1+H.s^26)^52 ≤ 1) (hL : (L:ℝ) ≤ H.s)
    (hrange : KernelRange D X i)
    (q : Config (X.Grp i) n) (V : Config (X.Grp (i+1)) n)
    (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
    (z : LiftLabel (Sites X i) n)
    (h : |kernelDeriv D X i q V x b z| ≤ B*Real.exp (-a*
      (H.U.dist (H.T.blockOf D.grid H.U x.1) b.1 +
        H.U.dist (H.T.blockOf D.grid H.U x.1) (actualParent H z.1)))+ε) :
    |kernelDeriv D X i q V x b z| ≤ (B*E+1)*
      radial H.U (H.T.blockOf D.grid H.U x.1) b.1 21 *
      radial H.U (H.T.blockOf D.grid H.U x.1) (actualParent H z.1) 21 := by
  let d := H.U.dist (H.T.blockOf D.grid H.U x.1) b.1
  let u := H.U.dist (H.T.blockOf D.grid H.U x.1) (actualParent H z.1)
  let δ := max d u
  have hd : 0 ≤ d := dist_nonneg _ _ _
  have hu : 0 ≤ u := dist_nonneg _ _ _
  have hδ : 0 ≤ δ := hd.trans (le_max_left _ _)
  have hzero : H.s^26 < δ → kernelDeriv D X i q V x b z = 0 := by
    intro ht
    rcases lt_max_iff.mp ht with hd' | hu'
    · exact derivative_zero_source H hL hrange q V x b z hd'
    · exact derivative_zero_site H hL hrange q V x b z hu'
  have hh : |kernelDeriv D X i q V x b z| ≤ B*Real.exp (-a*δ)+ε := by
    refine h.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr ?_) hB) ε)
    exact mul_le_mul_of_nonpos_left (max_le (by linarith : d ≤ d+u)
      (by linarith : u ≤ d+u)) (neg_nonpos.mpr ha.le)
  have he := wide_envelope a B E ε H.s (kernelDeriv D X i q V x b z) δ 0 d u
    ha hB hE hε (by linarith [H.log]) hpoly hErr hδ le_rfl hd hu hδ
    (le_max_left _ _) (le_max_right _ _) hzero hh
  simpa only [radial, add_zero, inv_one, one_pow, mul_one] using he

/-- The two coefficient estimates needed to bound the bracket by summable profiles. -/
structure KernelBounds (H : Patch D X i) (A B : ℝ) : Prop where
  value : ∀ q V (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n),
    |D.kernel X i q V x b| ≤ A*radial H.U (H.T.blockOf D.grid H.U x.1) b.1 31
  deriv : ∀ q V (x : LiftLabel (X.Grp i) n) (b : LiftLabel (X.Grp (i+1)) n)
      (z : LiftLabel (Sites X i) n),
    X.LiftGood D.grid D.strength D.nextStrength i (X.liftBlocks D.grid i x.1 (H.s^25)) q V →
    |kernelDeriv D X i q V x b z| ≤ B*
      radial H.U (H.T.blockOf D.grid H.U x.1) b.1 21 *
      radial H.U (H.T.blockOf D.grid H.U x.1) (actualParent H z.1) 21

/-- All the analytic input and scale inequalities for the cut-lift kernel at one step. -/
structure KernelControl (H : Patch D X i) (a B K C M ap Bp Ep Ed : ℝ) (r : ℕ) : Prop where
  rate : 0 < a
  lead : 0 ≤ B
  rem : 0 ≤ K
  coord : 0 ≤ C
  mass : 0 ≤ M
  predRate : 0 < ap
  predBudget : 0 ≤ Bp
  predPoly : 0 ≤ Ep
  derivPoly : 0 ≤ Ed
  side_le : (L:ℝ) ≤ H.s
  velocity : VelocityEstimate D a B K r
  range : KernelRange D X i
  coordinateJet : ∀ (e : Sph n) (p : Config (JointSite D) n),
    (∀ j : AuxCoarse D, 0 ≤ inner ℝ (e : Amb n) (p (Sum.inr j) : Amb n)) →
      LiftFlatScore.JetAt 1 (ambientCoords D e) (ambientConfig p) (C*(spinNoise D.strength)⁻¹)
  expMass : ∑ j : AuxCoarse D, Real.exp (-(a/4)*H.B.dist 0 j) ≤ M
  prediction : KernelLe (X.liftParentDist D.grid i) ap
      (foldKernel H.T.lift H.U.proj (liftTruncatedPred D.grid D.covariance H.s)) Bp
      ((L:ℝ)^2*Bp)
  polynomialPred : ∀ d ≥ 0, (1+d)^52 ≤ Ep*Real.exp (ap*d)
  polynomialDeriv : ∀ d ≥ 0, (1+d)^52 ≤ Ed*Real.exp (a/4*d)
  smallValue : 4*(K+128*B)*spinNoise D.strength*H.s^(max 110 r+80)*(1+H.s^26)^52 ≤ 1
  smallDeriv : 4*C*(K+64*B)*spinNoise D.strength*H.s^(max 110 r+80)*(1+H.s^26)^52 ≤ 1

theorem KernelControl.bounds {a B K C M ap Bp Ep Ed : ℝ} {r : ℕ}
    (h : KernelControl H a B K C M ap Bp Ep Ed r) :
    KernelBounds H (Bp*Real.exp (ap*L)*Ep+1) (C*B*Real.exp (3*a*L/2)*M*Ed+1) := by
  have hg : 0 ≤ spinNoise D.strength := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hs : 0 ≤ H.s := by linarith [H.log]
  constructor
  · intro q V x b
    have h₁ := prediction_decay H ap Bp h.predRate.le h.predBudget h.prediction x b
    have h₂ := correction_bound H h.velocity h.rate.le h.lead h.rem q V x b
    apply value_envelope H ap _ Ep _ h.predRate
      (mul_nonneg h.predBudget (Real.exp_nonneg _)) h.predPoly (by positivity [h.rem,h.lead])
      h.polynomialPred h.smallValue h.side_le h.range q V x b
    calc
      _ = |(D.kernel X i q V x b - LiftOneProof.prediction D X i x b) +
          LiftOneProof.prediction D X i x b| :=
        by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (by linarith only [h₁,h₂])
  · intro q V x b z hg'
    have hder := derivative_bound H h.velocity h.rate.le h.lead h.rem h.coord h.mass
      h.coordinateJet h.expMass q V x b z hg'
    exact derivative_envelope H (a/4) _ Ed _ (by positivity [h.rate])
      (by positivity [h.coord,h.lead,h.mass]) h.derivPoly
      (by positivity [h.coord,h.rem,h.lead]) h.polynomialDeriv h.smallDeriv h.side_le h.range
      q V x b z hder

end SigmaModel.PinLocalBoundsAux
