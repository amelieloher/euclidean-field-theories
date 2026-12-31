module

public import SigmaModel.Proofs.Spin.Source.PreparedData
public import SigmaModel.Proofs.Spin.Source.PointRowMatch
public import SigmaModel.Proofs.Spin.Source.PointVariance
public import SigmaModel.Proofs.Spin.Source.PointJets
public import SigmaModel.Proofs.Spin.Output.Readout

/-!
# Preparation of the actual source point
L3472–L3500. Construct the finite input and output rows, the
common scalar polynomials, and the full geometric action data.
-/

public section

namespace SigmaModel.SpinSource

open Bg SpinContraction ObsTorus ObsFold
open scoped Matrix

/-- The constants used when assembling a point have the following uniform budgets. -/
structure SourceConstants (n l L : ℕ) (J B R V Csite Cjet Cnorm C Bact K : ℝ) : Prop where
  two : 2 ≤ K
  mass : 1 + 2 * C ≤ K
  jets : Cjet ≤ K
  cov : V ≤ K
  geometry : 1 + R * (48 * 4 ^ 12) + (1 + R) * (32 * 4 ^ 20) ≤ K
  full : 1 + 48 * 4 ^ 12 + 32 * 4 ^ 20 + 25 * 8 ^ 20 * n ≤ K
  norm : Cnorm ≤ K
  variance : V * C ^ 2 * (|spinEigenvalue n l| / 2) ≤ K
  action : Bact * (1 + (1 + R) * (32 * 4 ^ 20)) ≤ K
  incident : Bact ≤ K
  cardinal : 2 * Csite * n ≤ K

/-- Choose a constant dominating the finitely many required pointwise budgets. -/
theorem source_constants_exists (n l L : ℕ) (J B R V Csite Cjet Cnorm C Bact : ℝ) :
    ∃ K : ℝ, SourceConstants n l L J B R V Csite Cjet Cnorm C Bact K := by
  let K := max 2 (max (1 + 2 * C) (max Cjet (max V
    (max (1 + R * (48 * 4 ^ 12) + (1 + R) * (32 * 4 ^ 20))
    (max (1 + 48 * 4 ^ 12 + 32 * 4 ^ 20 + 25 * 8 ^ 20 * n)
    (max Cnorm (max (V * C ^ 2 * (|spinEigenvalue n l| / 2))
    (max (Bact * (1 + (1 + R) * (32 * 4 ^ 20)))
    (max Bact (2 * Csite * n))))))))))
  refine ⟨K, ?_⟩
  constructor <;> dsimp only [K] <;>
    repeat' first | exact le_max_left _ _ | exact le_max_right _ _ | apply le_max_of_le_right

/-- The common size multiple used for the realized fine and output fields. -/
noncomputable def sourceSizeFactor (L : ℕ) (J B : ℝ) : ℝ :=
  (1 + 2 * J * B + 2 * B / L * J + 2 * B + 2 * B / L + 32 * J + 32) + (1 + 2 * J)

/-- The common size multiple dominates both the fine and output growth constants. -/
theorem sourceSizeFactor_bounds (L : ℕ) (J B W : ℝ) (hJ : 1 ≤ J) (hB : 0 ≤ B) (hW : 1 ≤ W) :
    1 ≤ sourceSizeFactor L J B * W ∧
    (1 + 2 * J * B + 2 * B / L * J + 2 * B + 2 * B / L + 32 * J + 32) * W ≤
      sourceSizeFactor L J B * W ∧
    (1 + 2 * J) * W ≤ sourceSizeFactor L J B * W := by
  let R := 1 + 2 * J * B + 2 * B / L * J + 2 * B + 2 * B / L + 32 * J + 32
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hF : 1 ≤ sourceSizeFactor L J B := by
    change 1 ≤ R + (1 + 2 * J)
    linarith
  refine ⟨one_le_mul_of_one_le_of_one_le hF hW, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (show R ≤ R + (1 + 2 * J) by linarith) (by linarith)
  · exact mul_le_mul_of_nonneg_right (show 1 + 2 * J ≤ R + (1 + 2 * J) by linarith) (by linarith)

/-- Assemble a prepared point using the actual predecessor and successor rows. -/
theorem realized_preparation {n l L : ℕ} [NeZero n] [NeZero L] {b b' J : ℝ}
    (D : SpinAuxiliary L (spinRadius 1 b) n) (φ : ℝ → ℝ) (o : Lattice)
    (x : spinWindow o (spinRadius 1 b)) (hx : x.1 = o)
    (Y : spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (hY : Y.1 = (ordinaryGrid φ L).index o)
    (hS : ∀ y : (spinAux L (spinRadius 1 b)).Grp 1,
      (ordinaryGrid φ L).index o + ((spinAux L (spinRadius 1 b)).per 1).lift y ∈
        spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b'))
    (V : Config (spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')) n)
    (hV : spinGood b' 3 V)
    (hb' : 1 < b') (hJ : 1 ≤ J) (hlog : 1 ≤ Real.log b') (hlog' : Real.log b' ≤ 4 * D.σ)
    (hσ : 1 < D.σ) (hg : 0 < spinNoise D.b) (hg' : spinNoise D.b ≤ 1)
    (hRatio : spinNoise b' / spinNoise D.b ≤ 2)
    (hsmall : (48 * 4 ^ 12) * spinNoise D.b * D.σ ^ 12 < 1)
    (hlarge : (48 * 4 ^ 12 : ℝ) < D.σ ^ 8)
    (hreg : (ordinaryGrid φ L).IsLawful)
    (hPQ : ((spinAux L (spinRadius 1 b)).per 0).IsCoarse
      (ordinaryGrid φ L) ((spinAux L (spinRadius 1 b)).per 1))
    (hr : 2 * L ≤ spinRadius 1 b)
    (O : StepOps Lattice Lattice) (R Vcov B Csite Cjet Cnorm c C a η K Bact : ℝ)
    (hR : 0 ≤ R) (hVcov : 0 ≤ Vcov) (hB : 0 ≤ B) (hc : 0 < c) (hC : 0 < C)
    (ha : 0 < a) (hη : 0 < η) (hηa : η ≤ a) (hA : 0 ≤ Bact)
    (BK : SourceConstants n l L J B R Vcov Csite Cjet Cnorm C Bact K)
    (hrow : ∀ (w : (spinAux L (spinRadius 1 b)).Grp 1 → Amb n),
      (∀ y, ‖w y‖ ≤ euclNorm (((spinAux L (spinRadius 1 b)).per 1).lift y) ^ 2) →
      let v := fun x : Lattice => ∑ y, D.ops.pred (inputLabel (ordinaryGrid φ L) o x) y • w y
      ‖v o‖ ≤ B ∧ ∀ x, ‖v x - v o‖ ≤ B / L * euclNorm (x - o) ^ 2)
    (habs : ∀ x, ∑ y, |D.ops.pred x y| ≤ R)
    (hplan : AbsBound O.pred) (hprows : ∀ x, ∑' y, |O.pred x y| ≤ R)
    (hpredt : ∀ x Y Z, O.pred (x + (ordinaryGrid φ L).mat *ᵥ Z) (Y + Z) = O.pred x Y)
    (hcovt : ∀ x y Z, O.cov (x + (ordinaryGrid φ L).mat *ᵥ Z) (y + (ordinaryGrid φ L).mat *ᵥ Z)
      = O.cov x y)
    (hfp : D.ops.pred = foldKernel ((spinAux L (spinRadius 1 b)).per 0).lift
      ((spinAux L (spinRadius 1 b)).per 1).proj O.pred)
    (hfc : D.ops.cov = foldKernel ((spinAux L (spinRadius 1 b)).per 0).lift
      ((spinAux L (spinRadius 1 b)).per 0).proj O.cov)
    (hpcov : KernelLe (fun x y => euclNorm (x-y)) a O.cov Vcov Vcov)
    (hcrow : ∀ i : (spinAux L (spinRadius 1 b)).Grp 0 × Fin n,
      ∑ j, Real.exp (a * ((spinAux L (spinRadius 1 b)).per 0).dist i.1 j.1) *
        |spinCovCoords n D.ops.cov i j| ≤ Vcov)
    (hcard : (Fintype.card ((spinAux L (spinRadius 1 b)).Grp 0) : ℝ) ≤ Csite * D.σ ^ 20 ∧
      (Fintype.card ((spinAux L (spinRadius 1 b)).Grp 1) : ℝ) ≤ Csite * D.σ ^ 20)
    (p p' : Lattice → ℝ) (hp : StarLe c o p C) (hm : HasSum p 1)
    (hp' : StarLe c ((ordinaryGrid φ L).index o) p' C) (hm' : HasSum p' 1)
    (hcomp : ∀ j, p' j = ∑' i, p i * O.pred i j)
    (Hjets : ∀ {X : Type} [Fintype X] (dist : X → X → ℝ) (o : X) (j₀ : Fin n)
      (e : Sph n) (σ : ℝ), 0 < σ → (∀ x, 0 ≤ dist o x) → ∀ p : X → ℝ,
      (∑ x, p x) = 1 → (∑ x, Real.exp (c * dist o x) * |p x|) ≤ 1 + 2 * C →
      ∀ (L₁ : Tensor n l →L[ℝ] ℝ), ‖L₁‖ ≤ 1 →
      ∃ J : ScalarChartJet e σ p L₁,
        ∀ m, spinWickAnchor (fun i j => dist i.1 j.1) η (o,j₀) (J.scalar m) ≤ Cjet)
    (Hnorm : ∀ {X : Type} [Fintype X] (e : Sph n) (p : X → ℝ) (d : X → ℝ)
      (M : ℝ), 0 ≤ M → (∀ x, 0 ≤ d x) → (∑ x, Real.exp (c * d x) * |p x|) ≤ 1 + 2 * C →
      ∀ z : X × Fin n → ℝ, (∀ x j, |z (x,j)| ≤ M * (1 + d x) ^ 2) →
      ‖projectedRowCLM e p z‖ ≤ Cnorm * M)
    (htail : let r := (spinRadius 1 b : ℝ); let r' := (spinRadius 1 b' : ℝ)
      let W := (48 * 4 ^ 12 + 32 * 4 ^ 20) * D.σ ^ 20
      (2 * (R * W) * (C * Real.exp (-c * (r / 10))) +
        2 * W * (C * Real.exp (-c * (r / (2 * L)))) +
        2 * W * (C * Real.exp (-c * (r' / 10)))) ≤ spinNoise D.b ^ 4 ∧
      (Real.exp (-a * r) * Vcov * (1 + 2 * C) ^ 2 +
        2 * Vcov * (1 + 3 * C) * (C * Real.exp (-c * (r / 10)))) *
          (|spinEigenvalue n l| / 2) ≤ spinNoise D.b ^ 2)
    (d : ℕ) :
    let P := stepPoint b b' J D φ o x Y hS V
    let κ := (∑' x, ∑' y, p x * O.cov x y * p y) * spinEigenvalue n l / 2
    let M := sourceSizeFactor L J B * P.outputSize
    ∀ {M₀ D₀ T H E : ℝ} {k : ℕ}, P.Ready M₀ D₀ T H E k →
    ‖P.coords‖ ≤ D.σ ^ 12 →
    (∀ z, |P.potential (z,P.coords)| ≤ spinNoise D.b) →
    ∀ (D₂ : (Fin 2 → ((spinAux L (spinRadius 1 b)).Grp 0 × Fin n) ⊕
      ((spinAux L (spinRadius 1 b)).Grp 1 × Fin n)) → ℝ)
      (D₄ : (Fin 4 → ((spinAux L (spinRadius 1 b)).Grp 0 × Fin n) ⊕
      ((spinAux L (spinRadius 1 b)).Grp 1 × Fin n)) → ℝ),
      (∀ i, spinWickIncident (pointJointDist P) η i D₂ ≤ K) →
      (∀ i, spinWickIncident (pointJointDist P) η i D₄ ≤ K) →
      (∀ z w, ‖z‖ ≤ D.σ ^ 18 → ‖w‖ ≤ D.σ ^ 12 →
        let err := fun q : Src L (spinRadius 1 b) n × FixedPoleOut L (spinRadius 1 b) n =>
          P.potential q - spinNoise D.b ^ 2 *
            (spinWickEval D₂ (Sum.elim q.1 q.2) + spinWickEval D₄ (Sum.elim q.1 q.2))
        ‖err (z,w)‖ + ‖fderiv ℝ err (z,w)‖ ≤ Bact * spinNoise D.b ^ 4 * D.σ ^ d) →
      1 ≤ M ∧ Nonempty (SourcePointPrepared P l (spinSharp x (spinRadius 1 b) p)
        (spinSharp Y (spinRadius 1 b') p') K M η κ (d + 20)) := by
  intro P κ M M₀ D₀ T H E k hready hroom hWs D₂ D₄ h₂ h₄ he
  let X := spinAux L (spinRadius 1 b)
  let S' := spinWindow ((ordinaryGrid φ L).index o) (spinRadius 1 b')
  let T₀ := X.per 0
  let q' := spinSharp Y (spinRadius 1 b') p'
  obtain ⟨q, hqm, hqwt, hqread, hqr⟩ := point_input_row P hx p hc hp hm
  have hq'm := SpinLinearBounds.sharp_mass Y (spinRadius 1 b') hm'
  have hq'wt₀ := sharp_exponential_mass (r := (spinRadius 1 b' : ℝ)) Y hc (by rwa [hY]) hm'
  have hq'wt : (∑ y : S', Real.exp (c * euclNorm (Y.1 - y.1)) * |q' y|) ≤ 1 + 2 * C := by
    convert hq'wt₀ using 1
    apply Finset.sum_congr rfl
    intro y _
    rw [show euclNorm (Y.1 - y.1) = euclNorm (y.1 - Y.1) by rw [← euclNorm_neg, neg_sub]]
  have hpole : P.pole = V Y := P.pole_eq hY
  obtain ⟨hM, hMg, hMf⟩ := sourceSizeFactor_bounds L J B P.outputSize hJ hB hready.sizeLower
  have hrowP := point_row_bounds (J := J) D φ o x hx Y hY hS V hV hb' hJ hlog hlog'
    hσ.le hg hRatio hB hrow habs
  have hqabs : ∑ j, |q j| ≤ K := (Finset.sum_le_sum fun j _ =>
    le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg hc.le (DriftHighPrediction.dist_nonneg T₀ _ _)))).trans (hqwt.trans BK.mass)
  have hq'abs : ∑ j, |q' j| ≤ K :=
    (SpinLinearBounds.sharp_abs (r := (spinRadius 1 b' : ℝ)) Y hc (by rwa [hY]) hm').trans BK.mass
  have hcov' (i : X.Grp 0 × Fin n) : ∑ j, Real.exp (η * T₀.dist i.1 j.1) *
      |P.covariance i j| ≤ K :=
    (finite_row_rate_mono (P.covariance i) (fun j => T₀.dist i.1 j.1) hηa
      (fun j => DriftHighPrediction.dist_nonneg T₀ _ _)).trans ((hcrow i).trans BK.cov)
  have hcard' : (Fintype.card ((X.Grp 0 × Fin n) ⊕ (X.Grp 1 × Fin n)) : ℝ) ≤ K * D.σ ^ 20 := by
    rw [Fintype.card_sum, Nat.cast_add]
    have h₀ : (Fintype.card (X.Grp 0 × Fin n) : ℝ) ≤ Csite * D.σ ^ 20 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hcard.1 (Nat.cast_nonneg n)
    have h₁ : (Fintype.card (X.Grp 1 × Fin n) : ℝ) ≤ Csite * D.σ ^ 20 * n := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right hcard.2 (Nat.cast_nonneg n)
    calc
      _ ≤ Csite * D.σ ^ 20 * n + Csite * D.σ ^ 20 * n := add_le_add h₀ h₁
      _ = (2 * Csite * n) * D.σ ^ 20 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right BK.cardinal (by positivity)
  have hpointK (u v : Lattice) : |O.cov u v| ≤ Vcov := by
    obtain ⟨hs, hbound⟩ := hpcov.1 u
    have h := (hs.le_tsum v fun y _ => by positivity).trans hbound
    rw [Real.norm_eq_abs] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp
      (mul_nonneg ha.le (euclNorm_nonneg (u-v))))).trans h
  have hκ : |κ| ≤ K := by
    unfold κ
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := planar_variance_bound c C Vcov hc hC.le hVcov o p hp O.cov hpointK
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (abs_nonneg _))
      (by norm_num)).trans ?_
    exact (show Vcov * C ^ 2 * |spinEigenvalue n l| / 2 =
      Vcov * C ^ 2 * (|spinEigenvalue n l| / 2) by ring).le.trans BK.variance
  have hvar0 := aux_variance_match (L := L) (g := ordinaryGrid φ L) hreg rfl (by omega)
    D O.cov ha hVcov hpcov hcovt hfc
    o x hx p hc hC.le hp hm q (fun f => by
      simpa only [smul_eq_mul, P, stepPoint, PredictionPoint.inLabel] using hqread f)
  have hvar : |κ - (∑ x, ∑ y, q x * D.ops.cov x y * q y) * spinEigenvalue n l / 2| ≤
      spinNoise D.b ^ 2 := by
    unfold κ
    rw [← sub_div, ← sub_mul, abs_div, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hvar0 (abs_nonneg _))
      (by norm_num)).trans ?_
    convert htail.2 using 1
    ring
  have hfout (u : S' → Amb n) (hu : SpinVelocity Y b' V u) :=
    full_output_bounds hb' hlog hlog' hσ.le hg hRatio hJ Y hY V hV u hu
  have hbnoise' : 0 < spinNoise b' := by
    unfold spinNoise
    have hbpos' : 0 < b' := by linarith
    positivity
  have hzero : SpinVelocity Y b' V (fun _ => 0) := fun y => by
    simp only [inner_zero_right, norm_zero, true_and]
    positivity
  have hem (y : S') : 0 < inner ℝ (P.pole : Amb n) (V y : Amb n) := by
    rw [hpole]
    exact SpinOutput.inner_of_short_chord _ _ ((hfout _ hzero).1 y |>.trans_lt hsmall)
  have hfullroom (y : S') : ‖(spinNoise D.b)⁻¹ • spinProj P.pole (V y : Amb n)‖ < D.σ ^ 20 := by
    rw [hpole]
    refine ((hfout _ hzero).2.1 y).trans_lt ?_
    rw [show (20 : ℕ) = 8 + 12 by decide, pow_add]
    exact mul_lt_mul_of_pos_right hlarge (by positivity)
  refine ⟨hM, ⟨⟨q, hqm, hq'm, hqabs, hq'abs, hqr l, ?_, hem, hfullroom, ?_⟩⟩⟩
  · intro L₁ hL₁
    obtain ⟨J₀, hj₀⟩ := Hjets T₀.dist (P.inLabel P.x) 0 P.pole D.σ (by linarith)
      (fun y => DriftHighPrediction.dist_nonneg T₀ _ _) q hqm hqwt L₁ hL₁
    obtain ⟨J₁, hj₁⟩ := Hjets (fun x y : S' => euclNorm (x.1-y.1)) Y 0 P.pole D.σ
      (by linarith) (fun y => euclNorm_nonneg _) q' hq'm hq'wt L₁ hL₁
    exact ⟨J₀, J₁, fun m => (hj₀ m).trans BK.jets, fun m => (hj₁ m).trans BK.jets⟩
  · intro u hu
    have HH := hfout u hu
    have hout := HH.2.2.2
    rw [← hpole] at hout
    have Hout := hout.mono (by linarith) BK.full hMf
    have Hjoint := point_joint_bounds P hx hY hreg hPQ hbnoise' hJ hg hRatio hσ.le B R K η M
      hB hR hη.le hrow hrowP hready.covariancePos.posSemidef hcov' hcard' BK.geometry hMg hroom u hu
    have Hm := Hjoint.toReadout
    have hqnorm := Hnorm P.pole q (T₀.dist (P.inLabel P.x)) M (by linarith)
      (fun y => DriftHighPrediction.dist_nonneg T₀ _ _) hqwt
    have hq'norm := Hnorm P.pole q' (fun y : S' => euclNorm (Y.1 - y.1)) M (by linarith)
      (fun y => euclNorm_nonneg _) hq'wt
    have hn₁ := (hqnorm P.mean (fun y j => Hm.mean_growth (y,j))).trans
      (mul_le_mul_of_nonneg_right BK.norm (by linarith : 0 ≤ M))
    have hn₂ := (hqnorm (P.translated u) (fun y j => Hm.dir_growth (y,j))).trans
      (mul_le_mul_of_nonneg_right BK.norm (by linarith : 0 ≤ M))
    have hn₃ := (hq'norm _ (fun y j => Hout.mean_growth (y,j))).trans
      (mul_le_mul_of_nonneg_right BK.norm (by linarith : 0 ≤ M))
    have hn₄ := (hq'norm _ (fun y j => Hout.dir_growth (y,j))).trans
      (mul_le_mul_of_nonneg_right BK.norm (by linarith : 0 ≤ M))
    let W := (48 * 4 ^ 12 + 32 * 4 ^ 20) * D.σ ^ 20
    have hFW (y : S') : ‖(spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (V y : Amb n)‖ ≤ W :=
      (HH.2.1 y).trans (by unfold W; gcongr <;> first | exact hσ.le | norm_num)
    have hHW (y : S') : ‖(spinNoise D.b)⁻¹ • spinProj (V Y : Amb n) (u y)‖ ≤ W :=
      (HH.2.2.1 y).trans (by unfold W; gcongr; norm_num)
    have Hmatch := point_row_match D (ordinaryGrid φ L) o x hx Y hY hS V b' J hPQ
      O.pred hplan R hR hprows hpredt hfp hr p p' c C hc hp hp' hcomp q
      (fun f => hqread f) W (by unfold W; positivity) u hFW hHW
    have HR : SourceRowComparison (l := l) P.pole q q' D.ops.cov P.mean (P.translated u)
        (fullCoords P.pole (spinNoise D.b) (ambientConfig V)) (fullCoords P.pole (spinNoise D.b) u)
        (spinNoise D.b) M K κ :=
      ⟨hn₁, hn₂, hn₃, hn₄, Hmatch.1.trans htail.1, Hmatch.2.trans htail.1, hvar, hκ⟩
    exact prepare_data P q q' hx hY hreg hPQ hbnoise' hJ hg hg' hRatio hσ.le B R K η M κ
      ((1 + R) * (32 * 4 ^ 20)) hB hR hη (by positivity) hM BK.two
      hrow hrowP hready.covariancePos.posSemidef hcov' hcard' BK.geometry hMg hroom
      hready.potentialSmooth hWs hready.scoreSmall le_rfl Bact hA BK.action d
      D₂ D₄ h₂ h₄ he u hu Hout HR

end SigmaModel.SpinSource
