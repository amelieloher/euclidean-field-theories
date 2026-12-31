module

public import SigmaModel.Proofs.Grad.IrregularWeights.Plane
public import SigmaModel.Proofs.Obs.Fold.Periodisation
public import SigmaModel.Proofs.Pred.Divergence.Strip

/-!
# GradIrregularWeights (P2:L3251, L3297)
Induction over the levels of the chain. One level is the strip step (P2:L3249–3297), and the
row and mass bounds are the fold bounds (P2:L3219–3220). Both enter as statements. The plane
kernel stays periodic, symmetric and close to the reference; its fold is the irregular weight.
-/

public section

namespace SigmaModel

open Compact SigmaModel.Grad SigmaModel.Pred
open scoped Matrix

namespace GradIrregularWeights

/-- What the induction carries from level to level about the plane kernel. -/
structure LevelInv (s : ℝ) (L R : ℕ) (W Wb : Lattice → Lattice → ℝ) : Prop where
  period : ∀ x y z, W (x + R • z) (y + R • z) = W x y
  symm : ∀ x y, W x y = W y x
  near : ∀ x y, |W x y - Wb x y| ≤ (L : ℝ) ^ (-(1/4 : ℝ)) * gradCutWeight R x *
    Real.exp (-s * stepNorm (x - y))

/-- The fold of the plane identity is the identity. -/
theorem planeFold_kerOne (R : ℕ) :
    planeFold R kerOne = (1 : Matrix (Site R R) (Site R R) ℝ) := by
  unfold planeFold
  rw [ObsFold.fold_one]
  ext x y
  simp [kerOne, Matrix.one_apply]

theorem levelInv_one (s : ℝ) (L R : ℕ) : LevelInv s L R kerOne kerOne where
  period x y z := by simp [kerOne]
  symm x y := by simp [kerOne, eq_comm]
  near x y := by
    rw [sub_self, abs_zero]
    unfold gradCutWeight
    positivity

theorem gradCutWeight_le_one (R : ℕ) (x : Lattice) : gradCutWeight R x ≤ 1 := by
  unfold gradCutWeight
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

/-- A weighted row bound of the reference survives a smaller rate. -/
theorem reference_row_mono {W : Lattice → ℝ} {s t B : ℝ} (hst : s ≤ t) (x : Lattice)
    (hs : Summable (fun y => Real.exp (t * stepNorm (x - y)) * |W y|))
    (hb : (∑' y, Real.exp (t * stepNorm (x - y)) * |W y|) ≤ B) :
    Summable (fun y => Real.exp (s * stepNorm (x - y)) * |W y|) ∧
      (∑' y, Real.exp (s * stepNorm (x - y)) * |W y|) ≤ B := by
  have h (y : Lattice) : Real.exp (s * stepNorm (x - y)) * |W y| ≤
      Real.exp (t * stepNorm (x - y)) * |W y| :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _))) (abs_nonneg _)
  have h' := hs.of_nonneg_of_le (fun y => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) h
  exact ⟨h', (h'.tsum_le_tsum h hs).trans hb⟩

/-- A kernel close to a localised reference is itself localised. -/
theorem near_abs_le {s t B : ℝ} {L R : ℕ} (hL : 1 ≤ L) (hst : s ≤ t)
    {W Wb : Lattice → Lattice → ℝ} (h : LevelInv s L R W Wb)
    (hs : ∀ x, Summable (fun y => Real.exp (t * stepNorm (x - y)) * |Wb x y|))
    (hb : ∀ x, (∑' y, Real.exp (t * stepNorm (x - y)) * |Wb x y|) ≤ B) (x y : Lattice) :
    |W x y| ≤ (B + 1) * Real.exp (-s * stepNorm (x - y)) := by
  have hr := reference_row_mono hst x (hs x) (hb x)
  have hWb : Real.exp (s * stepNorm (x - y)) * |Wb x y| ≤ B :=
    (hr.1.le_tsum y fun _ _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans hr.2
  have hWb' : |Wb x y| ≤ B * Real.exp (-s * stepNorm (x - y)) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hWb
  have hLr : (L : ℝ) ^ (-(1/4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by norm_num)
  have hd : |W x y - Wb x y| ≤ Real.exp (-s * stepNorm (x - y)) := by
    refine (h.near x y).trans (mul_le_of_le_one_left (Real.exp_pos _).le ?_)
    exact (mul_le_mul hLr (gradCutWeight_le_one _ _) (by unfold gradCutWeight; positivity)
      zero_le_one).trans_eq (one_mul 1)
  have htri := abs_add_le (W x y - Wb x y) (Wb x y)
  rw [sub_add_cancel] at htri
  linarith

/-- The strip bound on the torus, read on the lifted precision. -/
theorem lifted_difference (g : Grid) {α A D rate : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (K : Matrix g.X g.X ℝ) (κ : Lattice → ℝ)
    (h : StripBound g.L α A D rate K (planeFold g.fine (convKer κ))) (x y : Lattice) :
    |liftedK g.fine κ K x y - convKer κ x y| ≤ A / (g.L : ℝ) *
      (Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x) / g.L) +
        D * Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x))) *
      Real.exp (-rate * stepNorm (x - y)) := by
  have h' : StripBound g.L α A D rate (K - planeFold g.fine (convKer κ)) 0 := by
    intro u v
    simpa only [Matrix.sub_apply, Matrix.zero_apply, sub_zero] using h u v
  have hn : stepNorm (y - x) = stepNorm (x - y) := by
    rw [← neg_sub, ObsLoads.stepNorm_neg]
  have := CutDiv.lifted_strip_bound g α A D rate hA hD _ h' x y
  rw [hn] at this
  simpa only [liftedK, Pi.add_apply, add_sub_cancel_left, stripWeight] using this

/-- The corrected weight of a symmetric weight is symmetric. -/
theorem correctedWeight_transpose (g : Grid) (n : ℕ) (b c : ℝ)
    (P : Matrix g.X g.Y ℝ) (W C : Matrix g.X g.X ℝ) (hW : Wᵀ = W) :
    (correctedWeight g n b c P W C)ᵀ = correctedWeight g n b c P W C := by
  simp only [correctedWeight, pushWeight, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, hW,
    Matrix.mul_assoc]

/-- One level of the induction: the strip step applied to the actual chain. -/
theorem level_step {n : ℕ} {a B A D α rate aW BW Bp s b₀ Ctrace : ℝ}
    (ha : 0 < a) (hA : 0 ≤ A) (hD : 0 ≤ D) (hs0 : 0 < s) (hsa : s ≤ aW)
    {L : ℕ}
    (hstep : ∀ (g gb : Grid) (φ : ℝ → ℝ), IsBump φ → g.L = L → gb.L = L →
      gb.remainder = 0 → g.fine ≤ gb.fine →
      ∀ K Kb C Cb W Wb : Lattice → Lattice → ℝ,
      GradPlaneInput g φ (planeFold g.fine K) K C a B →
      GradPlaneInput gb φ (planeFold gb.fine Kb) Kb Cb a B →
      (∀ x y z, Kb (x+z) (y+z) = Kb x y) → Summable (fun z => |Kb 0 z|) →
      (∀ x Y z, gb.liftP φ Cb (x+L • z) (Y+z) = gb.liftP φ Cb x Y) →
      (∀ x y, |K x y-Kb x y| ≤ A/(L : ℝ) *
        (Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x)/L) +
          D*Real.exp (-α * cutDistance ((Periods.square g.fine g.fine).proj x))) *
          Real.exp (-rate*stepNorm (x-y))) →
      Stiff.PredictionComparison g gb φ C Cb α a Bp →
      PlanePeriodic g W → (∀ x y z, Wb (x+z) (y+z) = Wb x y) →
      (∀ x y, W x y = W y x ∧ Wb x y = Wb y x) →
      (∀ x, HasSum (Wb x) 1) →
      (∀ x, Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wb x y|) ∧
        (∑' y, Real.exp (aW*stepNorm (x-y))*|Wb x y|) ≤ BW) →
      (∀ x y, |W x y-Wb x y| ≤ (L : ℝ)^(-(1/4 : ℝ))*
        gradCutWeight g.fine x * Real.exp (-s*stepNorm (x-y))) →
      ∀ b ≥ b₀,
        let cf := traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb)
        0 ≤ cf → cf ≤ Ctrace → 1/2 ≤ lambda n b cf →
        let W₀ := planeWeightPush L (g.liftP φ C) W
        let Wb' := planeWeightPush L (gb.liftP φ Cb) Wb
        let D' := correctedWeight g n b cf (g.P φ (planeFold g.fine K))
          (planeFold g.fine W) (planeFold g.fine C) -
          pushWeight L (g.P φ (planeFold g.fine K)) (planeFold g.fine W)
        let W' := fun Y Z => W₀ Y Z + if Y = Z then
          D' ((Periods.square g.coarse g.coarse).proj Y)
            ((Periods.square g.coarse g.coarse).proj Y) else 0
        (∀ Y Z, |W' Y Z-Wb' Y Z| ≤ (L : ℝ)^(-(1/4 : ℝ)) *
          gradCutWeight g.coarse Y * Real.exp (-s*stepNorm (Y-Z))) ∧
        planeFold g.coarse W' = correctedWeight g n b cf (g.P φ (planeFold g.fine K))
          (planeFold g.fine W) (planeFold g.fine C) ∧
        planeFold gb.coarse Wb' =
          pushWeight L (gb.P φ (planeFold gb.fine Kb)) (planeFold gb.fine Wb))
    (g gb : Grid) (φ : ℝ → ℝ) (hφ : IsBump φ) (hgL : g.L = L) (hgbL : gb.L = L)
    (hrem : gb.remainder = 0) (hfine : g.fine ≤ gb.fine)
    (K : Matrix g.X g.X ℝ) (Kbar : Matrix gb.X gb.X ℝ) (κ : Lattice → ℝ)
    (C Cb W Wb : Lattice → Lattice → ℝ)
    (hg : GradPlaneInput g φ K (liftedK g.fine κ K) C a B)
    (hgb : GradPlaneInput gb φ Kbar (convKer κ) Cb a B)
    (hCbper : ∀ x Y z, gb.liftP φ Cb (x+L • z) (Y+z) = gb.liftP φ Cb x Y)
    (hκ : Summable fun z => |κ z|)
    (hstrip : StripBound L α A D rate K (planeFold g.fine (convKer κ)))
    (hcmp : Stiff.PredictionComparison g gb φ C Cb α a Bp)
    (inv : LevelInv s L g.fine W Wb)
    (hWbinv : ∀ x y z, Wb (x+z) (y+z) = Wb x y)
    (hWbsymm : ∀ x y, Wb x y = Wb y x)
    (hWbsum : ∀ x, HasSum (Wb x) 1)
    (hWbs : ∀ x, Summable (fun y => Real.exp (aW*stepNorm (x-y))*|Wb x y|))
    (hWbb : ∀ x, (∑' y, Real.exp (aW*stepNorm (x-y))*|Wb x y|) ≤ BW)
    (b c : ℝ) (hb : b₀ ≤ b)
    (hc : traceMean (planeFold gb.fine Wb) (gb.C φ Kbar) = c)
    (hc0 : 0 ≤ c) (hc1 : c ≤ Ctrace) (hlam : 1/2 ≤ lambda n b c)
    (Wf : Matrix g.X g.X ℝ) (hWf : planeFold g.fine W = Wf) :
    let D' := correctedWeight g n b c (g.P φ K) Wf (g.C φ K) - pushWeight L (g.P φ K) Wf
    let W' := fun Y Z => planeWeightPush L (g.liftP φ C) W Y Z + if Y = Z then
      D' ((Periods.square g.coarse g.coarse).proj Y)
        ((Periods.square g.coarse g.coarse).proj Y) else 0
    LevelInv s L g.coarse W' (planeWeightPush L (gb.liftP φ Cb) Wb) ∧
      planeFold g.coarse W' = correctedWeight g n b c (g.P φ K) Wf (g.C φ K) := by
  intro D' W'
  subst hgL
  obtain ⟨hleg, -, hCper, hK, -, -, hpred, -, hC, -, -⟩ := id hg
  have hKbar : Kbar = planeFold gb.fine (convKer κ) := hgb.2.2.2.1
  have hCbar : planeFold gb.fine Cb = gb.C φ Kbar := hgb.2.2.2.2.2.2.2.2.1
  have hg' : GradPlaneInput g φ (planeFold g.fine (liftedK g.fine κ K))
      (liftedK g.fine κ K) C a B := by rwa [← hK]
  have hgb' : GradPlaneInput gb φ (planeFold gb.fine (convKer κ)) (convKer κ) Cb a B := by
    rwa [← hKbar]
  have hconv : ∀ x y z, convKer κ (x+z) (y+z) = convKer κ x y := by
    intro x y z
    simp only [convKer, add_sub_add_right_eq_sub]
  have hκ' : Summable fun z => |convKer κ 0 z| := by simpa only [convKer, sub_zero] using hκ
  have hcf : traceMean (planeFold gb.fine Wb) (planeFold gb.fine Cb) = c := by rw [hCbar, hc]
  have h := hstep g gb φ hφ rfl hgbL hrem hfine (liftedK g.fine κ K) (convKer κ) C Cb W Wb
    hg' hgb' hconv hκ' hCbper (lifted_difference g hA hD K κ hstrip) hcmp inv.period hWbinv
    (fun x y => ⟨inv.symm x y, hWbsymm x y⟩) hWbsum (fun x => ⟨hWbs x, hWbb x⟩) inv.near b hb
  simp only [hcf, ← hK, hC, hWf] at h
  obtain ⟨hnear, hfold, -⟩ := h hc0 hc1 hlam
  refine ⟨⟨?_, ?_, hnear⟩, hfold⟩
  · intro x y z
    have hpush := planeWeightPush_shift g.L (g.liftP φ C) W (g.fine • z) (g.coarse • z)
      (fun u v => liftP_shift g φ C hCper u v z) (fun u v => inv.period u v z) x y
    have hproj : (Periods.square g.coarse g.coarse).proj (x + g.coarse • z) =
        (Periods.square g.coarse g.coarse).proj x := by
      rw [map_add, PredFinite.square_proj_nsmul, add_zero]
    simp only [W', hpush, hproj, add_left_inj]
  · intro x y
    have hP : ∀ u Y, |g.liftP φ C u Y| ≤ B * Real.exp (-a * stepNorm (g.liftIndex u - Y)) := by
      intro u Y
      exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans
        (hpred u Y 0)
    have hWabs := near_abs_le (le_of_lt (by have := hleg.2.1; omega : 1 < g.L)) hsa inv
      hWbs hWbb
    have hsymm := planeWeightPush_symm g.L (g.liftP φ C) W inv.symm
      (fun Y Z => summable_push_terms g hleg ha hs0 _ W hP hWabs Y Z) x y
    by_cases hxy : x = y
    · rw [hxy]
    · simp only [W', hsymm, ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

end GradIrregularWeights

open GradIrregularWeights in
/-- l.grad.weights on the irregular grid, from the strip step and the fold bounds. -/
theorem GradIrregularWeights.proof_of (step : GradWeightStripStep.Stmt)
    (fold : GradWeightFoldBounds.Stmt) : GradIrregularWeights.Stmt := by
  intro n hn φ hφ a B A D α rate aW BW Bp ha hB hA hD hα hrate haW hBW hBp
  obtain ⟨s, hs0, hsa, L₁, hL₁, hstep⟩ :=
    step n hn a B A D α rate aW BW Bp ha hB hA hD hα hrate haW hBW hBp
  obtain ⟨aF, Cstar, haF, hCstar, L₂, -, hfold⟩ := fold s BW hs0 hBW
  refine ⟨min aF s, Cstar, lt_min haF hs0, hCstar, max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL Ctrace hCtrace
  obtain ⟨b₀, hb₀, hstepL⟩ := hstep L ((le_max_left _ _).trans hL) Ctrace hCtrace
  refine ⟨b₀, hb₀, ?_⟩
  intro S hS hn' hL' hH b hb I Ib κ C Cb hin Wbar hWbar W Wplane
  have hmain : ∀ i : Fin (S.J+1), letI := S.levelNeZero hS false i
      LevelInv s L (S.sideAt false i) (Wplane i) (Wbar i) ∧
        planeFold (S.sideAt false i) (Wplane i) = W i ∧ (W i)ᵀ = W i := by
    intro i
    induction i using Fin.induction with
    | zero => exact ⟨levelInv_one _ _ _, planeFold_kerOne _, Matrix.transpose_one⟩
    | succ i ih =>
      obtain ⟨inv, hf, ht⟩ := ih
      obtain ⟨hfine, hrem, hg, hgb, hCbper, hκ, hstrip, hcmp, hc0, hc1, hlam⟩ := hin i
      obtain ⟨-, hWbinv, hWbsymm, hWbrow⟩ := hWbar i.castSucc
      have hbi : b₀ ≤ b i.val := hH.trans (hb i.val i.isLt.le)
      let := S.levelNeZero hS true i.castSucc
      have hc : traceMean (planeFold (S.grid hS true i).fine (Wbar i.castSucc))
          ((S.grid hS true i).C φ (Ib i).K) = referenceTrace S hS φ Ib i := by
        unfold referenceTrace
        rw [← (hWbar i.castSucc).1]
        rfl
      have h := level_step (n := n) ha hA.le hD.le hs0 hsa.le hstepL
        (S.grid hS false i) (S.grid hS true i) φ hφ hL' hL' hrem hfine
        (I i).K (Ib i).K (κ i.castSucc) (C i) (Cb i) (Wplane i.castSucc) (Wbar i.castSucc)
        hg hgb hCbper hκ hstrip hcmp inv hWbinv hWbsymm (fun x => (hWbrow x).1)
        (fun x => (hWbrow x).2.1) (fun x => (hWbrow x).2.2) (b i.val)
        (referenceTrace S hS φ Ib i) hbi hc hc0 hc1 hlam (W i.castSucc) hf
      subst hn' hL'
      have hW : W i.succ = correctedWeight (S.grid hS false i) S.n (b i.val)
          (referenceTrace S hS φ Ib i) ((S.grid hS false i).P φ (I i).K) (W i.castSucc)
          ((S.grid hS false i).C φ (I i).K) := by
        rfl
      let p := (Periods.square (S.grid hS false i).coarse (S.grid hS false i).coarse).proj
      have hP : Wplane i.succ = fun Y Z =>
          planeWeightPush S.L ((S.grid hS false i).liftP φ (C i)) (Wplane i.castSucc) Y Z +
            if Y = Z then
              W i.succ (p Y) (p Y) -
                pushWeight S.L ((S.grid hS false i).P φ (I i).K) (W i.castSucc) (p Y) (p Y)
            else 0 := by
        funext Y Z
        simp only [Wplane, irregularPlaneWeights, Fin.induction_succ]
        split_ifs <;> rfl
      have hB' : Wbar i.succ =
          planeWeightPush S.L ((S.grid hS true i).liftP φ (Cb i)) (Wbar i.castSucc) := by
        simp only [Wbar, referencePlaneWeights, Fin.induction_succ]
      rw [hP, hB', hW]
      exact ⟨h.1, h.2, correctedWeight_transpose _ _ _ _ _ _ _ ht⟩
  intro i
  let := S.levelNeZero hS false i
  obtain ⟨inv, hf, ht⟩ := hmain i
  have hrate' (x y : Lattice) : Real.exp (-s * stepNorm (x-y)) ≤
      Real.exp (-min aF s * stepNorm (x-y)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
      (Nat.cast_nonneg _))
  refine ⟨hf, ht, fun x y => (inv.near x y).trans ?_, fun x => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hrate' x y)
      (mul_nonneg (by positivity) (by unfold gradCutWeight; positivity))
  have hR : 3 ≤ S.sideAt false i :=
    hS.2.2.2.2.2.2.2.2.1 false i (Nat.lt_succ_iff.mp i.isLt)
  have href : ∀ x, HasSum (Wbar i x) 1 ∧
      Summable (fun y => Real.exp (s*stepNorm (x-y))*|Wbar i x y|) ∧
      (∑' y, Real.exp (s*stepNorm (x-y))*|Wbar i x y|) ≤ BW := by
    intro x
    have h := (hWbar i).2.2.2 x
    exact ⟨h.1, reference_row_mono hsa.le x h.2.1 h.2.2⟩
  have h := hfold L ((le_max_right _ _).trans hL) (S.sideAt false i) hR (Wplane i) (Wbar i)
    href inv.near x
  rw [hf] at h
  refine ⟨le_trans (Finset.sum_le_sum fun y _ => ?_) h.1, h.2⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))) (abs_nonneg _)

end SigmaModel

end
