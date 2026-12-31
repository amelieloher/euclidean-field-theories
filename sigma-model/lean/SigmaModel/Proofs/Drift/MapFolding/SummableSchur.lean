module

public import SigmaModel.Proofs.Drift.MapFolding.SchurFold
import SigmaModel.Proofs.Obs.Fold.Periodisation

/-!
# Exact scalar folding on the strip neighbourhood

L2238 and L2435. The normal-equation argument only uses absolute
summability of the perturbed scalar kernel. The translation proof is
adapted from the sigma-model repository's
`SigmaModel/Proofs/Obs/Fold/NormalEquations.lean`.
-/

public section

open scoped Matrix

namespace SigmaModel.DriftMapFold

open ObsFold

private theorem summable_conv_abs {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|) :
    AbsBound (convKer κ) := by
  have hs : Summable (fun x => ‖κ x‖) := by simpa only [Real.norm_eq_abs] using hκ
  let B := ∑' x, ‖κ x‖
  have hB : 0 ≤ B := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · intro x
    let e : Lattice ≃ Lattice := Equiv.subRight x
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, e,
      Equiv.subRight_apply] using
      And.intro (e.summable_iff.mpr hs) (e.tsum_eq (fun z => ‖κ z‖)).le
  · intro y
    let e : Lattice ≃ Lattice := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := by simp [e, sub_eq_add_neg]
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Function.comp_def, he] using
      And.intro (e.summable_iff.mpr hs) (e.tsum_eq (fun z => ‖κ z‖)).le

variable {g : StepGrid} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}

private theorem avg_row_sum (hg : g.IsLawful) (Y : Lattice) (f : Lattice → ℝ) :
    (∑' x, f x * g.avg Y x) =
      ∑ k ∈ g.block, f (g.mat *ᵥ Y + k) * g.weight k := by
  let e : Lattice ≃ Lattice := Equiv.addLeft (g.mat *ᵥ Y)
  rw [← e.tsum_eq (fun x => f x * g.avg Y x)]
  have h (k : Lattice) : g.avg Y (e k) = g.weight k := by
    have hd : e k - g.mat *ᵥ Y = k := by simp [e]
    rw [StepGrid.avg, hd]
  simp only [h]
  refine tsum_eq_sum (fun k hk => ?_)
  have hi : g.index k ≠ 0 := fun hz => hk ((mem_block hg k).mpr hz)
  simp [StepGrid.weight, StepGrid.rawWeight, hi]

private theorem precision_translate (hg : g.IsLawful) (Z x y : Lattice) :
    g.precision κ (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = g.precision κ x y := by
  simp only [StepGrid.precision, convKer, add_sub_add_right_eq_sub, hg.index_add,
    add_left_inj, avg_translate]

private theorem shift_mul (t : Lattice) (K J : Lattice → Lattice → ℝ) (x z : Lattice) :
    kerMul (fun x y => K (x + t) (y + t)) (fun y z => J (y + t) (z + t)) x z =
      kerMul K J (x + t) (z + t) :=
  (Equiv.addRight t).tsum_eq fun y => K (x + t) y * J y (z + t)

private theorem shift_abs (C : Lattice → Lattice → ℝ) (t : Lattice) (h : AbsBound C) :
    AbsBound (fun x y => C (x + t) (y + t)) := by
  obtain ⟨r, c, hr, hc, hb⟩ := h
  refine ⟨r, c, hr, hc, ?_⟩
  simp only [Bg.KernelBound, zero_mul, Real.exp_zero, one_mul] at hb ⊢
  let e : Lattice ≃ Lattice := Equiv.addRight t
  constructor
  · intro x
    have he : Summable ((fun y => ‖C (x + t) y‖) ∘ e) :=
      e.summable_iff.mpr (hb.1 (x + t)).1
    exact ⟨he, (e.tsum_eq (fun y => ‖C (x + t) y‖)).le.trans (hb.1 (x + t)).2⟩
  · intro y
    have he : Summable ((fun x => ‖C x (y + t)‖) ∘ e) :=
      e.summable_iff.mpr (hb.2 (y + t)).1
    exact ⟨he, (e.tsum_eq (fun x => ‖C x (y + t)‖)).le.trans (hb.2 (y + t)).2⟩

theorem covariance_block_translate_right (hg : g.IsLawful) (hκ : AbsBound (g.precision κ))
    (hc : g.IsCovariance κ C)
    (Z x y : Lattice) : C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y := by
  classical
  let t := g.mat *ᵥ Z
  let D (x y : Lattice) := C (x + t) (y + t)
  have hD : AbsBound D := shift_abs C t (cov_abs hc)
  have hleft : kerMul D (g.precision κ) = kerOne := by
    funext x y
    have he : (fun u v => g.precision κ (u + t) (v + t)) = g.precision κ :=
      funext fun u => funext fun v => precision_translate hg Z u v
    rw [← he]
    change kerMul (fun u v => C (u + t) (v + t))
      (fun u v => g.precision κ (u + t) (v + t)) x y = _
    rw [shift_mul]
    simp [hc.left, kerOne]
  have he : D = C := calc
    D = kerMul D kerOne := (kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hc.right]
    _ = kerMul (kerMul D (g.precision κ)) C :=
      (kerMul_assoc hD hκ (cov_abs hc)).symm
    _ = C := by rw [hleft, kerMul_one_left]
  exact congrFun (congrFun he x) y

private theorem next_eq_summable (hg : g.IsLawful) (hκ : AbsBound (g.precision κ))
    (hc : g.IsCovariance κ C)
    (Y Z : Lattice) : kerMul g.avg (g.pred C) Y Z =
      kerOne Y Z - convKer (g.nextForm C) Y Z := by
  classical
  have hP (k : Lattice) : g.pred C (g.mat *ᵥ Y + k) Z = g.pred C k (Z - Y) := by
    unfold StepGrid.pred
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.mulVec_sub]
    have h := covariance_block_translate_right hg hκ hc Y k ((g.mat *ᵥ Z - g.mat *ᵥ Y) + u)
    have he : g.mat *ᵥ Z - g.mat *ᵥ Y + u + g.mat *ᵥ Y = g.mat *ᵥ Z + u := by abel
    rw [he, add_comm k] at h
    exact congrArg (· * g.weight u) h
  have hh := avg_row_sum (g := g) hg Y (fun x => g.pred C x Z)
  simp only [mul_comm (g.pred C _ _), hP] at hh
  change kerMul g.avg (g.pred C) Y Z = _ at hh
  rw [hh]
  have he : (Z - Y = 0) ↔ Y = Z := by rw [sub_eq_zero, eq_comm]
  simp only [convKer, StepGrid.nextForm, kerOne, he]
  by_cases h : Y = Z <;> simp [h]

private theorem kerMul_matrix {X Y Z : Type} [Fintype Y]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) :
    kerMul A B = A * B := by
  funext x z
  exact tsum_fintype _

private theorem kerOne_matrix {X : Type} [DecidableEq X] :
    (kerOne : Matrix X X ℝ) = (1 : Matrix X X ℝ) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.one_apply]
  unfold kerOne
  split_ifs <;> rfl

/-- The normal-equation folds use absolute convergence for general compatible periods. -/
theorem fold_summable_step {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {g : StepGrid} {A : ℕ → ℝ} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsRegular A) (hκ : Summable fun x => |κ x|)
    (hc : g.IsCovariance κ C) (P : Periods X) (U : Periods Y) (hPU : P.IsCoarse g U) :
    let Q := driftAverageMatrix g P U
    let KF : Matrix X X ℝ := foldKernel P.lift P.proj (convKer κ)
    let CF : Matrix X X ℝ := foldKernel P.lift P.proj C
    CF = (KF + Qᵀ * Q)⁻¹ ∧
    (foldKernel P.lift U.proj (g.pred C) : Matrix X Y ℝ) = CF * Qᵀ ∧
    (1 - Q * CF * Qᵀ : Matrix Y Y ℝ) =
      foldKernel U.lift U.proj (convKer (g.nextForm C)) := by
  classical
  dsimp only
  let H := g.precision κ
  let K := convKer κ
  let K' := convKer (g.nextForm C)
  let Q := g.avg
  let B := g.pred C
  let W : Lattice →+ Lattice := ⟨⟨fun x => g.mat *ᵥ x, Matrix.mulVec_zero _⟩,
    Matrix.mulVec_add _⟩
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let p := W.comp u
  let KF : Matrix X X ℝ := foldKernel P.lift P.proj K
  let CF : Matrix X X ℝ := foldKernel P.lift P.proj C
  let QF := driftAverageMatrix g P U
  change CF = (KF + QFᵀ * QF)⁻¹ ∧
    (foldKernel P.lift U.proj B : Matrix X Y ℝ) = CF * QFᵀ ∧
    (1 - QF * CF * QFᵀ : Matrix Y Y ℝ) = foldKernel U.lift U.proj K'
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hP (x : Lattice) : P.proj x = 0 ↔ x ∈ Set.range p := by
    refine (hPU x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hQ : AbsBound Q := avg_abs hg
  have hC : AbsBound C := cov_abs hc
  have hK : AbsBound K := summable_conv_abs hκ
  have hH : AbsBound H := by
    change AbsBound (g.precision κ)
    rw [precision_eq hg.lawful]
    exact hK.add (hQ.transpose.mul hQ).2
  have hQinv (γ : U.proj.ker) (Y x : Lattice) : Q (u γ + Y) (p γ + x) = Q Y x := by
    change g.avg (γ.val + Y) (g.mat *ᵥ γ.val + x) = _
    rw [add_comm γ.val, add_comm (g.mat *ᵥ γ.val), avg_translate]
  have hCInv (γ : U.proj.ker) (x y : Lattice) : C (p γ + x) (p γ + y) = C x y := by
    change C (g.mat *ᵥ γ.val + x) (g.mat *ᵥ γ.val + y) = _
    rw [add_comm (g.mat *ᵥ γ.val) x, add_comm (g.mat *ᵥ γ.val) y,
      covariance_block_translate_right hg.lawful hH hc]
  have hQF : foldKernel U.lift P.proj Q = QF := fold_average hg.lawful P U
  have hQtF : foldKernel P.lift U.proj (kerT Q) = QFᵀ := by
    rw [fold_avg_transpose hg.lawful P U hPU, hQF]
    rfl
  have hHF : foldKernel P.lift P.proj H = KF + QFᵀ * QF := by
    change foldKernel P.lift P.proj (g.precision κ) = _
    rw [precision_eq hg.lawful, fold_add P P hK (hQ.transpose.mul hQ).2,
      fold_mul P U P u p hU hP hQ.transpose hQ hQinv, hQtF, hQF, kerMul_matrix]
    rfl
  have hCF : CF = (KF + QFᵀ * QF)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have h := fold_mul P P P p p hP hP hH hC hCInv
    change foldKernel P.lift P.proj (kerMul (g.precision κ) C) = _ at h
    rw [hc.right, fold_one, hHF] at h
    exact (kerMul_matrix (KF + QFᵀ * QF) CF).symm.trans (h.symm.trans kerOne_matrix)
  have hB : B = kerMul C (kerT Q) := pred_eq hg.lawful
  have hBF : foldKernel P.lift U.proj B = CF * QFᵀ := by
    rw [hB, fold_mul P P U p u hP hU hC hQ.transpose (fun γ x Y => hQinv γ Y x), hQtF]
    exact kerMul_matrix CF QFᵀ
  refine ⟨hCF, hBF, ?_⟩
  have hBInv (γ : U.proj.ker) (x Y : Lattice) : B (p γ + x) (u γ + Y) = B x Y := by
    rw [hB]
    let e : Lattice ≃ Lattice := Equiv.addLeft (p γ)
    change (∑' z, C (p γ + x) z * Q (u γ + Y) z) = ∑' z, C x z * Q Y z
    rw [← e.tsum_eq (fun z => C (p γ + x) z * Q (u γ + Y) z)]
    exact tsum_congr fun z => by
      change C (p γ + x) (p γ + z) * Q (u γ + Y) (p γ + z) = _
      rw [hCInv, hQinv]
  have hNext : K' = fun Y Z => kerOne Y Z - kerMul Q B Y Z := by
    funext Y Z
    have h := next_eq_summable hg.lawful hH hc Y Z
    change kerMul Q B Y Z = kerOne Y Z - K' Y Z at h
    linarith
  have hBAbs : AbsBound B := hB ▸ (hC.mul hQ.transpose).2
  rw [hNext, fold_sub U U absBound_one (hQ.mul hBAbs).2, fold_one, kerOne_matrix,
    fold_mul U P U p u hP hU hQ hBAbs hBInv, hQF, hBF, kerMul_matrix, Matrix.mul_assoc]
  apply Matrix.ext
  intro x y
  exact Matrix.sub_apply _ _ _ _

variable {A : ℕ → ℝ}

theorem covariance_block_translate (hg : g.IsRegular A) (hκ : Summable fun x => |κ x|)
    (hc : g.IsCovariance κ C) (a x z : Lattice) :
    C (g.mat *ᵥ a + x) (g.mat *ᵥ a + z) = C x z := by
  have hH : AbsBound (g.precision κ) := by
    rw [precision_eq hg.lawful]
    exact (summable_conv_abs hκ).add ((avg_abs hg).transpose.mul (avg_abs hg)).2
  rw [add_comm _ x, add_comm _ z]
  exact covariance_block_translate_right hg.lawful hH hc a x z

theorem prediction_block_translate (hg : g.IsRegular A) (hκ : Summable fun x => |κ x|)
    (hc : g.IsCovariance κ C) (a x y : Lattice) :
    g.pred C (g.mat *ᵥ a + x) (a + y) = g.pred C x y := by
  unfold StepGrid.pred
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mulVec_add, add_assoc, covariance_block_translate hg hκ hc]

end SigmaModel.DriftMapFold
