module

public import SigmaModel.Defs.Drift.Map
import SigmaModel.Proofs.Obs.Fold.NormalEquations
import SigmaModel.Proofs.Obs.Fold.Periodisation
import SigmaModel.Proofs.Obs.Fold.SquareAverage

/-!
For `DriftPlaneMap`, the scalar Schur complement on a square quotient is the fold
of the plane complement (L2250, L2302, L2317–2326).
-/

public section

open scoped Matrix

namespace SigmaModel.DriftPlaneMap

open ObsFold

private theorem conv_abs_of_summable {κ : Lattice → ℝ} (hκ : Summable fun x => |κ x|) :
    AbsBound (convKer κ) := by
  let B := ∑' x, |κ x|
  have hB : 0 ≤ B := tsum_nonneg fun x => abs_nonneg (κ x)
  refine ⟨B, B, hB, hB, ?_, ?_⟩
  · intro x
    let e := Equiv.subRight x
    simpa [convKer, B, Real.norm_eq_abs, Function.comp_def, e] using
      And.intro (e.summable_iff.mpr hκ) (e.tsum_eq (fun y => |κ y|)).le
  · intro y
    let e := (Equiv.neg Lattice).trans (Equiv.addLeft y)
    have he (x : Lattice) : e x = y - x := rfl
    simpa only [zero_mul, Real.exp_zero, one_mul, convKer, Real.norm_eq_abs, Function.comp_apply,
      Function.comp_def, he, B] using
      And.intro (e.summable_iff.mpr hκ) (e.tsum_eq (fun x => |κ x|)).le

private theorem covariance_translate {g : StepGrid} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsLawful) (hH : AbsBound (g.precision κ))
    (hC : g.IsCovariance κ C) (Z x y : Lattice) :
    C (x + g.mat *ᵥ Z) (y + g.mat *ᵥ Z) = C x y := by
  let a := g.mat *ᵥ Z
  let D (x y : Lattice) := C (x + a) (y + a)
  let e : Lattice ≃ Lattice := Equiv.addRight a
  have he_apply (u : Lattice) : e u = u + a := rfl
  have hD : AbsBound D := by
    obtain ⟨r, c, hr, hc, hb⟩ := cov_abs hC
    refine ⟨r, c, hr, hc, ?_, ?_⟩
    · intro x
      simpa only [D, he_apply, Function.comp_def] using
        And.intro (e.summable_iff.mpr (hb.1 (x + a)).1)
          ((e.tsum_eq _).le.trans (hb.1 (x + a)).2)
    · intro y
      simpa only [D, he_apply, Function.comp_def] using
        And.intro (e.summable_iff.mpr (hb.2 (y + a)).1)
          ((e.tsum_eq _).le.trans (hb.2 (y + a)).2)
  have hshift (x y : Lattice) :
      g.precision κ (x + a) (y + a) = g.precision κ x y := by
    simp only [a, StepGrid.precision, convKer, add_sub_add_right_eq_sub, hg.index_add,
      add_left_inj, avg_translate]
  have hleft : kerMul D (g.precision κ) = kerOne := by
    funext x y
    calc
      kerMul D (g.precision κ) x y =
          kerMul C (g.precision κ) (x + a) (y + a) := by
        conv_rhs => rw [kerMul, ← e.tsum_eq]
        exact tsum_congr fun z => by simp only [D, he_apply, hshift]
      _ = kerOne x y := by rw [hC.left]; simp [kerOne]
  have he : D = C := calc
    D = kerMul D kerOne := (kerMul_one_right D).symm
    _ = kerMul D (kerMul (g.precision κ) C) := by rw [hC.right]
    _ = kerMul (kerMul D (g.precision κ)) C := (kerMul_assoc hD hH (cov_abs hC)).symm
    _ = C := by rw [hleft, kerMul_one_left]
  exact congrFun (congrFun he x) y

private theorem next_eq_of_summable {g : StepGrid} {κ : Lattice → ℝ}
    {C : Lattice → Lattice → ℝ} (hg : g.IsLawful) (hH : AbsBound (g.precision κ))
    (hc : g.IsCovariance κ C) (Y Z : Lattice) :
    kerMul g.avg (g.pred C) Y Z = kerOne Y Z - convKer (g.nextForm C) Y Z := by
  classical
  have hP (k : Lattice) : g.pred C (g.mat *ᵥ Y + k) Z = g.pred C k (Z - Y) := by
    unfold StepGrid.pred
    apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.mulVec_sub]
    have h := covariance_translate hg hH hc Y k ((g.mat *ᵥ Z - g.mat *ᵥ Y) + u)
    rw [show (g.mat *ᵥ Z - g.mat *ᵥ Y) + u + g.mat *ᵥ Y = g.mat *ᵥ Z + u by abel,
      add_comm k] at h
    exact congrArg (· * g.weight u) h
  let e := Equiv.addLeft (g.mat *ᵥ Y)
  have he (k : Lattice) : g.avg Y (e k) = g.weight k := by simp [e, StepGrid.avg]
  have hpos (k : Lattice) (hk : k ∉ g.block) : g.weight k = 0 := by
    have hz : g.index k ≠ 0 := fun h => hk ((mem_block hg k).mpr h)
    simp [StepGrid.weight, StepGrid.rawWeight, hz]
  rw [kerMul, ← e.tsum_eq]
  change (∑' k, g.avg Y (e k) * g.pred C (g.mat *ᵥ Y + k) Z) = _
  rw [tsum_congr (fun k => by rw [he, hP]), tsum_eq_sum (s := g.block)]
  · by_cases h : Y = Z
    · subst Z
      simp [kerOne, convKer, StepGrid.nextForm]
    · have h' : Z - Y ≠ 0 := fun hz => h (sub_eq_zero.mp hz).symm
      simp [kerOne, convKer, StepGrid.nextForm, h, h']
  · intro k hk
    rw [hpos k hk, zero_mul]

private theorem kerMul_eq_matrix {X Y Z : Type} [Fintype Y]
    (A : Matrix X Y ℝ) (B : Matrix Y Z ℝ) : kerMul A B = A * B := by
  funext x z
  exact tsum_fintype _

private theorem kerOne_eq_matrix {X : Type} [DecidableEq X] :
    (kerOne : X → X → ℝ) = (1 : Matrix X X ℝ) := by
  funext x y
  rw [Matrix.one_apply]
  unfold kerOne
  split_ifs <;> rfl

theorem schur_fold (φ : ℝ → ℝ) (L s : ℕ) [NeZero L] [NeZero s]
    {A : ℕ → ℝ} {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : (ordinaryGrid φ L).IsRegular A) (hκ : Summable fun x => |κ x|)
    (hc : (ordinaryGrid φ L).IsCovariance κ C) :
    let g := ordinaryGrid φ L
    let P := Periods.square (L * s) (L * s)
    let P' := Periods.square s s
    let K : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ :=
      foldKernel P.lift P.proj (convKer κ)
    let Q : Matrix (Site s s) (Site (L * s) (L * s)) ℝ := foldKernel P'.lift P.proj g.avg
    1 - Q * (K + Qᵀ * Q)⁻¹ * Qᵀ = foldKernel P'.lift P'.proj (convKer (g.nextForm C)) := by
  let g := ordinaryGrid φ L
  let P := Periods.square (L * s) (L * s)
  let P' := Periods.square s s
  let K := convKer κ
  let Q := g.avg
  let Q' := g.pred C
  let u : P'.proj.ker →+ Lattice := P'.proj.ker.subtype
  let v : P'.proj.ker →+ Lattice :=
    { toFun := fun z => g.mat *ᵥ z.val
      map_zero' := Matrix.mulVec_zero _
      map_add' := fun x y => Matrix.mulVec_add g.mat x.val y.val }
  let KF : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ :=
    foldKernel P.lift P.proj K
  let CF : Matrix (Site (L * s) (L * s)) (Site (L * s) (L * s)) ℝ :=
    foldKernel P.lift P.proj C
  let QF : Matrix (Site s s) (Site (L * s) (L * s)) ℝ := foldKernel P'.lift P.proj Q
  have hu (x : Lattice) : P'.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hv (x : Lattice) : P.proj x = 0 ↔ x ∈ Set.range v := by
    refine (square_coarse φ L s x).trans ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
  have hQ : AbsBound Q := avg_abs hg
  have hC : AbsBound C := cov_abs hc
  have hK : AbsBound K := conv_abs_of_summable hκ
  have hH : AbsBound (g.precision κ) := by
    rw [precision_eq hg.lawful]
    exact hK.add (hQ.transpose.mul hQ).2
  have hQinv (z : P'.proj.ker) (Y x : Lattice) : Q (u z + Y) (v z + x) = Q Y x := by
    change g.avg (z.val + Y) (g.mat *ᵥ z.val + x) = _
    rw [add_comm z.val, add_comm (g.mat *ᵥ z.val), avg_translate]
  have hCinv (z : P'.proj.ker) (x y : Lattice) : C (v z + x) (v z + y) = C x y := by
    change C (g.mat *ᵥ z.val + x) (g.mat *ᵥ z.val + y) = _
    rw [add_comm (g.mat *ᵥ z.val) x, add_comm (g.mat *ᵥ z.val) y,
      covariance_translate hg.lawful hH hc]
  have hQtF : foldKernel P.lift P'.proj (kerT Q) = QFᵀ :=
    fold_avg_transpose hg.lawful P P' (square_coarse φ L s)
  have hHF : foldKernel P.lift P.proj (g.precision κ) = KF + QFᵀ * QF := by
    rw [precision_eq hg.lawful, fold_add P P hK (hQ.transpose.mul hQ).2,
      fold_mul P P' P u v hu hv hQ.transpose hQ hQinv, hQtF]
    apply Matrix.ext
    intro x y
    have he := congrFun (congrFun (kerMul_eq_matrix QFᵀ QF) x) y
    exact congrArg (KF x y + ·) he
  have hCF : CF = (KF + QFᵀ * QF)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    have h := fold_mul P P P v v hv hv hH hC hCinv
    change foldKernel P.lift P.proj (kerMul (g.precision κ) C) = _ at h
    rw [hc.right, fold_one, hHF] at h
    exact (kerMul_eq_matrix (KF + QFᵀ * QF) CF).symm.trans (h.symm.trans kerOne_eq_matrix)
  have hp : Q' = kerMul C (kerT Q) := pred_eq hg.lawful
  have hP : AbsBound Q' := hp ▸ (hC.mul hQ.transpose).2
  have hPinv (z : P'.proj.ker) (x Y : Lattice) : Q' (v z + x) (u z + Y) = Q' x Y := by
    rw [hp]
    let e : Lattice ≃ Lattice := Equiv.addLeft (v z)
    change (∑' j, C (v z + x) j * Q (u z + Y) j) = ∑' j, C x j * Q Y j
    rw [← e.tsum_eq (fun j => C (v z + x) j * Q (u z + Y) j)]
    exact tsum_congr fun j => by
      change C (v z + x) (v z + j) * Q (u z + Y) (v z + j) = _
      rw [hCinv, hQinv]
  have hPF : foldKernel P.lift P'.proj Q' = CF * QFᵀ := by
    rw [hp, fold_mul P P P' v u hv hu hC hQ.transpose (fun z x Y => hQinv z Y x), hQtF]
    exact kerMul_eq_matrix CF QFᵀ
  have hn : convKer (g.nextForm C) = fun Y Z => kerOne Y Z - kerMul Q Q' Y Z := by
    funext Y Z
    have h := next_eq_of_summable hg.lawful hH hc Y Z
    change kerMul Q Q' Y Z = kerOne Y Z - convKer (g.nextForm C) Y Z at h
    linarith
  change 1 - QF * (KF + QFᵀ * QF)⁻¹ * QFᵀ =
    foldKernel P'.lift P'.proj (convKer (g.nextForm C))
  rw [hn, fold_sub P' P' absBound_one (hQ.mul hP).2, fold_one, kerOne_eq_matrix,
    fold_mul P' P P' v u hv hu hQ hP hPinv, hPF, hCF, Matrix.mul_assoc]
  apply Matrix.ext
  intro x y
  have he := congrFun (congrFun (kerMul_eq_matrix QF ((KF + QFᵀ * QF)⁻¹ * QFᵀ)) x) y
  exact congrArg ((1 : Matrix (Site s s) (Site s s) ℝ) x y - ·) he.symm

end SigmaModel.DriftPlaneMap

