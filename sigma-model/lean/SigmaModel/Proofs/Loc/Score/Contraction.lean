module

public import SigmaModel.Statements.Loc.ChordScore
public import SigmaModel.Proofs.Obs.Fold.Periodisation
public import SigmaModel.Proofs.Obs.Fold.NormalEquations
public import SigmaModel.Proofs.Obs.Fold.SquareAverage
public import SigmaModel.Proofs.Obs.Fold.FoldBound
public import SigmaModel.Proofs.Obs.Loads.Distance
public import SigmaModel.Proofs.Obs.TorusStep.Distance
import Mathlib.Tactic.LinearCombination

/-! The free covariance contraction in `LocChordScore`, L3072–L3076. -/

public section

open scoped Matrix

namespace SigmaModel.LocScore

open ObsFold

private def gridLinear (g : StepGrid) : Lattice →+ Lattice where
  toFun x := g.mat *ᵥ x
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

/-- The inverse and prediction identities on compatible tori. -/
theorem foldedNormalEquations {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (hTU : T.IsCoarse g U) :
    let Kt := foldKernel T.lift T.proj (convKer κ)
    let Qt := foldKernel U.lift T.proj g.avg
    let Ct := foldKernel T.lift T.proj C
    let Pt := foldKernel T.lift U.proj (g.pred C)
    kerMul Ct (fun x y => Kt x y + kerMul (kerT Qt) Qt x y) = kerOne ∧
      kerMul Ct (kerT Qt) = Pt := by
  dsimp only
  let u : U.proj.ker →+ Lattice := U.proj.ker.subtype
  let t := (gridLinear g).comp u
  have hU (x : Lattice) : U.proj x = 0 ↔ x ∈ Set.range u :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hT (x : Lattice) : T.proj x = 0 ↔ x ∈ Set.range t := by
    refine (hTU x).trans ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
  have hQinv (γ : U.proj.ker) (y x : Lattice) :
      g.avg (u γ + y) (t γ + x) = g.avg y x := by
    change g.avg (γ.val + y) (g.mat *ᵥ γ.val + x) = g.avg y x
    rw [add_comm γ.val, add_comm (g.mat *ᵥ γ.val), avg_translate]
  have hHinv (γ : U.proj.ker) (x y : Lattice) :
      g.precision κ (t γ + x) (t γ + y) = g.precision κ x y := by
    have hi (z : Lattice) : g.index (t γ + z) = g.index z + u γ := by
      rw [add_comm]
      exact hg.lawful.index_add z γ.val
    simp only [StepGrid.precision, convKer, add_sub_add_left_eq_sub, hi, add_left_inj]
    rw [add_comm (g.index x) (u γ), hQinv, hQinv]
  have hQ := avg_abs hg
  have hCt := cov_abs hC
  have hQt := fold_avg_transpose hg.lawful T U hTU
  have hHt := fold_mul T T T t t hT hT hCt (precision_abs hg hκ) hHinv
  rw [hC.left, fold_one, precision_eq hg.lawful,
    fold_add T T (conv_abs hκ) (hQ.transpose.mul hQ).2,
    fold_mul T U T u t hU hT hQ.transpose hQ hQinv, hQt] at hHt
  refine ⟨hHt.symm, ?_⟩
  rw [pred_eq hg.lawful, fold_mul T T U t u hT hU hCt hQ.transpose
    (fun γ x y => hQinv γ y x), hQt]

private theorem sum_mul_kernel {G H I : Type} [Fintype H] [Fintype I]
    (A : G → H → ℝ) (B : H → I → ℝ) (f : I → ℝ) (x : G) :
    (∑ j, A x j * ∑ k, B j k * f k) = ∑ k, kerMul A B x k * f k := by
  simp only [kerMul, tsum_fintype, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Untruncated covariance contraction with the force at L3074. -/
theorem covarianceForce {G H V : Type} [Fintype G] [Fintype H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : G → G → ℝ) (Q : H → G → ℝ) (C : G → G → ℝ) (P : G → H → ℝ)
    (hInv : kerMul C (fun x y => K x y + kerMul (kerT Q) Q x y) = kerOne)
    (hPred : kerMul C (kerT Q) = P) (hSymm : ∀ j k, C j k = C k j)
    (z : G → V) (w : H → V)
    (d : V) (x : G) (y : Option G) :
    (∑ j, locRead x y (C j) * inner ℝ d
      ((∑ k, K j k • z k) + ∑ Y, Q Y j • ((∑ k, Q Y k • z k) - w Y))) =
        inner ℝ d (locRead x y (fun a => z a - ∑ Y, P a Y • w Y)) := by
  classical
  let f : G → ℝ := fun k => inner ℝ d (z k)
  let h : H → ℝ := fun Y => inner ℝ d (w Y)
  have hp (a : G) :
      (∑ j, C j a * inner ℝ d
        ((∑ k, K j k • z k) + ∑ Y, Q Y j • ((∑ k, Q Y k • z k) - w Y))) =
          inner ℝ d (z a - ∑ Y, P a Y • w Y) := by
    have hforce (j : G) :
        inner ℝ d ((∑ k, K j k • z k) +
            ∑ Y, Q Y j • ((∑ k, Q Y k • z k) - w Y)) =
          (∑ k, (K j k + kerMul (kerT Q) Q j k) * f k) -
            ∑ Y, kerT Q j Y * h Y := by
      simp only [inner_add_right, inner_sum, real_inner_smul_right, inner_sub_right,
        mul_sub, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib, ← add_sub_assoc]
      change (∑ k, K j k * f k) + (∑ Y, kerT Q j Y * ∑ k, Q Y k * f k) -
        (∑ Y, kerT Q j Y * h Y) = _
      rw [sum_mul_kernel (kerT Q) Q f j]
    simp only [hforce, hSymm _ a, mul_sub, Finset.sum_sub_distrib]
    rw [sum_mul_kernel C (fun x y => K x y + kerMul (kerT Q) Q x y) f a,
      sum_mul_kernel C (kerT Q) h a, hInv, hPred]
    simp [kerOne, f, h, inner_sub_right, inner_sum, real_inner_smul_right]
  cases y with
  | none => exact hp x
  | some y =>
    simpa only [locRead, sub_mul, Finset.sum_sub_distrib, inner_sub_right] using
      congrArg₂ (fun a b : ℝ => a - b) (hp x) (hp y)

/-- A symmetric kernel which is invariant under lattice periods has a symmetric fold. -/
theorem foldedSymmetric {G : Type} [AddCommGroup G] (T : Periods G)
    (C : Lattice → Lattice → ℝ) (hS : ∀ x y, C x y = C y x)
    (hC : ∀ t, T.proj t = 0 → ∀ x y, C (t + x) (t + y) = C x y) (x y : G) :
    foldKernel T.lift T.proj C x y = foldKernel T.lift T.proj C y x := by
  let e : {z : Lattice // T.proj z = y} ≃ {z : Lattice // T.proj z = x} :=
    { toFun z := ⟨T.lift x + T.lift y - z, by simp [T.proj_lift, z.property]⟩
      invFun z := ⟨T.lift x + T.lift y - z, by simp [T.proj_lift, z.property]⟩
      left_inv z := Subtype.ext (by dsimp; abel)
      right_inv z := Subtype.ext (by dsimp; abel) }
  unfold foldKernel
  rw [← e.tsum_eq]
  refine tsum_congr fun z => ?_
  have ht : T.proj (T.lift y - z.val) = 0 := by simp [T.proj_lift, z.property]
  have hc := hC (T.lift y - z.val) ht z.val (T.lift x)
  rw [sub_add_cancel] at hc
  rw [hS (T.lift x) z.val, ← hc]
  congr 1
  change (T.lift y - z.val) + T.lift x = T.lift x + T.lift y - z.val
  abel

theorem graphDist_le_two_eucl {G : Type} [AddCommGroup G] (T : Periods G)
    (x y : Lattice) :
    (T.graphDist (T.proj x) (T.proj y) : ℝ) ≤ 2 * euclNorm (x - y) := by
  have hd := ObsLoads.graphDist_le T (map_sub T.proj y x)
  rw [← neg_sub, ObsLoads.stepNorm_neg] at hd
  have h₀ := ObsTorus.coord_abs_le (x - y) 0
  have h₁ := ObsTorus.coord_abs_le (x - y) 1
  apply (Nat.cast_le.mpr hd).trans
  simp only [stepNorm, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  linarith

theorem graphDist_le_one_of_adj {G : Type} [AddCommGroup G] (T : Periods G)
    {x y : G} (h : T.Adj x y) : T.graphDist x y ≤ 1 := by
  obtain ⟨j, h | h⟩ := h
  · rw [← ObsLoads.stepNorm_unit j]
    exact ObsLoads.graphDist_le T (by simp [Periods.step, h])
  · rw [ObsLoads.graphDist_symm, ← ObsLoads.stepNorm_unit j]
    exact ObsLoads.graphDist_le T (by simp [Periods.step, h])

@[instance_reducible] private def latticeTranslation {Γ : Type} [AddGroup Γ] (s : Γ →+ Lattice) :
    AddAction Γ Lattice where
  vadd γ x := s γ + x
  zero_vadd x := by change s 0 + x = x; simp
  add_vadd γ δ x := by
    change s (γ + δ) + x = s γ + (s δ + x)
    rw [map_add, add_assoc]

private theorem periodOrbit {Γ G : Type} [AddGroup Γ] [AddCommGroup G]
    (T : Periods G) (s : Γ →+ Lattice) (hs : ∀ x, T.proj x = 0 ↔ x ∈ Set.range s)
    (x y : Lattice) : T.proj x = T.proj y ↔ ∃ γ, s γ + x = y := by
  constructor
  · intro h
    have hz : T.proj (y - x) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨γ, hγ⟩ := (hs _).mp hz
    exact ⟨γ, by rw [hγ, sub_add_cancel]⟩
  · rintro ⟨γ, rfl⟩
    rw [map_add, (hs _).mpr ⟨γ, rfl⟩, zero_add]

theorem covariancePeriodInvariant {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (T : Periods G) (U : Periods H) {g : StepGrid} {A : ℕ → ℝ} {F : FormClass}
    {κ : Lattice → ℝ} {C : Lattice → Lattice → ℝ}
    (hg : g.IsRegular A) (hκ : IsForm F κ) (hC : g.IsCovariance κ C)
    (hTU : T.IsCoarse g U) (t : Lattice) (ht : T.proj t = 0) (x y : Lattice) :
    C (t + x) (t + y) = C x y := by
  obtain ⟨v, _, rfl⟩ := (hTU t).mp ht
  simpa only [add_comm (g.mat *ᵥ v)] using cov_translate hg hκ hC v x y

/-- Folding retains weighted rows and columns, with graph distance in the exponent. -/
theorem foldedGraphBound {G : Type} [AddCommGroup G] (T : Periods G)
    {C : Lattice → Lattice → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hC : ∀ t, T.proj t = 0 → ∀ x y, C (t + x) (t + y) = C x y)
    (hB : KernelLe (fun x y => euclNorm (x - y)) a C B B) :
    KernelLe (fun x y => (T.graphDist x y : ℝ)) (a / 2)
      (foldKernel T.lift T.proj C) B B := by
  let t : T.proj.ker →+ Lattice := T.proj.ker.subtype
  let : AddAction T.proj.ker Lattice := latticeTranslation t
  have hT (x : Lattice) : T.proj x = 0 ↔ x ∈ Set.range t :=
    ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hfree (γ : T.proj.ker) (x : Lattice) (h : γ +ᵥ x = x) : γ = 0 := by
    change t γ + x = x at h
    exact Subtype.ext (add_right_cancel (h.trans (zero_add x).symm))
  have hInv (γ : T.proj.ker) (x y : Lattice) : C (γ +ᵥ x) (γ +ᵥ y) = C x y := by
    change C (γ.val + x) (γ.val + y) = C x y
    exact hC γ.val γ.property x y
  have hScale : KernelLe (fun x y => 2 * euclNorm (x - y)) (a / 2) C B B := by
    have he (x y : Lattice) : a / 2 * (2 * euclNorm (x - y)) = a * euclNorm (x - y) := by ring
    simpa only [Bg.KernelBound, he] using hB
  exact FoldBound.proof T.proj.ker Lattice Lattice G G T.lift T.proj T.proj C
    (fun x y => 2 * euclNorm (x - y)) (fun x y => (T.graphDist x y : ℝ)) (a / 2) B B
    (div_nonneg ha (by norm_num)) T.proj_lift (periodOrbit T t hT) (periodOrbit T t hT)
    (fun x => ⟨T.lift x, T.proj_lift x⟩) hfree hInv (graphDist_le_two_eucl T) hScale

theorem readWeightedBound {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {C : G → G → ℝ} {a B : ℝ} (ha : 0 ≤ a)
    (hC : KernelLe (fun j x => (T.graphDist j x : ℝ)) a C B B)
    (x : G) (y : Option G) (hy : ∀ k, y = some k → T.Adj x k) :
    (∑ j, Real.exp (a * T.graphDist x j) * |locRead x y (C j)|) ≤
      B * (1 + Real.exp a) := by
  have hcol (k : G) : (∑ j, Real.exp (a * T.graphDist k j) * |C j k|) ≤ B := by
    simpa only [tsum_fintype, Real.norm_eq_abs, ObsLoads.graphDist_symm T k] using (hC.2 k).2
  have hB : 0 ≤ B := (Finset.sum_nonneg fun j _ =>
    mul_nonneg (Real.exp_pos _).le (abs_nonneg (C j x))).trans (hcol x)
  cases y with
  | none =>
    change (∑ j, Real.exp (a * T.graphDist x j) * |C j x|) ≤ _
    exact (hcol x).trans (by nlinarith [Real.exp_pos a])
  | some y =>
    have hxy : (T.graphDist x y : ℝ) ≤ 1 := by
      exact_mod_cast graphDist_le_one_of_adj T (hy y rfl)
    have hTri (j : G) : (T.graphDist x j : ℝ) ≤ 1 + T.graphDist y j := by
      have h : (T.graphDist x j : ℝ) ≤ T.graphDist x y + T.graphDist y j := by
        exact_mod_cast ObsLoads.graphDist_triangle T x y j
      linarith
    have hExp (j : G) : Real.exp (a * T.graphDist x j) ≤
        Real.exp a * Real.exp (a * T.graphDist y j) := by
      rw [← Real.exp_add, ← mul_one_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hTri j) ha)
    calc
      _ ≤ ∑ j, (Real.exp (a * T.graphDist x j) * |C j x| +
          Real.exp a * (Real.exp (a * T.graphDist y j) * |C j y|)) := by
        apply Finset.sum_le_sum
        intro j _
        dsimp only [locRead]
        calc
          _ ≤ Real.exp (a * T.graphDist x j) * (|C j x| + |C j y|) :=
            mul_le_mul_of_nonneg_left (by simpa using abs_sub_le (C j x) 0 (C j y))
              (Real.exp_pos _).le
          _ ≤ _ := by
            rw [mul_add, ← mul_assoc]
            gcongr
            exact hExp j
      _ ≤ B * (1 + Real.exp a) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, mul_one, mul_comm B (Real.exp a)]
        exact add_le_add (hcol x) (mul_le_mul_of_nonneg_left (hcol y) (Real.exp_pos _).le)

theorem truncatedReadBound {G : Type} [AddCommGroup G] [Fintype G] (T : Periods G)
    {a M D : ℝ} (ha : 0 ≤ a) {x : G} (R : ℝ) (c f : G → ℝ) (hD : 0 ≤ D)
    (hM : (∑ j, Real.exp (a * T.graphDist x j) * |c j|) ≤ M)
    (hf : ∀ j, |f j| ≤ D) :
    |(∑ j, if (T.graphDist x j : ℝ) ≤ R then c j * f j else 0) -
        ∑ j, c j * f j| ≤ D * Real.exp (-a * R) * M := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ j, (D * Real.exp (-a * R)) *
    (Real.exp (a * T.graphDist x j) * |c j|)) (Finset.sum_le_sum fun j _ => ?_) ?_
  swap
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hM (mul_nonneg hD (Real.exp_pos _).le)
  by_cases hj : (T.graphDist x j : ℝ) ≤ R
  · rw [ite_eq_left hj, sub_self, abs_zero]
    positivity
  · rw [ite_eq_right hj, zero_sub, abs_neg, abs_mul]
    have hExp : 1 ≤ Real.exp (-a * R) * Real.exp (a * T.graphDist x j) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge hj))]
    calc
      _ ≤ |c j| * D := mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
      _ ≤ |c j| * D * (Real.exp (-a * R) * Real.exp (a * T.graphDist x j)) :=
        le_mul_of_one_le_right (by positivity) hExp
      _ = _ := by ring

theorem directionBound {X : TorusChain} {n : ℕ} (C : Lattice → Lattice → ℝ)
    (i : ℕ) (x : X.Grp i) (y : Option (X.Grp i)) (r : ℝ) (d : Amb n) {a M : ℝ}
    (ha : 0 ≤ a) (hd : ‖d‖ ≤ 1)
    (hM : (∑ j, Real.exp (a * (X.per i).graphDist x j) *
      |locRead x y (foldKernel (X.per i).lift (X.per i).proj C j)|) ≤ M) :
    (∑ j, ‖locScoreDirection C i x y r d j‖) ≤ M ∧
      ∀ e : Amb n, inner ℝ e d = 0 → ∀ j, inner ℝ e (locScoreDirection C i x y r d j) = 0 := by
  constructor
  · refine (Finset.sum_le_sum (fun j _ => ?_)).trans hM
    unfold locScoreDirection
    dsimp only
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs]
      have hh : 1 ≤ Real.exp (a * (X.per i).graphDist x j) :=
        Real.one_le_exp (mul_nonneg ha (Nat.cast_nonneg _))
      exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans
        (le_mul_of_one_le_left (abs_nonneg _) hh)
    · rw [norm_zero]
      positivity
  · intro e he j
    unfold locScoreDirection
    dsimp only
    split_ifs <;> simp [real_inner_smul_right, he]

private theorem rowBound_fold {G H : Type} [AddCommGroup H] [Fintype H]
    (lift : G → Lattice) (T : Periods H) (A : Lattice → Lattice → ℝ)
    (x : G) {M : ℝ} (hs : Summable (fun y => |A (lift x) y|))
    (hM : (∑' y, |A (lift x) y|) ≤ M) :
    (∑ y, |foldKernel lift T.proj A x y|) ≤ M := by
  simp only [← Real.norm_eq_abs] at hs hM ⊢
  let e := Equiv.sigmaFiberEquiv T.proj
  have hf := e.summable_iff.mpr hs
  calc
    _ ≤ ∑ y, ∑' z : {z // T.proj z = y}, ‖A (lift x) z‖ :=
      Finset.sum_le_sum fun y _ => norm_tsum_le_tsum_norm (hs.subtype _)
    _ = ∑' y, ‖A (lift x) y‖ :=
      (tsum_fintype _).symm.trans (hf.tsum_sigma.symm.trans (e.tsum_eq (fun y => ‖A (lift x) y‖)))
    _ ≤ M := hM

theorem freeForceBound {G H V : Type} [Fintype G] [Fintype H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : G → G → ℝ) (Q : H → G → ℝ)
    {k Qr Qc Z W : ℝ} (hZ : 0 ≤ Z)
    (hk : ∀ j, (∑ x, |K j x|) ≤ k)
    (hQr : ∀ Y, (∑ x, |Q Y x|) ≤ Qr) (hQc : ∀ j, (∑ Y, |Q Y j|) ≤ Qc)
    (hH : Nonempty H) (z : G → V) (w : H → V) (hz : ∀ j, ‖z j‖ ≤ Z) (hw : ∀ Y, ‖w Y‖ ≤ W)
    (j : G) :
    ‖(∑ x, K j x • z x) + ∑ Y, Q Y j • ((∑ x, Q Y x • z x) - w Y)‖ ≤
      k * Z + Qc * (Qr * Z + W) := by
  have hsum {I : Type} [Fintype I] (a : I → ℝ) (v : I → V) {L N : ℝ}
      (hn : 0 ≤ N) (ha : (∑ i, |a i|) ≤ L) (hv : ∀ i, ‖v i‖ ≤ N) :
      ‖∑ i, a i • v i‖ ≤ L * N := calc
    _ ≤ ∑ i, ‖a i • v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |a i| * N := by
      simp only [norm_smul, Real.norm_eq_abs]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ ≤ L * N := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha hn
  have hrow (Y : H) : ‖(∑ x, Q Y x • z x) - w Y‖ ≤ Qr * Z + W :=
    (norm_sub_le _ _).trans (add_le_add (hsum (Q Y) z hZ (hQr Y) hz) (hw Y))
  apply (norm_add_le _ _).trans
  refine add_le_add (hsum (K j) z hZ (hk j) hz) ?_
  exact hsum (fun Y => Q Y j) _ ((norm_nonneg _).trans (hrow (Classical.choice hH)))
    (hQc j) hrow

private theorem convRow_bound {F : FormClass} {κ : Lattice → ℝ} (hκ : IsForm F κ)
    (x : Lattice) :
    Summable (fun y => |convKer κ x y|) ∧ (∑' y, |convKer κ x y|) ≤ F.upper := by
  have h (S : Finset Lattice) : ∑ z ∈ S, |κ z| ≤ F.upper := by
    refine (Finset.sum_le_sum fun z (_ : z ∈ S) => ?_).trans (hκ.decay S)
    have he : 1 ≤ Real.exp (F.rate * euclNorm z) :=
      Real.one_le_exp (mul_nonneg F.rate_pos.le (Real.sqrt_nonneg _))
    exact le_mul_of_one_le_left (abs_nonneg _) he
  let e : Lattice ≃ Lattice := Equiv.subRight x
  exact ⟨e.summable_iff.mpr (summable_of_sum_le (fun z => abs_nonneg (κ z)) h),
    (e.tsum_eq _).le.trans (Real.tsum_le_of_sum_le (fun z => abs_nonneg (κ z)) h)⟩

theorem sqrt_mul_tail {a b : ℝ} (ha : 0 < a) (hb : Real.exp (max 1 (2 / a)) ≤ b) :
    Real.sqrt b * Real.exp (-a * Real.log b ^ 14) ≤
      Real.exp (-(a / 2) * Real.log b ^ 14) := by
  have hb0 := (Real.exp_pos _).trans_le hb
  have hlog := Real.log_le_log (Real.exp_pos _) hb
  rw [Real.log_exp] at hlog
  have hs : 1 ≤ Real.log b := (le_max_left _ _).trans hlog
  have hb1 : 1 ≤ b := by
    rw [← Real.exp_log hb0]
    exact Real.one_le_exp (by linarith)
  have hpow : Real.log b ≤ Real.log b ^ 13 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs (by norm_num : 1 ≤ (13 : ℕ))
  have hle : 2 ≤ a * Real.log b := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hlog)
    |>.trans_eq (mul_comm _ _)
  have hs' : Real.log b ≤ a / 2 * Real.log b ^ 14 := by
    rw [show (14 : ℕ) = 13 + 1 from rfl, pow_succ]
    calc
      _ = 1 * Real.log b := (one_mul _).symm
      _ ≤ (a / 2 * Real.log b ^ 13) * Real.log b := by
        gcongr
        linarith [mul_le_mul_of_nonneg_left hpow ha.le]
      _ = _ := by ring
  calc
    _ ≤ b * Real.exp (-a * Real.log b ^ 14) :=
      mul_le_mul_of_nonneg_right (by
        rw [Real.sqrt_le_iff]
        exact ⟨hb0.le, by nlinarith⟩) (Real.exp_pos _).le
    _ = Real.exp (Real.log b - a * Real.log b ^ 14) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hb0, neg_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem contraction_of_covariance (hcov : Covariance.Stmt)
    (A : ℕ → ℝ) (F : FormClass) (g : StepGrid) (hg : g.IsRegular A) :
    ∃ a M K b₀ : ℝ, 0 < a ∧ 0 < M ∧ 0 < K ∧ 1 < b₀ ∧
    ∀ {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
      (T : Periods G) (U : Periods H), T.IsCoarse g U →
    ∀ κ C, IsForm F κ → g.IsCovariance κ C →
    ∀ (x : G) (y : Option G), (∀ j, y = some j → T.Adj x j) →
    let Kt := foldKernel T.lift T.proj (convKer κ)
    let Qt := foldKernel U.lift T.proj g.avg
    let Ct := foldKernel T.lift T.proj C
    let Pt := foldKernel T.lift U.proj (g.pred C)
    (∑ j, Real.exp (a * T.graphDist x j) * |locRead x y (Ct j)|) ≤ M ∧
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (b : ℝ), b₀ ≤ b → ∀ (z : G → V) (w : H → V),
    (∀ j, ‖z j‖ ≤ 2 * Real.sqrt b) → (∀ Y, ‖w Y‖ ≤ 2 * Real.sqrt b) →
    ∀ d : V, ‖d‖ ≤ 1 →
    let force := fun j => (∑ k, Kt j k • z k) + ∑ Y, Qt Y j • ((∑ k, Qt Y k • z k) - w Y)
    |(∑ j, if (T.graphDist x j : ℝ) ≤ Real.log b ^ 14 then
        locRead x y (Ct j) * inner ℝ d (force j) else 0) -
      inner ℝ d (locRead x y (fun j => z j - ∑ Y, Pt j Y • w Y))| ≤
      K * Real.exp (-(a / 2) * Real.log b ^ 14) := by
  obtain ⟨α, B, hα, hB, hc⟩ := hcov A F g.side
  obtain ⟨r, c, hr, hc0, hA⟩ := avg_abs hg
  let a := α / 2
  let M := B * (1 + Real.exp a)
  let J := 2 * (max F.upper 0 + c * (r + 1) + 1)
  have ha : 0 < a := half_pos hα
  have hM : 0 < M := by dsimp [M]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hb₀ : 1 < Real.exp (max 1 (2 / a)) := by
    have h : 0 < max 1 (2 / a) := zero_lt_one.trans_le (le_max_left _ _)
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr h
  refine ⟨a, M, J * M, Real.exp (max 1 (2 / a)), ha, hM, mul_pos hJ hM, hb₀, ?_⟩
  intro G H _ _ _ _ T U hTU κ C hκ hC x y hy Kt Qt Ct Pt
  obtain ⟨C', _, hUnique, hCB, hSym, _⟩ := (hc g hg rfl κ hκ).2
  have heq := hUnique C hC
  subst C'
  have hBounds := foldedGraphBound T hα.le (covariancePeriodInvariant T U hg hκ hC hTU) hCB
  have hRead := readWeightedBound T ha.le hBounds x y hy
  refine ⟨hRead, ?_⟩
  intro V _ _ b hb z w hz hw d hd force
  have hSymm := foldedSymmetric T C hSym (covariancePeriodInvariant T U hg hκ hC hTU)
  obtain ⟨hInv, hPred⟩ := foldedNormalEquations T U hg hκ hC hTU
  have hf := covarianceForce Kt Qt Ct Pt hInv hPred hSymm z w d x y
  have hK (j : G) : (∑ x, |Kt j x|) ≤ max F.upper 0 := by
    have h := convRow_bound hκ (T.lift j)
    exact (rowBound_fold T.lift T _ j h.1 h.2).trans (le_max_left _ _)
  have hQr (Y : H) : (∑ x, |Qt Y x|) ≤ r := by
    obtain ⟨hs, hsum⟩ := hA.1 (U.lift Y)
    exact rowBound_fold U.lift T g.avg Y (by simpa [Real.norm_eq_abs] using hs)
      (by simpa [Real.norm_eq_abs] using hsum)
  have hQc (j : G) : (∑ Y, |Qt Y j|) ≤ c := by
    obtain ⟨hs, hsum⟩ := hA.2 (T.lift j)
    have ht := rowBound_fold T.lift U (kerT g.avg) j
      (by simpa [kerT, Real.norm_eq_abs] using hs) (by simpa [kerT, Real.norm_eq_abs] using hsum)
    rw [fold_avg_transpose hg.lawful T U hTU] at ht
    exact ht
  have hs := Real.sqrt_nonneg b
  have hForce (j : G) : |inner ℝ d (force j)| ≤ J * Real.sqrt b := by
    have h := freeForceBound Kt Qt (mul_nonneg zero_le_two hs)
      hK hQr hQc ⟨0⟩ z w hz hw j
    change ‖force j‖ ≤ _ at h
    calc
      _ ≤ ‖d‖ * ‖force j‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖force j‖ := mul_le_of_le_one_left (norm_nonneg _) hd
      _ ≤ J * Real.sqrt b := by
        dsimp only [J]
        linarith
  rw [← hf]
  refine (truncatedReadBound T ha.le (Real.log b ^ 14) _ _
    (mul_nonneg hJ.le hs) hRead hForce).trans ?_
  calc
    _ = (J * M) * (Real.sqrt b * Real.exp (-a * Real.log b ^ 14)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_mul_tail ha hb) (mul_nonneg hJ.le hM.le)

end SigmaModel.LocScore
