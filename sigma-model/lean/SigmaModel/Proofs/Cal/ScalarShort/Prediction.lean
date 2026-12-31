module

public import SigmaModel.Proofs.Cal.ScalarShort.Grid
public import SigmaModel.Proofs.Compact.LocalCentres.RegularGrid
public import SigmaModel.Proofs.Lift.Chart.Fourier

/-!
# The averaged prediction of CalScalarShort, P2:L5018,L5031–5036

Averaging the fine prediction in a reference block gives an even convolution on the coarse torus.
-/

public section

namespace SigmaModel.CalScalarShort

open Compact Stiff Cal CompactLocalCentres Finset
open scoped Matrix

noncomputable section

variable {s : Schedule} {hs : s.Valid} (i : Fin s.J)

private theorem index_eq_ancestor (x : s.LevelSite true i.castSucc) :
    (s.grid hs true i).index x = Cal.ancestor s true i.castSucc i.succ x := by
  rw [TiltPathGain.ancestor_reference s i.castSucc i.succ (Fin.castSucc_le_succ i)]
  have he := index_regular (s.grid hs true i) (reference_grid_remainder hs i) x
  have h : i.succ.val - i.castSucc.val = 1 := by simp
  rw [h, pow_one]
  exact he

private theorem average_equiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : s.LevelSite true i.castSucc ≃ s.LevelSite true i.castSucc)
    (f : s.LevelSite true i.succ ≃ s.LevelSite true i.succ)
    (hef : ∀ x, Cal.ancestor s true i.castSucc i.succ (e x) =
      f (Cal.ancestor s true i.castSucc i.succ x))
    (v : s.LevelSite true i.castSucc → F) (y : s.LevelSite true i.succ) :
    average s hs true i.castSucc i.succ v (f y) =
      average s hs true i.castSucc i.succ (v ∘ e) y := by
  let := s.levelNeZero hs true i.castSucc
  have himage : descendants s hs true i.castSucc i.succ {f y} =
      (descendants s hs true i.castSucc i.succ {y}).map e.toEmbedding := by
    ext z
    simp only [descendants, mem_filter, mem_univ, true_and, mem_singleton, mem_map_equiv]
    have hz := hef (e.symm z)
    rw [Equiv.apply_symm_apply] at hz
    rw [hz, f.injective.eq_iff]
  dsimp only [average]
  rw [himage, card_map, sum_map]
  rfl

private theorem prediction_permutation (g : Grid) (φ : ℝ → ℝ) (K : Matrix g.X g.X ℝ)
    (e : g.X ≃ g.X) (f : g.Y ≃ g.Y)
    (hK : K.submatrix e e = K) (hQ : (g.Q φ).submatrix f e = g.Q φ) :
    ∀ x Y, g.P φ K (e x) (f Y) = g.P φ K x Y := by
  have hQt : (g.Q φ).transpose.submatrix e f = (g.Q φ).transpose := congrArg Matrix.transpose hQ
  have hA : (g.A φ K).submatrix e e = g.A φ K := by
    unfold Grid.A
    change K.submatrix e e + ((g.Q φ).transpose * g.Q φ).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ _ f _, hK, hQt, hQ]
  have hC : (g.C φ K).submatrix e e = g.C φ K := by
    unfold Grid.C
    rw [← Matrix.inv_submatrix_equiv, hA]
  have hP : (g.P φ K).submatrix e f = g.P φ K := by
    unfold Grid.P
    rw [← Matrix.submatrix_mul_equiv _ _ _ e _, hC, hQt]
  exact fun x Y => congrFun (congrFun hP x) Y

private theorem fold_translate (R : ℕ) (κ : Lattice → ℝ) (a x y : Site R R) :
    Pred.planeFold R (convKer κ) (x+a) (y+a) = Pred.planeFold R (convKer κ) x y := by
  unfold Pred.planeFold
  rw [LiftChartBounds.fold_conv_displacement, LiftChartBounds.fold_conv_displacement,
    add_sub_add_right_eq_sub]

variable (φ : ℝ → ℝ) (K : Matrix (s.grid hs true i).X (s.grid hs true i).X ℝ)

/-- The kernel of the averaged prediction, with base point zero. -/
@[expose] def blockPredictionKernel (z : (s.grid hs true i).Y) : ℝ :=
  average s hs true i.castSucc i.succ (fun x => (s.grid hs true i).P φ K x z) 0

private theorem averaged_prediction_coeff (hg : (s.grid hs true i).Legal)
    (hK : ∀ (a x y : (s.grid hs true i).X), K (x+a) (y+a) = K x y)
    (y Y : (s.grid hs true i).Y) :
    average s hs true i.castSucc i.succ (fun x => (s.grid hs true i).P φ K x Y) y =
      blockPredictionKernel i φ K (Y-y) := by
  let g := s.grid hs true i
  let e := fineTranslate g y
  let f := Equiv.addRight y
  have hr := reference_grid_remainder hs i
  have he (x : g.X) : g.index (e x) = f (g.index x) := by
    simp only [index_regular g hr]
    exact Prod.ext (block_translate g hg hr x.1 y.1).1 (block_translate g hg hr x.2 y.2).1
  have hK' : K.submatrix e e = K := by ext x z; exact hK _ x z
  have hP := prediction_permutation g φ K e f hK' (regular_Q_translate g φ hg hr y)
  have h := average_equiv (hs := hs) i e f (fun x =>
    (index_eq_ancestor (hs := hs) i (e x)).symm.trans ((he x).trans
      (congrArg f (index_eq_ancestor (hs := hs) i x)))) (fun x => g.P φ K x (f (Y-y))) 0
  have hf0 : (f (0 : g.Y) : s.LevelSite true i.succ) = y := zero_add y
  have hfY : f (Y-y) = Y := sub_add_cancel Y y
  calc
    _ = average s hs true i.castSucc i.succ (fun x => g.P φ K x (f (Y-y)))
        (f (0 : g.Y)) := congrArg₂ (average s hs true i.castSucc i.succ)
          (funext fun x => congrArg (g.P φ K x) hfY.symm) hf0.symm
    _ = _ := h.trans (congrArg (fun v => average s hs true i.castSucc i.succ v 0)
        (funext fun x => hP x (Y-y)))

private theorem inversion (g : Grid) :
    ∃ (e : g.X ≃ g.X) (f : g.Y ≃ g.Y),
      (∀ x, e x = ((g.L : ZMod g.fine)-1,(g.L : ZMod g.fine)-1) - x) ∧
      (∀ Y, f Y = -Y) ∧
      (g.Legal → g.remainder = 0 → ∀ x, g.index (e x) = f (g.index x)) ∧
      (IsBump φ → g.Legal → g.remainder = 0 → (g.Q φ).submatrix f e = g.Q φ) := by
  let e := (((fineReflect g).trans (Equiv.prodComm _ _)).trans (fineReflect g)).trans
    (Equiv.prodComm _ _)
  let f := (((coarseReflect g).trans (Equiv.prodComm _ _)).trans (coarseReflect g)).trans
    (Equiv.prodComm _ _)
  refine ⟨e,f,fun x => rfl,fun Y => rfl,?_,?_⟩
  · intro hg hr x
    simp only [index_regular g hr]
    exact Prod.ext (block_reflect g hg hr x.1).1 (block_reflect g hg hr x.2).1
  · intro hφ hg hr
    have hR := regular_Q_reflect g φ hφ hg hr
    have hS := regular_Q_swap g φ
    change (((g.Q φ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)).submatrix
      (coarseReflect g) (fineReflect g) |>.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        |>.submatrix (coarseReflect g) (fineReflect g)) = g.Q φ
    rw [hS, hR, hS, hR]

variable {i φ K}

theorem blockPrediction_even (hg : (s.grid hs true i).Legal) (hφ : IsBump φ)
    (hK : ∀ (a x y : (s.grid hs true i).X), K (x+a) (y+a) = K x y)
    (hSym : K.transpose = K) (z : (s.grid hs true i).Y) :
    blockPredictionKernel i φ K (-z) = blockPredictionKernel i φ K z := by
  let g := s.grid hs true i
  obtain ⟨e,f,he,hf,hidx,hQ⟩ := inversion φ g
  have hr := reference_grid_remainder hs i
  have hKe : K.submatrix e e = K := by
    ext x y
    change K (e x) (e y) = K x y
    have h := hK (x+y) (-x) (-y)
    have hx : -x+(x+y) = y := by abel
    have hy : -y+(x+y) = x := by abel
    rw [hx, hy] at h
    calc
      _ = K (-x + ((g.L : ZMod g.fine)-1,(g.L : ZMod g.fine)-1))
            (-y + ((g.L : ZMod g.fine)-1,(g.L : ZMod g.fine)-1)) := by
        exact congrArg₂ K ((he x).trans (sub_eq_neg_add _ _)) ((he y).trans (sub_eq_neg_add _ _))
      _ = K (-x) (-y) := hK _ _ _
      _ = K y x := h.symm
      _ = _ := congrFun (congrFun hSym x) y
  have hP := prediction_permutation g φ K e f hKe (hQ hφ hg hr)
  have h := average_equiv (hs := hs) i e f (fun x =>
    (index_eq_ancestor (hs := hs) i (e x)).symm.trans ((hidx hg hr x).trans
      (congrArg f (index_eq_ancestor (hs := hs) i x)))) (fun x => g.P φ K x (f z)) 0
  have hf0 : (f (0 : g.Y) : s.LevelSite true i.succ) = 0 := (hf 0).trans neg_zero
  calc
    _ = average s hs true i.castSucc i.succ (fun x => g.P φ K x (f z)) (f (0 : g.Y)) :=
      congrArg₂ (average s hs true i.castSucc i.succ)
        (funext fun x => congrArg (g.P φ K x) (hf z).symm) hf0.symm
    _ = _ := h.trans (congrArg (fun v => average s hs true i.castSucc i.succ v 0)
      (funext fun x => hP x z))

private theorem block_average_one (y : s.LevelSite true i.succ) :
    average s hs true i.castSucc i.succ (fun _ => (1 : ℝ)) y = 1 := by
  have hl : 0 < s.L := (by have := hs.2.1; omega)
  dsimp only [average]
  rw [sum_const, nsmul_eq_mul, mul_one, smul_eq_mul, inv_mul_eq_div]
  have hcard : (descendants s hs true i.castSucc i.succ {y}).card = s.L^2 := by
    rw [reference_descendants_card hs (Fin.castSucc_le_succ i),
      show i.succ.val - i.castSucc.val = 1 by simp, pow_one]
  rw [hcard, Nat.cast_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast hl.ne'))

theorem blockPrediction_row (hrow : ∀ x, ∑ Y, (s.grid hs true i).P φ K x Y = 1) :
    letI := (s.grid hs true i).coarse_pos
    ∑ z, blockPredictionKernel i φ K z = 1 := by
  let := (s.grid hs true i).coarse_pos
  let g := s.grid hs true i
  let D := descendants s hs true i.castSucc i.succ {0}
  change (∑ z : g.Y, (D.card : ℝ)⁻¹ • ∑ x ∈ D, g.P φ K x z) = 1
  rw [← smul_sum, sum_comm]
  trans (D.card : ℝ)⁻¹ • ∑ _x ∈ D, (1 : ℝ)
  · exact congrArg (fun a : ℝ => (D.card : ℝ)⁻¹ • a) (sum_congr rfl fun x _ => hrow x)
  · exact block_average_one (hs := hs) (i := i) 0

/-- The averaged prediction acts by the coarse displacement kernel. -/
theorem average_predict_convolution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hg : (s.grid hs true i).Legal)
    (hK : ∀ (a x y : (s.grid hs true i).X), K (x+a) (y+a) = K x y)
    (v : (s.grid hs true i).Y → F) (y : (s.grid hs true i).Y) :
    letI := (s.grid hs true i).coarse_pos
    average s hs true i.castSucc i.succ (fun x => ∑ Y, (s.grid hs true i).P φ K x Y • v Y) y =
      ∑ z, blockPredictionKernel i φ K z • v ((y : (s.grid hs true i).Y)+z) := by
  let g := s.grid hs true i
  let := g.coarse_pos
  calc
    _ = ∑ Y, (average s hs true i.castSucc i.succ (fun x => g.P φ K x Y) y) • v Y := by
      let D := descendants s hs true i.castSucc i.succ {(y : s.LevelSite true i.succ)}
      let c := (D.card : ℝ)⁻¹
      change c • (∑ x ∈ D, ∑ Y : g.Y, g.P φ K x Y • v Y) =
        ∑ Y : g.Y, (c * ∑ x ∈ D, g.P φ K x Y) • v Y
      rw [sum_comm, smul_sum]
      refine sum_congr rfl fun Y _ => ?_
      rw [Finset.mul_sum, sum_smul, smul_sum]
      exact sum_congr rfl fun x _ => (mul_smul _ _ _).symm
    _ = ∑ Y, blockPredictionKernel i φ K (Y-(y : g.Y)) • v Y := by
      exact sum_congr rfl fun Y _ => congrArg (fun a : ℝ => a • v Y)
        (averaged_prediction_coeff i φ K hg hK y Y)
    _ = _ := Fintype.sum_equiv (Equiv.subRight (y : g.Y)) _ _ fun Y => by
      change _ = blockPredictionKernel i φ K (Y-y) • v ((y : g.Y)+(Y-(y : g.Y)))
      rw [add_comm y, sub_add_cancel]

theorem blockPrediction_abs_le {a B : ℝ} (hP : (s.grid hs true i).PredictionBound φ K a B)
    (z : (s.grid hs true i).Y) :
    |blockPredictionKernel i φ K z| ≤ B * Real.exp (-a * siteDist 0 z) := by
  let := s.levelNeZero hs true i.succ
  let := s.levelNeZero hs true i.castSucc
  let g := s.grid hs true i
  let D := descendants s hs true i.castSucc i.succ {0}
  have hcard : 0 < (D.card : ℝ) := by
    dsimp [D]
    rw [reference_descendants_card hs (Fin.castSucc_le_succ i)]
    have hL : 0 < s.L := (by have := hs.2.1; omega)
    positivity
  have hB (x : g.X) (hx : x ∈ D) : |g.P φ K x z| ≤ B * Real.exp (-a * siteDist 0 z) := by
    have he : g.index x = 0 := by
      refine (index_eq_ancestor i x).trans ?_
      have hx' : (x : s.LevelSite true i.castSucc) ∈ descendants s hs true i.castSucc i.succ {0} :=
        hx
      change (x : s.LevelSite true i.castSucc) ∈ univ.filter (fun a =>
        Cal.ancestor s true i.castSucc i.succ a ∈ ({0} : Finset (s.LevelSite true i.succ))) at hx'
      let test := fun a : s.LevelSite true i.castSucc =>
        Cal.ancestor s true i.castSucc i.succ a ∈ ({0} : Finset (s.LevelSite true i.succ))
      let inst : DecidablePred test := fun a => decidableMem _ _
      have ht : (x : s.LevelSite true i.castSucc) ∈ @filter _ test inst univ := hx'
      have hm : test x := ((@mem_filter _ test inst _ _).mp ht).2
      exact mem_singleton.mp hm
    have := hP x z 0
    rw [he] at this
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans this
  change |(D.card : ℝ)⁻¹ * ∑ x ∈ D, g.P φ K x z| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hcard)]
  calc
    _ ≤ (D.card : ℝ)⁻¹ * ∑ x ∈ D, |g.P φ K x z| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (D.card : ℝ)⁻¹ * ∑ _x ∈ D, (B * Real.exp (-a * siteDist 0 z)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hB) (inv_nonneg.mpr hcard.le)
    _ = _ := by rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Translation covariance of the reference incoming precision. -/
theorem incoming_translate (D : Chain s hs) (r : Rules)
    (hD : r.ChainInput D) (a x y : (s.grid hs true i).X) :
    (D.incoming true i).K (x+a) (y+a) = (D.incoming true i).K x y := by
  have h := (hD.2.2.2.2.2.2.2.1 i.castSucc).2.2.2.1
  change D.K true i.castSucc _ _ = D.K true i.castSucc _ _
  rw [h]
  exact fold_translate _ _ _ _ _

end

end SigmaModel.CalScalarShort
