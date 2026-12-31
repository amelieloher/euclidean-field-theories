module

public import SigmaModel.Proofs.Point.Patch.Geometry
public import SigmaModel.Proofs.Point.Patch.Grid
import SigmaModel.Proofs.Cost.LabelTwo.Averages
import SigmaModel.Proofs.Cost.Tuples.Geometry

/-! PointPredictionPatch, L7611–L7615: common local predictions on all comparison periods. -/

public section

open MeasureTheory
open scoped ENNReal

namespace SigmaModel.PointPatch

private theorem continuous_eval {n l : ℕ} {g : ℕ → StepGrid} {b : ℕ → ℝ}
    (D : SpinPredictionData n l g b 0) (j : ℕ) (x : Lattice)
    (h : Continuous fun q : Config (spinPredWindow g b 0 j x) n =>
      D.test j x (Bg.ambientConfig q)) (X : TorusChain) :
    Continuous (D.eval (X.per j) j x) :=
  h.comp (continuous_pi fun k => continuous_apply ((X.per j).proj k.1))

private theorem pointPred_properties {n l j : ℕ} (X : TorusChain)
    (g : ℕ → StepGrid) (b : ℕ → ℝ) (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k)
    (D : SpinPredictionData n l g b 0) (β B : ℝ) (x : Lattice)
    (h : Continuous (D.eval (X.per j) j x)) :
    Measurable (pointPred X D β B j x) ∧ ∃ C : ℝ, ∀ q, ‖pointPred X D β B j x q‖ ≤ C := by
  have hmeas (I : Fin l → Fin n) : Measurable (X.liftHat (J := j) g b
      (fun h => D.eval (X.per j) j x (h (Fin.last j)) I)) :=
    CostLabelTwo.liftHat_measurable A hn β hr
      (((PiLp.continuous_apply 2 (fun _ : Fin l → Fin n => ℝ) I).comp
        (h.comp (continuous_apply (Fin.last j)))).measurable)
  constructor
  · unfold pointPred
    exact ((PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval hmeas)).const_smul
      (D.amplitude j x / spinAmplitude n l β B)
  · let : CompactSpace (Sph n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
    let N := max C 0
    have hbound (q : Config (X.Grp j) n) (I : Fin l → Fin n) :
        ‖D.eval (X.per j) j x q I‖ ≤ N :=
      (PiLp.norm_apply_le _ I).trans ((hC q (Set.mem_univ _)).trans (le_max_left ..))
    refine ⟨|D.amplitude j x / spinAmplitude n l β B| *
      Real.sqrt (∑ _ : Fin l → Fin n, N^2), fun q => ?_⟩
    let : IsProbabilityMeasure (X.liftFutureLaw (J := j) g b q) :=
      Tools.liftFutureLaw_probability X g b A hn hr q
    have hInt (I : Fin l → Fin n) :
        ‖X.liftHat (J := j) g b (fun h => D.eval (X.per j) j x (h (Fin.last j)) I) q‖ ≤ N := by
      unfold TorusChain.liftHat
      simpa using norm_integral_le_of_norm_le_const
        (μ := X.liftFutureLaw (J := j) g b q) (C := N)
        (ae_of_all _ fun V => hbound ((Fin.cases q V : X.LocHistory j n) (Fin.last j)) I)
    unfold pointPred
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    exact Finset.sum_le_sum fun I _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hInt I) 2


private theorem pointPred_restrict {n l j : ℕ} (X Y : TorusChain)
    {g : ℕ → StepGrid} {b : ℕ → ℝ} (E : BlockEmbedding X Y g j)
    (A : ℕ → ℝ) (hn : 2 ≤ n)
    (hr : ∀ k < j, (g k).IsRegular A ∧ 0 < b k)
    (D : SpinPredictionData n l g b 0) (β B : ℝ) (x : Lattice)
    (h : Continuous (D.eval (Y.per j) j x))
    (hE : ∀ z ∈ spinPredWindow g b 0 j x, E.site j ((Y.per j).proj z) = (X.per j).proj z)
    (q : Config (X.Grp 0) n) :
    pointPred X D β B j x q = pointPred Y D β B j x (fun z => q (E.site 0 z)) := by
  let : IsProbabilityMeasure (sphUnif n) := isProbabilityMeasure_sphUnif (by omega)
  have heval (v : Config (X.Grp j) n) :
      D.eval (X.per j) j x v = D.eval (Y.per j) j x (fun z => v (E.site j z)) := by
    unfold SpinPredictionData.eval
    congr 1
    funext z
    change (v ((X.per j).proj z.1) : Amb n) =
      (v (E.site j ((Y.per j).proj z.1)) : Amb n)
    rw [hE z.1 z.2]
  unfold pointPred
  congr 1
  apply congrArg (WithLp.toLp 2)
  funext I
  simp_rw [heval]
  exact terminal_hat_restriction X Y g b E A hn hr q
    (fun v => D.eval (Y.per j) j x v I)
    ((PiLp.continuous_apply 2 (fun _ : Fin l → Fin n => ℝ) I).comp h).measurable

private def bottomPoint (a m : ℕ) [NeZero a] (h : a ≤ m) (z : Site a a) :
    square (0 : Site 0 0) m :=
  ⟨((z.1.val : ZMod 0), (z.2.val : ZMod 0)),
    CostTuples.mem_square_coords.mpr
      ⟨z.1.val, (ZMod.val_lt _).trans_le h, z.2.val, (ZMod.val_lt _).trans_le h,
        by simp [CostTuples.squareCorner]⟩⟩

private theorem bottomPoint_proj (a m c : ℕ) [NeZero a] (hm : a ≤ m)
    (h : a ≤ c) (z : Site a a) :
    toTorus c (bottomPoint a m hm z) = squareEmbed h z := by
  apply Prod.ext
  · change ((z.1.val : ℤ) : ZMod c) = (z.1.val : ZMod c)
    exact Int.cast_natCast _
  · change ((z.2.val : ℤ) : ZMod c) = (z.2.val : ZMod c)
    exact Int.cast_natCast _

private theorem regular_patch {n l L j J : ℕ} [NeZero L] (hn : 2 ≤ n)
    (hj : j ≤ J) (φ : ℝ → ℝ) (b : ℕ → ℝ) (A : ℕ → ℝ)
    (hr : ∀ k < j, (ordinaryGrid φ L).IsRegular A ∧ 0 < b k)
    (hroom : 4 * (spinRadius 1 (b j) + 1) ≤ L ^ (J-j))
    (β B : ℝ) (D : SpinPredictionData n l (fun _ => ordinaryGrid φ L) b 0)
    (hD : ∀ x, Continuous fun q : Config
        (spinPredWindow (fun _ => ordinaryGrid φ L) b 0 j x) n =>
        D.test j x (Bg.ambientConfig q)) :
    ∃ P : pointMiddle (0 : Site 0 0) (L ^ J) → Config (square (0 : Site 0 0) (L ^ J)) n →
        Tensor n l,
      (∀ x, Measurable (P x) ∧ ∃ C : ℝ, ∀ q, ‖P x q‖ ≤ C) ∧
      ∀ (t : ℕ) [NeZero t],
        let sides := towerSide L t J
        let X := rectChain sides sides
        ∀ q : Config (X.Grp 0) n, ∀ x : pointMiddle (0 : Site 0 0) (L ^ J),
          P x (fun y => q (toTorus (sides 0) y)) =
            pointPred X D β B j (Bg.centeredSite x.1) q := by
  let Y := rectChain (towerSide L 1 J) (towerSide L 1 J)
  let g := fun _ : ℕ => ordinaryGrid φ L
  have hside : towerSide L 1 J 0 = L^J := by simp [towerSide]
  let read (q : Config (square (0 : Site 0 0) (L ^ J)) n) : Config (Y.Grp 0) n :=
    fun z => q (bottomPoint (towerSide L 1 J 0) (L^J) hside.le z)
  have hread : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  let P (x : pointMiddle (0 : Site 0 0) (L ^ J)) (q : Config (square (0 : Site 0 0) (L ^ J)) n) :=
    pointPred Y D β B j (Bg.centeredSite x.1) (read q)
  refine ⟨P, ?_, ?_⟩
  · intro x
    have h := continuous_eval D j (Bg.centeredSite x.1) (hD _) Y
    obtain ⟨hm, C, hC⟩ := pointPred_properties Y g b A hn hr D β B _ h
    exact ⟨hm.comp hread, C, fun q => hC (read q)⟩
  · intro t _ sides X q x
    let E := square_blocks φ L t J j hj
    have hE : ∀ z ∈ spinPredWindow g b 0 j (Bg.centeredSite x.1),
        E.site j ((Y.per j).proj z) = (X.per j).proj z := by
      intro z hz
      exact squareEmbed_proj (side_le L t J j) z (fun μ => by
        simpa only [towerSide, mul_one] using
          window_inside (NeZero.pos L) hj φ b hroom x ⟨z,hz⟩ μ)
    have hp := pointPred_restrict X Y E A hn hr D β B (Bg.centeredSite x.1)
      (continuous_eval D j _ (hD _) Y) hE q
    change pointPred Y D β B j (Bg.centeredSite x.1)
      (read (fun y => q (toTorus (sides 0) y))) = _
    rw [hp]
    congr 1
    funext z
    apply congrArg q
    exact bottomPoint_proj _ _ _ hside.le (side_le L t J 0) z


private theorem zero_mass_prediction {n l j : ℕ} (X : TorusChain)
    (g : StepGrid) (b : ℕ → ℝ) (D : SpinPredictionData n l (fun _ => g) b 0)
    (β B : ℝ) (x : Lattice) (hJ : 0 < j) (hm : ∑ x ∈ g.block, g.rawWeight x = 0)
    (q : Config (X.Grp 0) n) :
    pointPred X D β B j x q = 0 := by
  unfold pointPred
  simp only [hat_zero X g b hJ hm, ← Pi.zero_def, WithLp.toLp_zero, smul_zero]

end SigmaModel.PointPatch

namespace SigmaModel

open PointPatch

theorem PointPredictionPatch.proof : PointPredictionPatch.Stmt := by
  intro n hn φ hφ L _ hL _ A _ l _
  refine ⟨1, by norm_num, fun Pper hP => ?_⟩
  obtain ⟨B₀, hB₀, hthreshold⟩ := window_threshold (A := A) hL hP
  refine ⟨B₀, hB₀, ?_⟩
  intro β B b _ hB j hclose hb g m Q M D hD
  let J := pointTop L j Pper B
  have hj : j ≤ J := Nat.le_add_right j _
  have hroom : 4 * (spinRadius 1 (b j) + 1) ≤ L ^ (J-j) := by
    simpa [J, pointTop] using hthreshold B hB (b j) hclose
  by_cases hj0 : j = 0
  · exact regular_patch (by omega) hj φ b (fun _ => 0)
      (fun k hk => by omega) hroom β B D hD
  let mass := ∑ x ∈ (ordinaryGrid φ L).block, (ordinaryGrid φ L).rawWeight x
  have hm : 0 ≤ mass := by
    apply Finset.sum_nonneg
    intro x _
    unfold StepGrid.rawWeight
    split
    · exact mul_nonneg (hφ.nonneg _) (hφ.nonneg _)
    · exact le_rfl
  rcases hm.eq_or_lt with hz | hp
  · refine ⟨fun _ _ => 0, fun x => ⟨measurable_const, 0, by simp⟩, ?_⟩
    intro t _ sides X q x
    symm
    exact zero_mass_prediction X (ordinaryGrid φ L) b D β B (Bg.centeredSite x.1)
      (Nat.pos_of_ne_zero hj0) hz.symm q
  · obtain ⟨Ag, hAg⟩ := ordinary_regular_of_mass (NeZero.pos L) hφ hp
    exact regular_patch (by omega) hj φ b Ag
      (fun k hk => ⟨hAg, lt_of_lt_of_le zero_lt_one (hb k hk.le)⟩) hroom β B D hD

end SigmaModel

