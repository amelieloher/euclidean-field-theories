module

public import SigmaModel.Statements.Drift.Map
public import SigmaModel.Proofs.Drift.MapFolding.SquareMapFolding
import SigmaModel.Proofs.Drift.MapFolding.FoldEntries
import SigmaModel.Proofs.Drift.MapFolding.CoarseVertexFamilies
import SigmaModel.Proofs.Obs.Fold.SquareAverage
import SigmaModel.Proofs.Drift.Schur.Proof

/-!
# DriftMapFolding.Stmt

Paper L2238–L2241 and L2435–L2439. Use the common lift sums for
all differentiated Wick diagrams. The Schur and tree terms fold
exactly; the other terms pay the exponential winding error.
-/

public section

open scoped ENNReal Matrix

namespace SigmaModel

namespace DriftMapFold

theorem folding_tensor_limits (φ : ℝ → ℝ) (hφ : IsBump φ) (F : FormClass)
    (d : ℕ) (hd : 2 ≤ d) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ h₀ < F.rate / 4 ∧
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∃ ε : ℝ, 0 < ε ∧
      ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → IsDyadic L →
      ∀ B : ℝ, 0 < B → ∃ A : ℝ, 0 < A ∧
      ∀ (κ : Lattice → ℝ) (T : DriftTensors d Lattice) (t : ℝ), |t| ≤ 1 →
        IsDriftScalar F h ε κ → T.K = convKer κ →
        IsDriftTensor h T.F → IsDriftTensor h T.G →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.F ≤ ENNReal.ofReal B →
        driftTensorNorm (fun x y => euclNorm (x - y)) h T.G ≤ ENNReal.ofReal B →
        ∀ q, q = 1 ∨ q = 3 ∨ q = 5 →
          ∃ U, TensorFoldEstimate c (A * |t|)
            (fun s _ => driftSquareMap φ L s T t (q + 1)) U := by
  classical
  obtain ⟨cs, h₀, hcs, hh₀, hhF, hinput⟩ :=
    folding_scalar_inputs DriftSchurBounds.proof φ hφ F
  let c := cs / 10
  have hc : 0 < c := by positivity
  have hrate : 9 * c ≤ cs := by dsimp [c]; linarith
  refine ⟨c, h₀, hc, hh₀, hhF, ?_⟩
  intro h hh hh'
  obtain ⟨ε, A, hε, hA, L₀, hL⟩ := hinput h hh hh'
  obtain ⟨N, hN⟩ := exists_nat_gt (128 * c * 5 / h)
  refine ⟨ε, hε, max L₀ N, ?_⟩
  intro L _ hL' _hDyadic B hB
  let g := ordinaryGrid φ L
  obtain ⟨ag, hg, hκ⟩ := hL L ((le_max_left _ _).trans hL')
  have hside : 128 * c / g.side * 5 < h := by
    have hLreal : (N : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL'
    have hs : 0 < (g.side : ℝ) := by exact_mod_cast hg.lawful.side_pos
    have he : g.side = L := rfl
    rw [div_mul_eq_mul_div, div_lt_iff₀ hs, he]
    exact (div_lt_iff₀ hh).mp (hN.trans_le hLreal) |>.trans_eq (mul_comm _ _)
  obtain ⟨D, hD, hFamily⟩ := coarse_action_families hg d (show 0 < 128 * c by positivity)
    hh hside hB.le
  obtain ⟨H₂, hH₂, he₂⟩ := square_map_folding_order (d := d) (q := 1)
    (by omega) (Or.inl rfl) hg hc hrate hA.le hD.le
  obtain ⟨H₄, hH₄, he₄⟩ := square_map_folding_order (d := d) (q := 3)
    (by omega) (Or.inr (Or.inl rfl)) hg hc hrate hA.le hD.le
  obtain ⟨H₆, hH₆, he₆⟩ := square_map_folding_order (d := d) (q := 5)
    (by omega) (Or.inr (Or.inr rfl)) hg hc hrate hA.le hD.le
  refine ⟨1 + H₂ + H₄ + H₆, by positivity, ?_⟩
  intro κ T t ht₁ hκ₀ hT hF hG hNF hNG
  obtain ⟨C, hC, hNext, hEven, hCov, hPred, hfold⟩ := hκ κ hκ₀
  have hNext₀ : Summable fun x => |g.nextForm C x| :=
    hNext.of_nonneg_of_le (fun _ => abs_nonneg _) fun x =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp
        (mul_nonneg (by positivity) (ObsTorus.euclNorm_nonneg x)))
  have hFinite (s : ℕ) [NeZero s] :
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      let R := driftAverageMatrix g P Q
      let C' := (Matrix.of (T.fold P).K + Rᵀ * R)⁻¹
      C'.PosSemidef ∧ foldKernel P.lift P.proj C = C' ∧
        (foldKernel P.lift Q.proj (g.pred C) : Matrix _ _ ℝ) = C' * Rᵀ := by
    intro P Q R C'
    have h := hfold P Q (ObsFold.square_coarse φ L s)
    exact ⟨by simpa only [C', DriftTensors.fold, hT] using h.1,
      by simpa only [C', DriftTensors.fold, hT] using h.2.1,
      by simpa only [C', DriftTensors.fold, hT] using h.2.2.1⟩
  have he : (fun x y : Lattice => euclNorm (y - x)) = fun x y => euclNorm (x - y) := by
    funext x y
    rw [← ObsTorus.euclNorm_neg, neg_sub]
  obtain ⟨b₂, b₄, b₄', b₆, hb₂, hb₄, hb₄', hb₆, hFams⟩ :=
    hFamily T hF hG (by rwa [he]) (by rwa [he])
  have hSquare (s : ℕ) [NeZero s] :
      let P := Periods.square (L * s) (L * s)
      let Q := Periods.square s s
      ∀ u v, driftActionTerms (driftAverageMatrix g P Q) (T.fold P) u v =
        (DriftVertices.familySum g P Q b₂ u v + DriftVertices.familySum g P Q b₄ u v,
          DriftVertices.familySum g P Q b₄' u v + DriftVertices.familySum g P Q b₆ u v) :=
    hFams _ _ (ObsFold.square_coarse φ L s)
  have h₂ := he₂ κ C T t ht₁ (scalar_abs_summable hh.le hκ₀) hC hT hNext₀ hEven
    hCov hPred hFinite b₂ b₄ b₄' b₆ hb₂ hb₄ hb₄' hb₆ hSquare
  have h₄ := he₄ κ C T t ht₁ (scalar_abs_summable hh.le hκ₀) hC hT hNext₀ hEven
    hCov hPred hFinite b₂ b₄ b₄' b₆ hb₂ hb₄ hb₄' hb₆ hSquare
  have h₆ := he₆ κ C T t ht₁ (scalar_abs_summable hh.le hκ₀) hC hT hNext₀ hEven
    hCov hPred hFinite b₂ b₄ b₄' b₆ hb₂ hb₄ hb₄' hb₆ hSquare
  intro q hq
  rcases hq with rfl | rfl | rfl
  · obtain ⟨U, hU⟩ := h₂
    exact ⟨U, hU.enlarge (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))⟩
  · obtain ⟨U, hU⟩ := h₄
    exact ⟨U, hU.enlarge (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))⟩
  · obtain ⟨U, hU⟩ := h₆
    exact ⟨U, hU.enlarge (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t))⟩

end DriftMapFold

open DriftMapFold in
theorem DriftMapFolding.proof : DriftMapFolding.Stmt := by
  classical
  intro φ hφ F d hd
  obtain ⟨c, h₀, hc, hh₀, hhF, he⟩ := folding_tensor_limits φ hφ F d hd
  refine ⟨c, h₀, hc, hh₀, hhF, ?_⟩
  intro h hh hh'
  obtain ⟨ε, hε, L₀, hL⟩ := he h hh hh'
  refine ⟨ε, hε, L₀, ?_⟩
  intro L _ hL₀ hDy B hB
  obtain ⟨A, hA, hU⟩ := hL L hL₀ hDy B hB
  refine ⟨A, hA, ?_⟩
  intro κ T M t ht ht₁ hκ hT hF hG hNF hNG hM s _ _ m hm
  let q := m - 1
  have hq : q = 1 ∨ q = 3 ∨ q = 5 := by rcases hm with rfl | rfl | rfl <;> decide
  have hqm : q + 1 = m := by rcases hm with rfl | rfl | rfl <;> rfl
  rw [← hqm]
  obtain ⟨U, hu⟩ := hU κ T t (by rwa [abs_of_nonneg ht]) hκ hT hF hG hNF hNG q hq
  have heq : U = M.entry (q + 1) := by
    funext I w
    exact tendsto_nhds_unique (hu.limit I w) (hM (q + 1) (by omega) I w)
  have hb := hu.bound s
  rw [heq, abs_of_nonneg ht] at hb
  have hf : driftFoldTensor (Periods.square s s) (M.entry (q + 1)) =
      (M.fold (Periods.square s s)).entry (q + 1) := by
    generalize q = z at hq ⊢
    rcases hq with rfl | rfl | rfl
    · funext I w; exact fold_quadratic_entry _ _ I w
    · rfl
    · rfl
  simpa only [hf] using hb

end SigmaModel
