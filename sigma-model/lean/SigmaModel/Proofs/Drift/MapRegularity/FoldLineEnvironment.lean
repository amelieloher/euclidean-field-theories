module

public import SigmaModel.Proofs.Drift.MapRegularity.FoldDistance

/-!
# Uniform folded tensor line inputs for `DriftMapRegularity`, L2341–2348.

The finite estimate uses rate h/4. Both the folded input norm at h/2
and the plane strip and tensor distance dominate the required variations.
-/

public section

open scoped ENNReal

namespace SigmaModel.DriftMapRegularity

noncomputable section

def foldLineFactor (h : ℝ) : ℝ :=
  max 1 (max (foldFactor 1 (h/2)) (max (foldFactor 3 h) (foldFactor 5 h)))

theorem foldLineFactor_ge_one (h : ℝ) : 1 ≤ foldLineFactor h := le_max_left _ _

theorem foldLineFactor_scalar (h : ℝ) : foldFactor 1 (h/2) ≤ foldLineFactor h :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem foldLineFactor_four (h : ℝ) : foldFactor 3 h ≤ foldLineFactor h :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem foldLineFactor_six (h : ℝ) : foldFactor 5 h ≤ foldLineFactor h :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem folded_higher_bounds {X : Type} [AddCommGroup X] (P : Periods X)
    {d : ℕ} {h B : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (T : DriftTensors d Lattice)
    (hF : driftTensorNorm (fun x y => euclNorm (y-x)) h T.F ≤ ENNReal.ofReal B)
    (hG : driftTensorNorm (fun x y => euclNorm (y-x)) h T.G ≤ ENNReal.ofReal B) :
    driftTensorNorm P.dist (h/4) (T.fold P).F ≤ ENNReal.ofReal (B * foldLineFactor h) ∧
      driftTensorNorm P.dist (h/4) (T.fold P).G ≤ ENNReal.ofReal (B * foldLineFactor h) := by
  classical
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  refine ⟨?_, ?_⟩
  · exact (tensor_norm_rate_mono P.dist (hmetric X P).nonneg (by linarith : h/4 ≤ h/2) _).trans
      ((foldNorm_le P hh hB hF).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (foldLineFactor_four h) hB)))
  · exact (tensor_norm_rate_mono P.dist (hmetric X P).nonneg (by linarith : h/4 ≤ h/2) _).trans
      ((foldNorm_le P hh hB hG).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (foldLineFactor_six h) hB)))

theorem folded_higher_variation {X : Type} [AddCommGroup X] (P : Periods X)
    {d n : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 ≤ δ)
    {T T' : DriftTensor d Lattice (n+1)} (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T')
    (hD : driftTensorNorm (fun x y => euclNorm (y-x)) h (T-T') ≤ ENNReal.ofReal δ) :
    driftTensorNorm P.dist (h/4) (driftFoldTensor P T' - driftFoldTensor P T) ≤
      ENNReal.ofReal (δ * foldFactor n h) := by
  classical
  rw [tensor_norm_neg P.dist (h/4) (driftFoldTensor P T) (driftFoldTensor P T'),
    ← fold_tensor_sub P hh hT hT']
  obtain ⟨_, _, hmetric⟩ := TorusSiteDist.proof
  exact (tensor_norm_rate_mono P.dist (hmetric X P).nonneg (by linarith : h/4 ≤ h/2) _).trans
    (foldNorm_le P hh hδ hD)

theorem folded_mix_multilinear {X : Type} [AddCommGroup X] (P : Periods X)
    {d m : ℕ} {h : ℝ} (hh : 0 < h) {T T' : DriftTensor d Lattice (m+1)}
    (hT : IsDriftTensor h T) (hT' : IsDriftTensor h T') (u : ℝ) (I : Fin (m+1) → X) :
    ∃ A : ContinuousMultilinearMap ℝ (fun _ : Fin (m+1) => Amb d) ℝ, ∀ w,
      (1-u) * driftFoldTensor P T I w + u * driftFoldTensor P T' I w = A w := by
  obtain ⟨A,hA⟩ := fold_tensor_multilinear P hh hT I
  obtain ⟨A',hA'⟩ := fold_tensor_multilinear P hh hT' I
  refine ⟨(1-u) • A + u • A', fun w => ?_⟩
  rw [hA,hA']
  rfl

theorem folded_mix_eq {X : Type} [AddCommGroup X] (P : Periods X)
    {d : ℕ} {h : ℝ} (hh : 0 < h) {κ κ' : Lattice → ℝ}
    (hκ : Summable (fun x => |κ x|)) (hκ' : Summable (fun x => |κ' x|))
    (T T' : DriftTensors d Lattice) (hK : T.K = convKer κ) (hK' : T'.K = convKer κ')
    (hF : IsDriftTensor h T.F) (hF' : IsDriftTensor h T'.F)
    (hG : IsDriftTensor h T.G) (hG' : IsDriftTensor h T'.G) (u : ℝ) :
    (T.mix T' u).fold P = (T.fold P).mix (T'.fold P) u := by
  have hKm : (T.mix T' u).K = convKer (scalarMix κ κ' u) := by
    funext x y
    change (1-u) * T.K x y + u * T'.K x y = _
    rw [hK,hK']
    rfl
  have h₁ : ((T.mix T' u).fold P).K = ((T.fold P).mix (T'.fold P) u).K := by
    funext x y
    change foldKernel P.lift P.proj (T.mix T' u).K x y =
      (1-u) * foldKernel P.lift P.proj T.K x y + u * foldKernel P.lift P.proj T'.K x y
    rw [hKm,hK,hK',fold_conv_mix P κ κ' hκ hκ']
  have h₂ : ((T.mix T' u).fold P).F = ((T.fold P).mix (T'.fold P) u).F :=
    funext fun I => funext fun w => fold_tensor_mix P hh hF hF' u I w
  have h₃ : ((T.mix T' u).fold P).G = ((T.fold P).mix (T'.fold P) u).G :=
    funext fun I => funext fun w => fold_tensor_mix P hh hG hG' u I w
  generalize (T.mix T' u).fold P = A at h₁ h₂ h₃ ⊢
  generalize (T.fold P).mix (T'.fold P) u = A' at h₁ h₂ h₃ ⊢
  cases A
  cases A'
  congr

theorem tensor_mix_norm_bound {d m : ℕ} {X : Type} (dist : X → X → ℝ)
    {h B u : ℝ} (hB : 0 ≤ B) (hu : u ∈ Set.Icc (-1) 2) {T T' : DriftTensor d X m}
    (hT : driftTensorNorm dist h T ≤ ENNReal.ofReal B)
    (hT' : driftTensorNorm dist h T' ≤ ENNReal.ofReal B) :
    driftTensorNorm dist h (fun I w => (1-u)*T I w + u*T' I w) ≤ ENNReal.ofReal (4*B) := by
  refine iSup_le fun I => iSup_le fun w => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  let E := Real.exp (h * ⨆ i : Fin m, ⨆ j : Fin m, dist (I i) (I j))
  have hE : 0 ≤ E := Real.exp_nonneg _
  change E * |(1-u)*T I w + u*T' I w| ≤ _
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hE).trans ?_
  rw [abs_mul, abs_mul, mul_add, mul_left_comm E, mul_left_comm E]
  have h₁ := weighted_entry_le hB hT I w hw
  have h₂ := weighted_entry_le hB hT' I w hw
  have hu₁ : |1-u| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  have hu₂ : |u| ≤ 2 := abs_le.mpr (by constructor <;> linarith [hu.1,hu.2])
  have h₃ := mul_le_mul hu₁ h₁ (mul_nonneg hE (abs_nonneg _)) (by norm_num)
  have h₄ := mul_le_mul hu₂ h₂ (mul_nonneg hE (abs_nonneg _)) (by norm_num)
  linarith

end

end SigmaModel.DriftMapRegularity
